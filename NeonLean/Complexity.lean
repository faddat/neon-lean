/-
  NeonLean/Complexity.lean

  Formalization of:
  1. Multi-tape Deterministic Turing Machines (DTM) over a finite tape alphabet
     with canonical `{blank, 0, 1}` symbols and zipper tapes.
  2. Polynomial time bounds (`PolyBound`) and the complexity class `P` (`InP`).
  3. Oracle Deterministic Turing Machines (`OracleDTM`) and relativized `P^O` (`InP_Oracle`).
  4. Foundational closure theorems (`InP_empty`, `InP_univ`, `InP_compl`,
     `InP_subset_InP_Oracle`, `InP_Oracle_self`).
-/

namespace NeonLean

/-- A decision language over binary strings `{0, 1}*`. -/
abbrev Lang := List Bool → Prop

/-- Head movement direction on a Turing machine tape. -/
inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Execution status of a Turing machine control state. -/
inductive Status where
  | running
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Tape alphabet with `extra` additional work symbols beyond `{blank, 0, 1}`. -/
abbrev Sym (extra : Nat) := Fin (extra + 3)

namespace Sym

def blank {extra : Nat} : Sym extra := ⟨0, by omega⟩
def bit0  {extra : Nat} : Sym extra := ⟨1, by omega⟩
def bit1  {extra : Nat} : Sym extra := ⟨2, by omega⟩

def ofBool {extra : Nat} (b : Bool) : Sym extra :=
  if b then bit1 else bit0

theorem blank_ne_bit0 {extra : Nat} : (blank : Sym extra) ≠ bit0 := by
  intro h
  have := congrArg Fin.val h
  simp [blank, bit0] at this

theorem blank_ne_bit1 {extra : Nat} : (blank : Sym extra) ≠ bit1 := by
  intro h
  have := congrArg Fin.val h
  simp [blank, bit1] at this

theorem bit0_ne_bit1 {extra : Nat} : (bit0 : Sym extra) ≠ bit1 := by
  intro h
  have := congrArg Fin.val h
  simp [bit0, bit1] at this

theorem ofBool_ne_blank {extra : Nat} (b : Bool) : (ofBool b : Sym extra) ≠ blank := by
  cases b
  · exact blank_ne_bit0.symm
  · exact blank_ne_bit1.symm

end Sym

/-- Bi-infinite tape represented as a zipper with finite support outside blanks.
    `left` holds cells strictly left of the head (closest first),
    `head` is the symbol under the head,
    `right` holds cells strictly right of the head (closest first). -/
structure Tape (α : Type) where
  left : List α
  head : α
  right : List α
  deriving DecidableEq, Repr

namespace Tape

def blank {α : Type} (b : α) : Tape α :=
  { left := [], head := b, right := [] }

def ofList {α : Type} (b : α) : List α → Tape α
  | [] => blank b
  | x :: xs => { left := [], head := x, right := xs }

def write {α : Type} (t : Tape α) (x : α) : Tape α :=
  { t with head := x }

def move {α : Type} (b : α) (t : Tape α) : Dir → Tape α
  | .stay => t
  | .left =>
    match t.left with
    | [] => { left := [], head := b, right := t.head :: t.right }
    | x :: xs => { left := xs, head := x, right := t.head :: t.right }
  | .right =>
    match t.right with
    | [] => { left := t.head :: t.left, head := b, right := [] }
    | x :: xs => { left := t.head :: t.left, head := x, right := xs }

end Tape

/-- Multi-tape Deterministic Turing Machine with `numWorkTapes + 1` tapes
    (tape 0 is the input/work tape), `numStates + 1` states, and
    `numExtraSyms + 3` tape symbols. -/
structure DTM where
  numWorkTapes : Nat
  numStates : Nat
  numExtraSyms : Nat
  start : Fin (numStates + 1)
  status : Fin (numStates + 1) → Status
  stepFn : Fin (numStates + 1) →
           (Fin (numWorkTapes + 1) → Sym numExtraSyms) →
           Fin (numStates + 1) × (Fin (numWorkTapes + 1) → Sym numExtraSyms × Dir)

namespace DTM

/-- Machine configuration: control state and tape contents. -/
structure Config (M : DTM) where
  state : Fin (M.numStates + 1)
  tapes : Fin (M.numWorkTapes + 1) → Tape (Sym M.numExtraSyms)

/-- Initial configuration on binary input `w`. -/
def initConfig (M : DTM) (w : List Bool) : Config M where
  state := M.start
  tapes := fun i =>
    if i.val = 0 then
      Tape.ofList Sym.blank (w.map Sym.ofBool)
    else
      Tape.blank Sym.blank

/-- Single deterministic transition step. Halted configurations are fixed points. -/
def step (M : DTM) (c : Config M) : Config M :=
  match M.status c.state with
  | .running =>
    let scanned : Fin (M.numWorkTapes + 1) → Sym M.numExtraSyms :=
      fun i => (c.tapes i).head
    let res := M.stepFn c.state scanned
    { state := res.1
      tapes := fun i =>
        let act := res.2 i
        ((c.tapes i).write act.1).move Sym.blank act.2 }
  | .accept => c
  | .reject => c

/-- Execute `t` steps starting from configuration `c`. -/
def runFrom (M : DTM) : Nat → Config M → Config M
  | 0, c => c
  | t + 1, c => runFrom M t (step M c)

/-- Execute `t` steps on input `w`. -/
def run (M : DTM) (t : Nat) (w : List Bool) : Config M :=
  runFrom M t (initConfig M w)

theorem step_of_halted (M : DTM) (c : Config M) (h : M.status c.state ≠ .running) :
    step M c = c := by
  unfold step
  cases hs : M.status c.state with
  | running => exact absurd hs h
  | accept => rfl
  | reject => rfl

theorem runFrom_of_halted (M : DTM) (t : Nat) (c : Config M)
    (h : M.status c.state ≠ .running) :
    runFrom M t c = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [runFrom, step_of_halted M c h, ih]

theorem runFrom_add (M : DTM) (t₁ t₂ : Nat) (c : Config M) :
    runFrom M (t₁ + t₂) c = runFrom M t₂ (runFrom M t₁ c) := by
  induction t₁ generalizing c with
  | zero =>
    simp [runFrom]
  | succ t₁ ih =>
    rw [Nat.succ_add, runFrom, runFrom, ih]

theorem run_stationary_of_halted (M : DTM) (w : List Bool) {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : M.status (run M t₁ w).state ≠ .running) :
    run M t₂ w = run M t₁ w := by
  have ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  subst hd
  unfold run at h ⊢
  rw [runFrom_add, runFrom_of_halted M d _ h]

end DTM

/-- Polynomial time bound: `T(n) ≤ c * (n + 1)^d` for constants `c, d : ℕ`. -/
def PolyBound (T : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, T n ≤ c * (n + 1) ^ d

namespace PolyBound

theorem const (k : Nat) : PolyBound (fun _ => k) := by
  refine ⟨k, 0, fun n => ?_⟩
  simp

theorem linear (a b : Nat) : PolyBound (fun n => a * n + b) := by
  refine ⟨a + b, 1, fun n => ?_⟩
  simp only [Nat.pow_one]
  have h1 : a * n ≤ a * (n + 1) := Nat.mul_le_mul_left a (Nat.le_succ n)
  have h2 : b ≤ b * (n + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos n)
  rw [Nat.add_mul]
  omega

theorem add_const (b : Nat) : PolyBound (fun n => n + b) := by
  refine ⟨1 + b, 1, fun n => ?_⟩
  simp only [Nat.pow_one]
  rw [Nat.add_mul]
  have hb : b ≤ b * (n + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos n)
  omega

theorem mono_le {T₁ T₂ : Nat → Nat} (h : ∀ n, T₁ n ≤ T₂ n) (h₂ : PolyBound T₂) :
    PolyBound T₁ := by
  rcases h₂ with ⟨c, d, hc⟩
  exact ⟨c, d, fun n => Nat.le_trans (h n) (hc n)⟩

theorem add {T₁ T₂ : Nat → Nat} (h₁ : PolyBound T₁) (h₂ : PolyBound T₂) :
    PolyBound (fun n => T₁ n + T₂ n) := by
  rcases h₁ with ⟨c₁, d₁, hc₁⟩
  rcases h₂ with ⟨c₂, d₂, hc₂⟩
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have hp1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left d₁ d₂)
  have hp2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right d₁ d₂)
  have hle1 : T₁ n ≤ c₁ * (n + 1) ^ max d₁ d₂ :=
    Nat.le_trans (hc₁ n) (Nat.mul_le_mul_left c₁ hp1)
  have hle2 : T₂ n ≤ c₂ * (n + 1) ^ max d₁ d₂ :=
    Nat.le_trans (hc₂ n) (Nat.mul_le_mul_left c₂ hp2)
  rw [Nat.add_mul]
  dsimp only
  omega

theorem mul {T₁ T₂ : Nat → Nat} (h₁ : PolyBound T₁) (h₂ : PolyBound T₂) :
    PolyBound (fun n => T₁ n * T₂ n) := by
  rcases h₁ with ⟨c₁, d₁, hc₁⟩
  rcases h₂ with ⟨c₂, d₂, hc₂⟩
  refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
  calc
    T₁ n * T₂ n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) :=
      Nat.mul_le_mul (hc₁ n) (hc₂ n)
    _ = (c₁ * c₂) * ((n + 1) ^ d₁ * (n + 1) ^ d₂) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm]
    _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by
      rw [← Nat.pow_add]

end PolyBound

/-- A DTM `M` decides language `L` within time bound `T` if on every input `w`,
    it halts within `T w.length` steps and accepts iff `L w`. -/
def DecidesInTime (M : DTM) (L : Lang) (T : Nat → Nat) : Prop :=
  ∀ w : List Bool,
    let st := M.status (M.run (T w.length) w).state
    st ≠ .running ∧ (L w ↔ st = .accept)

/-- The deterministic polynomial-time complexity class `P`. -/
def InP (L : Lang) : Prop :=
  ∃ (M : DTM) (T : Nat → Nat), PolyBound T ∧ DecidesInTime M L T

/-- The empty language is in `P`. -/
theorem InP_empty : InP (fun _ => False) := by
  let M : DTM :=
    { numWorkTapes := 0
      numStates := 0
      numExtraSyms := 0
      start := ⟨0, by omega⟩
      status := fun _ => .reject
      stepFn := fun q s => (q, fun i => (s i, .stay)) }
  refine ⟨M, fun _ => 0, PolyBound.const 0, fun w => ?_⟩
  simp [M]

/-- The universal language is in `P`. -/
theorem InP_univ : InP (fun _ => True) := by
  let M : DTM :=
    { numWorkTapes := 0
      numStates := 0
      numExtraSyms := 0
      start := ⟨0, by omega⟩
      status := fun _ => .accept
      stepFn := fun q s => (q, fun i => (s i, .stay)) }
  refine ⟨M, fun _ => 0, PolyBound.const 0, fun w => ?_⟩
  simp [M]

/-- Swap accept and reject states of a DTM (used to prove closure of `P` under complement). -/
def DTM.swapAcceptReject (M : DTM) : DTM where
  numWorkTapes := M.numWorkTapes
  numStates := M.numStates
  numExtraSyms := M.numExtraSyms
  start := M.start
  status := fun q =>
    match M.status q with
    | .running => .running
    | .accept => .reject
    | .reject => .accept
  stepFn := M.stepFn

theorem DTM.run_swapAcceptReject (M : DTM) (t : Nat) (w : List Bool) :
    (M.swapAcceptReject.run t w).state = (M.run t w).state ∧
    (M.swapAcceptReject.run t w).tapes = (M.run t w).tapes := by
  unfold DTM.run
  have hgen : ∀ (c₁ : DTM.Config M.swapAcceptReject) (c₂ : DTM.Config M),
      c₁.state = c₂.state → c₁.tapes = c₂.tapes →
      (M.swapAcceptReject.runFrom t c₁).state = (M.runFrom t c₂).state ∧
      (M.swapAcceptReject.runFrom t c₁).tapes = (M.runFrom t c₂).tapes := by
    induction t with
    | zero =>
      intro c₁ c₂ hs ht
      exact ⟨hs, ht⟩
    | succ t ih =>
      intro c₁ c₂ hs ht
      rcases c₁ with ⟨s₁, t₁⟩
      rcases c₂ with ⟨s₂, t₂⟩
      dsimp only at hs ht
      subst hs; subst ht
      simp only [DTM.runFrom]
      apply ih
      · unfold DTM.step
        simp only [DTM.swapAcceptReject]
        cases M.status s₁ <;> rfl
      · unfold DTM.step
        simp only [DTM.swapAcceptReject]
        cases M.status s₁ <;> rfl
  exact hgen (M.swapAcceptReject.initConfig w) (M.initConfig w) rfl rfl

/-- `P` is closed under complementation. -/
theorem InP_compl {L : Lang} (hL : InP L) : InP (fun w => ¬ L w) := by
  rcases hL with ⟨M, T, hPoly, hDec⟩
  refine ⟨M.swapAcceptReject, T, hPoly, fun w => ?_⟩
  have ⟨hHalt, hIff⟩ := hDec w
  have ⟨hState, _⟩ := DTM.run_swapAcceptReject M (T w.length) w
  dsimp only
  rw [hState]
  simp only [DTM.swapAcceptReject]
  cases hst : M.status (M.run (T w.length) w).state with
  | running => exact absurd hst hHalt
  | accept =>
    constructor
    · decide
    · constructor
      · intro hnot
        exact absurd (hIff.mpr hst) hnot
      · intro hcontra
        cases hcontra
  | reject =>
    constructor
    · decide
    · constructor
      · intro _
        rfl
      · intro _ hLw
        have hacc := hIff.mp hLw
        rw [hst] at hacc
        cases hacc

/-!
  ## Oracle Deterministic Turing Machines and Relativized `P^O`

  Standard write-only erase-on-query oracle tape model (Arora–Barak §3.4).
-/

/-- Action on the write-only oracle query buffer in a single step. -/
inductive QueryAction where
  | noop
  | push (b : Bool)
  | clear
  | query (yesState noState : Nat)
  deriving DecidableEq, Repr

/-- Multi-tape Oracle Deterministic Turing Machine. -/
structure OracleDTM where
  numWorkTapes : Nat
  numStates : Nat
  numExtraSyms : Nat
  start : Fin (numStates + 1)
  status : Fin (numStates + 1) → Status
  stepFn : Fin (numStates + 1) →
           (Fin (numWorkTapes + 1) → Sym numExtraSyms) →
           Fin (numStates + 1) × (Fin (numWorkTapes + 1) → Sym numExtraSyms × Dir) × QueryAction

namespace OracleDTM

structure Config (M : OracleDTM) where
  state : Fin (M.numStates + 1)
  tapes : Fin (M.numWorkTapes + 1) → Tape (Sym M.numExtraSyms)
  queryRev : List Bool

def initConfig (M : OracleDTM) (w : List Bool) : Config M where
  state := M.start
  tapes := fun i =>
    if i.val = 0 then
      Tape.ofList Sym.blank (w.map Sym.ofBool)
    else
      Tape.blank Sym.blank
  queryRev := []

/-- Noncomputable oracle transition using classical membership in `O : Lang`. -/
noncomputable def step (M : OracleDTM) (O : Lang) (c : Config M) : Config M :=
  match M.status c.state with
  | .running =>
    let scanned : Fin (M.numWorkTapes + 1) → Sym M.numExtraSyms :=
      fun i => (c.tapes i).head
    let res := M.stepFn c.state scanned
    let nextTapes : Fin (M.numWorkTapes + 1) → Tape (Sym M.numExtraSyms) := fun i =>
      let act := res.2.1 i
      ((c.tapes i).write act.1).move Sym.blank act.2
    match res.2.2 with
    | .noop =>
      { state := res.1, tapes := nextTapes, queryRev := c.queryRev }
    | .push b =>
      { state := res.1, tapes := nextTapes, queryRev := b :: c.queryRev }
    | .clear =>
      { state := res.1, tapes := nextTapes, queryRev := [] }
    | .query qYes qNo =>
      let ans : Bool := @decide (O c.queryRev.reverse) (Classical.propDecidable _)
      let nextState : Fin (M.numStates + 1) :=
        if ans then
          if h : qYes < M.numStates + 1 then ⟨qYes, h⟩ else res.1
        else
          if h : qNo < M.numStates + 1 then ⟨qNo, h⟩ else res.1
      { state := nextState, tapes := nextTapes, queryRev := [] }
  | .accept => c
  | .reject => c

noncomputable def runFrom (M : OracleDTM) (O : Lang) : Nat → Config M → Config M
  | 0, c => c
  | t + 1, c => runFrom M O t (step M O c)

noncomputable def run (M : OracleDTM) (O : Lang) (t : Nat) (w : List Bool) : Config M :=
  runFrom M O t (initConfig M w)

end OracleDTM

/-- Relativized polynomial-time decidability: `L ∈ P^O`. -/
def DecidesInTimeOracle (M : OracleDTM) (O L : Lang) (T : Nat → Nat) : Prop :=
  ∀ w : List Bool,
    let st := M.status (M.run O (T w.length) w).state
    st ≠ .running ∧ (L w ↔ st = .accept)

def InP_Oracle (O L : Lang) : Prop :=
  ∃ (M : OracleDTM) (T : Nat → Nat), PolyBound T ∧ DecidesInTimeOracle M O L T

/-- Lift an ordinary DTM to an OracleDTM that never queries the oracle. -/
def DTM.toOracleDTM (M : DTM) : OracleDTM where
  numWorkTapes := M.numWorkTapes
  numStates := M.numStates
  numExtraSyms := M.numExtraSyms
  start := M.start
  status := M.status
  stepFn := fun q s =>
    let res := M.stepFn q s
    (res.1, res.2, .noop)

theorem InP_subset_InP_Oracle {O L : Lang} (hL : InP L) : InP_Oracle O L := by
  rcases hL with ⟨M, T, hPoly, hDec⟩
  refine ⟨M.toOracleDTM, T, hPoly, fun w => ?_⟩
  have hsim : ∀ (t : Nat) (c₁ : OracleDTM.Config M.toOracleDTM) (c₂ : DTM.Config M),
      c₁.state = c₂.state → c₁.tapes = c₂.tapes →
      (M.toOracleDTM.runFrom O t c₁).state = (M.runFrom t c₂).state ∧
      (M.toOracleDTM.runFrom O t c₁).tapes = (M.runFrom t c₂).tapes := by
    intro t
    induction t with
    | zero =>
      intro c₁ c₂ hs ht
      exact ⟨hs, ht⟩
    | succ t ih =>
      intro c₁ c₂ hs ht
      rcases c₁ with ⟨s₁, t₁, q₁⟩
      rcases c₂ with ⟨s₂, t₂⟩
      dsimp only at hs ht
      subst hs; subst ht
      simp only [OracleDTM.runFrom, DTM.runFrom]
      apply ih
      · unfold OracleDTM.step DTM.step
        simp only [DTM.toOracleDTM]
        cases M.status s₁ <;> rfl
      · unfold OracleDTM.step DTM.step
        simp only [DTM.toOracleDTM]
        cases M.status s₁ <;> rfl
  have hst := (hsim (T w.length) (M.toOracleDTM.initConfig w) (M.initConfig w) rfl rfl).1
  have hDecW := hDec w
  dsimp only at hDecW ⊢
  change M.status (M.toOracleDTM.runFrom O (T w.length) (M.toOracleDTM.initConfig w)).state ≠ .running ∧
         (L w ↔ M.status (M.toOracleDTM.runFrom O (T w.length) (M.toOracleDTM.initConfig w)).state = .accept)
  rw [hst]
  exact hDecW

/-- Helper tape configuration for a right-scanning 1-tape machine. -/
def scanTape (left : List (Sym 0)) : List Bool → Tape (Sym 0)
  | [] => { left := left, head := Sym.blank, right := [] }
  | b :: rest => { left := left, head := Sym.ofBool b, right := rest.map Sym.ofBool }

/-- Any oracle language `O` belongs to `P^O` (decided in `|w| + 1` steps). -/
theorem InP_Oracle_self (O : Lang) : InP_Oracle O O := by
  let M : OracleDTM :=
    { numWorkTapes := 0
      numStates := 2
      numExtraSyms := 0
      start := ⟨0, by omega⟩
      status := fun q =>
        if q.val = 0 then .running
        else if q.val = 1 then .accept
        else .reject
      stepFn := fun q s =>
        let sym := s ⟨0, by omega⟩
        if sym = Sym.bit0 then
          (q, fun _ => (sym, .right), .push false)
        else if sym = Sym.bit1 then
          (q, fun _ => (sym, .right), .push true)
        else
          (⟨2, by omega⟩, fun _ => (sym, .stay), .query 1 2) }
  refine ⟨M, fun n => n + 1, PolyBound.add_const 1, ?_⟩
  intro w
  have hscan : ∀ (bs : List Bool) (left : List (Sym 0)) (acc : List Bool),
      let c : OracleDTM.Config M :=
        { state := ⟨0, by omega⟩
          tapes := fun _ => scanTape left bs
          queryRev := acc }
      let cf := M.runFrom O (bs.length + 1) c
      M.status cf.state ≠ .running ∧ (O (acc.reverse ++ bs) ↔ M.status cf.state = .accept) := by
    intro bs
    induction bs with
    | nil =>
      intro left acc
      simp only [List.length_nil, Nat.zero_add, List.append_nil]
      by_cases hO : O acc.reverse
      · simp [OracleDTM.runFrom, OracleDTM.step, scanTape, M,
              Sym.blank_ne_bit0, Sym.blank_ne_bit1, hO]
      · simp [OracleDTM.runFrom, OracleDTM.step, scanTape, M,
              Sym.blank_ne_bit0, Sym.blank_ne_bit1, hO]
    | cons b rest ih =>
      intro left acc
      simp only [List.length_cons]
      rw [Nat.succ_add, OracleDTM.runFrom]
      have hstep :
          M.step O { state := ⟨0, by omega⟩
                     tapes := fun _ => scanTape left (b :: rest)
                     queryRev := acc } =
          { state := ⟨0, by omega⟩
            tapes := fun _ => scanTape (Sym.ofBool b :: left) rest
            queryRev := b :: acc } := by
        cases b <;> cases rest <;>
          simp [OracleDTM.step, scanTape, M, Sym.ofBool, Sym.bit0_ne_bit1.symm,
                Tape.write, Tape.move]
      rw [hstep]
      have hih := ih (Sym.ofBool b :: left) (b :: acc)
      simpa [List.reverse_cons, List.append_assoc] using hih
  have hinit : M.initConfig w =
      { state := ⟨0, by omega⟩
        tapes := fun _ => scanTape [] w
        queryRev := [] } := by
    cases w <;> simp [OracleDTM.initConfig, scanTape, M, Tape.ofList, Tape.blank]
    all_goals (funext i; have hi : i.val = 0 := by omega; simp [hi])
  have hres := hscan w [] []
  dsimp only at hres ⊢
  unfold OracleDTM.run
  rw [hinit]
  simpa using hres

end NeonLean
