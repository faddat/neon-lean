/-
  NeonLean/Relativization.lean

  Formalization of the Relativization Barrier on our exact multi-tape
  `OracleDTM` model:
  1. Relativized complexity classes `InNP_Oracle O L` and `InCoNP_Oracle O L`
     defined via polynomial-time `OracleDTM` verifiers over prefix-free binary pairs.
  2. Countable enumeration of all `(OracleDTM, c, d)` polynomial-time machines.
  3. Query-trace tracking and oracle-agreement lemma (`runFrom_congr_of_queries`).
  4. Explicit diagonalizing unique-witness oracle `A` proving:
       `∃ A L, InNP_Oracle A L ∧ InCoNP_Oracle A L ∧ ¬ InP_Oracle A L`
     paired with the collapse theorem:
       `∃ B, InP_Oracle B DIV`.
-/

import NeonLean.Encoding
import NeonLean.Complexity
import NeonLean.Div

namespace NeonLean

/-!
  ## 1. Relativized `NP^O` and `coNP^O` via Verifier `OracleDTM`s
-/

/-- Prefix-free binary pairing of two bitstrings `x` and `y`. -/
def encodePairBits (x y : List Bool) : List Bool :=
  doubleBits x ++ [false, true] ++ y

/-- Relativized nondeterministic polynomial time `NP^O`:
    there exist a verifier `V : OracleDTM`, a polynomial time bound `T`,
    and a polynomial witness-length bound `p` such that on every input `x`,
    `V` halts within `T |⟨x, y⟩|` steps on all bounded witnesses `y`, and
    `L x` iff some witness `y` (`|y| ≤ p |x|`) is accepted. -/
def InNP_Oracle (O L : Lang) : Prop :=
  ∃ (V : OracleDTM) (T p : Nat → Nat),
    PolyBound T ∧ PolyBound p ∧
    (∀ x y : List Bool, y.length ≤ p x.length →
      V.status (V.run O (T (encodePairBits x y).length) (encodePairBits x y)).state ≠ .running) ∧
    (∀ x : List Bool,
      L x ↔ ∃ y : List Bool, y.length ≤ p x.length ∧
        V.status (V.run O (T (encodePairBits x y).length) (encodePairBits x y)).state = .accept)

/-- Relativized `coNP^O`: the complement of `L` belongs to `NP^O`. -/
def InCoNP_Oracle (O L : Lang) : Prop :=
  InNP_Oracle O (fun w => ¬ L w)

/-!
  ## 2. Query Traces and Oracle Agreement for `OracleDTM`
-/

namespace OracleDTM

/-- List of all oracle queries made by `M` during `t` steps from `c` under oracle `O`. -/
noncomputable def queries (M : OracleDTM) (O : Lang) : Nat → Config M → List (List Bool)
  | 0, _ => []
  | t + 1, c =>
    match M.status c.state with
    | .running =>
      let scanned : Fin (M.numWorkTapes + 1) → Sym M.numExtraSyms :=
        fun i => (c.tapes i).head
      let res := M.stepFn c.state scanned
      let tail := queries M O t (step M O c)
      match res.2.2 with
      | .query _ _ => c.queryRev.reverse :: tail
      | _ => tail
    | .accept => []
    | .reject => []

theorem queries_length_le (M : OracleDTM) (O : Lang) (t : Nat) (c : Config M) :
    (M.queries O t c).length ≤ t := by
  induction t generalizing c with
  | zero => simp [queries]
  | succ t ih =>
    unfold queries
    cases M.status c.state with
    | running =>
      dsimp only
      cases (M.stepFn c.state (fun i => (c.tapes i).head)).2.2 <;>
        have h := ih (M.step O c) <;> simp <;> omega
    | accept => simp
    | reject => simp

theorem step_queryRev_length_le (M : OracleDTM) (O : Lang) (c : Config M) :
    (M.step O c).queryRev.length ≤ c.queryRev.length + 1 := by
  unfold step
  cases M.status c.state with
  | running =>
    dsimp only
    cases (M.stepFn c.state (fun i => (c.tapes i).head)).2.2 <;> simp
  | accept => simp
  | reject => simp

theorem queries_elem_length_le (M : OracleDTM) (O : Lang) (t : Nat) (c : Config M) :
    ∀ q ∈ M.queries O t c, q.length ≤ c.queryRev.length + t := by
  induction t generalizing c with
  | zero =>
    intro q hq
    simp [queries] at hq
  | succ t ih =>
    intro q hq
    unfold queries at hq
    cases hs : M.status c.state with
    | accept => simp [hs] at hq
    | reject => simp [hs] at hq
    | running =>
      simp only [hs] at hq
      have hstep_len := step_queryRev_length_le M O c
      cases hqa : (M.stepFn c.state (fun i => (c.tapes i).head)).2.2 with
      | query qYes qNo =>
        simp only [hqa, List.mem_cons] at hq
        rcases hq with rfl | htail
        · simp
        · have hle := ih (M.step O c) q htail
          omega
      | noop =>
        simp only [hqa] at hq
        have hle := ih (M.step O c) q hq
        omega
      | push b =>
        simp only [hqa] at hq
        have hle := ih (M.step O c) q hq
        omega
      | clear =>
        simp only [hqa] at hq
        have hle := ih (M.step O c) q hq
        omega

theorem step_of_halted (M : OracleDTM) (O : Lang) (c : Config M)
    (h : M.status c.state ≠ .running) : M.step O c = c := by
  unfold step
  cases hs : M.status c.state with
  | running => exact absurd hs h
  | accept => rfl
  | reject => rfl

theorem runFrom_of_halted (M : OracleDTM) (O : Lang) (t : Nat) (c : Config M)
    (h : M.status c.state ≠ .running) : M.runFrom O t c = c := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runFrom, step_of_halted M O c h, ih]

theorem runFrom_add (M : OracleDTM) (O : Lang) (t₁ t₂ : Nat) (c : Config M) :
    M.runFrom O (t₁ + t₂) c = M.runFrom O t₂ (M.runFrom O t₁ c) := by
  induction t₁ generalizing c with
  | zero => simp [runFrom]
  | succ t₁ ih => rw [Nat.succ_add, runFrom, runFrom, ih]

/-- Fundamental oracle-agreement lemma: if `O₁` and `O₂` agree on all queries made by
    `M` during `t` steps from `c` under `O₁`, then `M` reaches the exact same configuration
    under `O₂`. -/
theorem runFrom_congr_of_queries (M : OracleDTM) (O₁ O₂ : Lang) (t : Nat) (c : Config M)
    (hAgree : ∀ q ∈ M.queries O₁ t c, O₁ q ↔ O₂ q) :
    M.runFrom O₂ t c = M.runFrom O₁ t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases hs : M.status c.state with
    | accept =>
      have hne : M.status c.state ≠ .running := by rw [hs]; decide
      rw [runFrom_of_halted M O₂ (t + 1) c hne, runFrom_of_halted M O₁ (t + 1) c hne]
    | reject =>
      have hne : M.status c.state ≠ .running := by rw [hs]; decide
      rw [runFrom_of_halted M O₂ (t + 1) c hne, runFrom_of_halted M O₁ (t + 1) c hne]
    | running =>
      simp only [runFrom]
      have hstep_eq : M.step O₂ c = M.step O₁ c := by
        unfold step
        simp only [hs]
        cases hqa : (M.stepFn c.state (fun i => (c.tapes i).head)).2.2 with
        | noop => rfl
        | push b => rfl
        | clear => rfl
        | query qYes qNo =>
          dsimp only
          have hmem : c.queryRev.reverse ∈ M.queries O₁ (t + 1) c := by
            unfold queries
            simp [hs, hqa]
          have hiff := hAgree c.queryRev.reverse hmem
          have hdec : @decide (O₂ c.queryRev.reverse) (Classical.propDecidable _) =
                      @decide (O₁ c.queryRev.reverse) (Classical.propDecidable _) := by
            by_cases h1 : O₁ c.queryRev.reverse
            · have h2 : O₂ c.queryRev.reverse := hiff.mp h1
              simp [h1, h2]
            · have h2 : ¬ O₂ c.queryRev.reverse := fun h => h1 (hiff.mpr h)
              simp [h1, h2]
          rw [hdec]
      rw [hstep_eq]
      apply ih (M.step O₁ c)
      intro q hq
      apply hAgree q
      unfold queries
      simp only [hs]
      cases hqa : (M.stepFn c.state (fun i => (c.tapes i).head)).2.2 <;>
        simp [hq]

end OracleDTM

/-!
  ## 3. Countability of `OracleDTM` (Surjective Enumeration of Machine-Bound Triples)
-/

/-- Cantor pairing function `ℕ × ℕ → ℕ`. -/
def natPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

theorem natPair_injective {a₁ b₁ a₂ b₂ : Nat}
    (h : natPair a₁ b₁ = natPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have htri : ∀ s₁ s₂, s₁ < s₂ → s₁ * (s₁ + 1) / 2 + s₁ < s₂ * (s₂ + 1) / 2 := by
    intro s₁ s₂ hlt
    have hstep : s₁ * (s₁ + 1) / 2 + s₁ < (s₁ + 1) * (s₁ + 2) / 2 := by
      have h1 : (s₁ + 1) * (s₁ + 2) = s₁ * (s₁ + 1) + 2 * (s₁ + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      omega
    have hmono : (s₁ + 1) * (s₁ + 2) / 2 ≤ s₂ * (s₂ + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  unfold natPair at h
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    apply Classical.byContradiction
    intro hne
    by_cases hlt : a₁ + b₁ < a₂ + b₂
    · have := htri (a₁ + b₁) (a₂ + b₂) hlt
      omega
    · have := htri (a₂ + b₂) (a₁ + b₁) (by omega)
      omega
  rw [hsum] at h
  omega

/-- Injection of `List Nat` into `Nat` via Cantor pairing. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | x :: xs => natPair x (encodeNatList xs) + 1

theorem encodeNatList_injective : ∀ {l₁ l₂ : List Nat},
    encodeNatList l₁ = encodeNatList l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons x xs => simp [encodeNatList] at h
  | cons x xs ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encodeNatList] at h
    | cons y ys =>
      simp only [encodeNatList] at h
      have hp : natPair x (encodeNatList xs) = natPair y (encodeNatList ys) := by omega
      have ⟨hxy, htail⟩ := natPair_injective hp
      rw [hxy, ih htail]

/-- Canonical list of all elements of `Fin n` in order `0, 1, ..., n-1`. -/
def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.succ_pos n⟩ :: (allFin n).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem mem_allFin {n : Nat} (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      simp [allFin]
    | succ k =>
      simp only [allFin, List.mem_cons, List.mem_map]
      right
      exact ⟨⟨k, by omega⟩, ih ⟨k, by omega⟩, rfl⟩

/-- Injectivity of tabulating a function on `Fin n` via `allFin n`. -/
theorem map_allFin_injective {n : Nat} {α : Type} {f g : Fin n → α}
    (h : (allFin n).map f = (allFin n).map g) : f = g := by
  funext i
  have hmem := mem_allFin i
  have hgen : ∀ (l : List (Fin n)), l.map f = l.map g → ∀ x ∈ l, f x = g x := by
    intro l hl x hx
    induction l with
    | nil => cases hx
    | cons a as ih =>
      simp only [List.map_cons, List.cons.injEq] at hl
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxs
      · exact hl.1
      · exact ih hl.2 hxs
  exact hgen (allFin n) h i hmem

/-- Enumerate all functions `Fin k → Fin m` (used for the tape-head alphabet vector). -/
def allFinFn : (k m : Nat) → List (Fin k → Fin m)
  | 0, _ => [fun i => Fin.elim0 i]
  | k + 1, m =>
    (allFin m).flatMap fun v =>
      (allFinFn k m).map fun f =>
        fun i : Fin (k + 1) =>
          if h : i.val = 0 then v else f ⟨i.val - 1, by omega⟩

theorem mem_allFinFn {k m : Nat} (g : Fin k → Fin m) : g ∈ allFinFn k m := by
  induction k with
  | zero =>
    simp only [allFinFn, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    simp only [allFinFn, List.mem_flatMap, List.mem_map]
    refine ⟨g ⟨0, Nat.succ_pos k⟩, mem_allFin _,
            fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ih _, ?_⟩
    funext i
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => simp
    | succ r => simp

theorem map_allFinFn_injective {k m : Nat} {α : Type} {F G : (Fin k → Fin m) → α}
    (h : (allFinFn k m).map F = (allFinFn k m).map G) : F = G := by
  funext g
  have hgen : ∀ (l : List (Fin k → Fin m)), l.map F = l.map G → ∀ x ∈ l, F x = G x := by
    intro l hl x hx
    induction l with
    | nil => cases hx
    | cons a as ih =>
      simp only [List.map_cons, List.cons.injEq] at hl
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxs
      · exact hl.1
      · exact ih hl.2 hxs
  exact hgen (allFinFn k m) h g (mem_allFinFn g)

def encodeDir : Dir → Nat
  | .left => 0
  | .stay => 1
  | .right => 2

theorem encodeDir_injective {d₁ d₂ : Dir} (h : encodeDir d₁ = encodeDir d₂) : d₁ = d₂ := by
  cases d₁ <;> cases d₂ <;> simp [encodeDir] at h ⊢

def encodeStatus : Status → Nat
  | .running => 0
  | .accept => 1
  | .reject => 2

theorem encodeStatus_injective {s₁ s₂ : Status} (h : encodeStatus s₁ = encodeStatus s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [encodeStatus] at h ⊢

def encodeQueryAction : QueryAction → Nat
  | .noop => 0
  | .push false => 1
  | .push true => 2
  | .clear => 3
  | .query qY qN => natPair qY qN + 4

theorem encodeQueryAction_injective {a₁ a₂ : QueryAction}
    (h : encodeQueryAction a₁ = encodeQueryAction a₂) : a₁ = a₂ := by
  cases a₁ with
  | noop => cases a₂ with | noop => rfl | push b => cases b <;> simp [encodeQueryAction] at h | clear => simp [encodeQueryAction] at h | query _ _ => simp [encodeQueryAction] at h
  | push b₁ =>
    cases b₁ <;> cases a₂ with
    | noop => simp [encodeQueryAction] at h
    | push b₂ => cases b₂ <;> simp [encodeQueryAction] at h ⊢
    | clear => simp [encodeQueryAction] at h
    | query _ _ => simp [encodeQueryAction] at h
  | clear =>
    cases a₂ with
    | noop => simp [encodeQueryAction] at h
    | push b => cases b <;> simp [encodeQueryAction] at h
    | clear => rfl
    | query _ _ => simp [encodeQueryAction] at h
  | query y₁ n₁ =>
    cases a₂ with
    | noop => simp [encodeQueryAction] at h
    | push b => cases b <;> simp [encodeQueryAction] at h
    | clear => simp [encodeQueryAction] at h
    | query y₂ n₂ =>
      simp only [encodeQueryAction] at h
      have ⟨hy, hn⟩ := natPair_injective (by omega : natPair y₁ n₁ = natPair y₂ n₂)
      rw [hy, hn]

/-- Explicit injective Gödel encoding of `OracleDTM` into `Nat`. -/
def encodeOracleDTM (M : OracleDTM) : Nat :=
  let statusCode := encodeNatList ((allFin (M.numStates + 1)).map (fun q => encodeStatus (M.status q)))
  let stepRow (q : Fin (M.numStates + 1)) : Nat :=
    encodeNatList ((allFinFn (M.numWorkTapes + 1) (M.numExtraSyms + 3)).map fun s =>
      let res := M.stepFn q s
      let actsCode := encodeNatList ((allFin (M.numWorkTapes + 1)).map fun i =>
        natPair (res.2.1 i).1.val (encodeDir (res.2.1 i).2))
      natPair res.1.val (natPair actsCode (encodeQueryAction res.2.2)))
  let stepCode := encodeNatList ((allFin (M.numStates + 1)).map stepRow)
  encodeNatList [M.numWorkTapes, M.numStates, M.numExtraSyms, M.start.val, statusCode, stepCode]

theorem encodeOracleDTM_injective {M₁ M₂ : OracleDTM}
    (h : encodeOracleDTM M₁ = encodeOracleDTM M₂) : M₁ = M₂ := by
  unfold encodeOracleDTM at h
  have hlist := encodeNatList_injective h
  simp only [List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨hTapes, hStates, hSyms, hStartVal, hStatusCode, hStepCode⟩
  rcases M₁ with ⟨wt₁, st₁, ex₁, start₁, status₁, stepFn₁⟩
  rcases M₂ with ⟨wt₂, st₂, ex₂, start₂, status₂, stepFn₂⟩
  dsimp only at hTapes hStates hSyms hStartVal hStatusCode hStepCode
  subst hTapes; subst hStates; subst hSyms
  have hStart : start₁ = start₂ := Fin.ext hStartVal
  subst hStart
  have hStatusMap := encodeNatList_injective hStatusCode
  have hStatusFun : (fun q => encodeStatus (status₁ q)) = (fun q => encodeStatus (status₂ q)) :=
    map_allFin_injective hStatusMap
  have hStatus : status₁ = status₂ := by
    funext q
    exact encodeStatus_injective (congrFun hStatusFun q)
  subst hStatus
  have hStepOuter := map_allFin_injective (encodeNatList_injective hStepCode)
  have hStep : stepFn₁ = stepFn₂ := by
    funext q s
    have hq := congrFun hStepOuter q
    have hRow := map_allFinFn_injective (encodeNatList_injective hq)
    have hs := congrFun hRow s
    rcases natPair_injective hs with ⟨hqVal, hRest⟩
    rcases natPair_injective hRest with ⟨hActsCode, hQACode⟩
    have hActsFun := map_allFin_injective (encodeNatList_injective hActsCode)
    have hNextQ : (stepFn₁ q s).1 = (stepFn₂ q s).1 := Fin.ext hqVal
    have hQA : (stepFn₁ q s).2.2 = (stepFn₂ q s).2.2 := encodeQueryAction_injective hQACode
    have hActs : (stepFn₁ q s).2.1 = (stepFn₂ q s).2.1 := by
      funext i
      have hi := congrFun hActsFun i
      rcases natPair_injective hi with ⟨hSymVal, hDirCode⟩
      exact Prod.ext (Fin.ext hSymVal) (encodeDir_injective hDirCode)
    exact Prod.ext hNextQ (Prod.ext hActs hQA)
  subst hStep
  rfl

/-- Default trivial `OracleDTM` used to pad the surjective enumeration. -/
def dummyOracleDTM : OracleDTM where
  numWorkTapes := 0
  numStates := 0
  numExtraSyms := 0
  start := ⟨0, by omega⟩
  status := fun _ => .reject
  stepFn := fun q s => (q, fun i => (s i, .stay), .noop)

/-- Encode a triple `(M, c, d)` (machine + polynomial bound constants) injectively into `Nat`. -/
def encodeSpec (spec : OracleDTM × Nat × Nat) : Nat :=
  natPair (encodeOracleDTM spec.1) (natPair spec.2.1 spec.2.2)

theorem encodeSpec_injective {s₁ s₂ : OracleDTM × Nat × Nat}
    (h : encodeSpec s₁ = encodeSpec s₂) : s₁ = s₂ := by
  unfold encodeSpec at h
  rcases natPair_injective h with ⟨hM, hcd⟩
  rcases natPair_injective hcd with ⟨hc, hd⟩
  exact Prod.ext (encodeOracleDTM_injective hM) (Prod.ext hc hd)

/-- Surjective enumeration of all `(OracleDTM, c, d)` triples. -/
noncomputable def enumSpec (i : Nat) : OracleDTM × Nat × Nat :=
  @dite _ (∃ s : OracleDTM × Nat × Nat, encodeSpec s = i) (Classical.propDecidable _)
    (fun h => Classical.choose h)
    (fun _ => (dummyOracleDTM, 0, 0))

theorem enumSpec_surjective (M : OracleDTM) (c d : Nat) :
    ∃ i : Nat, enumSpec i = (M, c, d) := by
  refine ⟨encodeSpec (M, c, d), ?_⟩
  unfold enumSpec
  have hex : ∃ s : OracleDTM × Nat × Nat, encodeSpec s = encodeSpec (M, c, d) :=
    ⟨(M, c, d), rfl⟩
  rw [dite_eq_left hex]
  exact encodeSpec_injective (Classical.choose_spec hex)

/-!
  ## 4. Exponential Beats Polynomial & Bitstring Pigeonhole Principle
-/

theorem sq_le_two_pow {m : Nat} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; decide
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      rw [Nat.pow_succ]
      have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have h2k : 2 * k + 1 ≤ k * k := by
        calc 2 * k + 1 ≤ 3 * k := by omega
          _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
      omega

/-- Explicit witness `n ≥ B` where `c * (n + 1)^d < 2^n`. -/
def polyBeatsExpLen (c d B : Nat) : Nat :=
  let m := max (c + 1) (max (d + 2) (max B 4))
  (d + 1) * m

theorem polyBeatsExpLen_ge (c d B : Nat) : B ≤ polyBeatsExpLen c d B := by
  unfold polyBeatsExpLen
  dsimp only
  have hm : B ≤ max (c + 1) (max (d + 2) (max B 4)) :=
    Nat.le_trans (Nat.le_max_left B 4)
      (Nat.le_trans (Nat.le_max_right (d + 2) _) (Nat.le_max_right (c + 1) _))
  calc B ≤ max (c + 1) (max (d + 2) (max B 4)) := hm
    _ = 1 * max (c + 1) (max (d + 2) (max B 4)) := (Nat.one_mul _).symm
    _ ≤ (d + 1) * max (c + 1) (max (d + 2) (max B 4)) :=
      Nat.mul_le_mul_right _ (Nat.succ_pos d)

theorem polyBeatsExpLen_lt (c d B : Nat) :
    c * (polyBeatsExpLen c d B + 1) ^ d < 2 ^ (polyBeatsExpLen c d B) := by
  unfold polyBeatsExpLen
  dsimp only
  let m := max (c + 1) (max (d + 2) (max B 4))
  have hm4 : 4 ≤ m :=
    Nat.le_trans (Nat.le_max_right B 4)
      (Nat.le_trans (Nat.le_max_right (d + 2) _) (Nat.le_max_right (c + 1) _))
  have hmc : c + 1 ≤ m := Nat.le_max_left _ _
  have hmd : d + 2 ≤ m :=
    Nat.le_trans (Nat.le_max_left (d + 2) _) (Nat.le_max_right (c + 1) _)
  have hsq : m * m ≤ 2 ^ m := sq_le_two_pow hm4
  have hc_lt : c < 2 ^ m := by
    have : m < m * m := by
      calc m = 1 * m := (Nat.one_mul m).symm
        _ < m * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hbase_le : (d + 1) * m + 1 ≤ 2 ^ m := by
    have h1 : (d + 1) * m + 1 ≤ (d + 2) * m := by
      have hmul : (d + 2) * m = (d + 1) * m + m := by
        rw [show d + 2 = (d + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (d + 2) * m ≤ m * m := Nat.mul_le_mul_right m hmd
    omega
  have hpow_le : ((d + 1) * m + 1) ^ d ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left hbase_le d
  have hpow_pos : 0 < (2 ^ m) ^ d := Nat.pow_pos (Nat.pow_pos (by omega))
  calc
    c * ((d + 1) * m + 1) ^ d ≤ c * (2 ^ m) ^ d := Nat.mul_le_mul_left c hpow_le
    _ < 2 ^ m * (2 ^ m) ^ d := Nat.mul_lt_mul_of_pos_right hc_lt hpow_pos
    _ = (2 ^ m) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 2 ^ (m * (d + 1)) := (Nat.pow_mul 2 m (d + 1)).symm
    _ = 2 ^ ((d + 1) * m) := by rw [Nat.mul_comm]

/-- Exhaustive list of all bitstrings of length `n`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allBits, ih, Nat.pow_succ]
    omega

theorem allBits_elem_length (n : Nat) : ∀ y ∈ allBits n, y.length = n := by
  induction n with
  | zero =>
    intro y hy
    simp [allBits] at hy
    subst hy
    rfl
  | succ n ih =>
    intro y hy
    simp only [allBits, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> simp [ih z hz]

/-- Simple pairwise-distinctness predicate on lists. -/
def NoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

theorem noDup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : NoDup l) : NoDup (l.map f) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hnot, hxs⟩
    refine ⟨?_, ih hxs⟩
    intro hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hEq⟩
    have : y = x := hinj y x hEq
    subst this
    exact hnot hy

theorem noDup_append {α : Type} {l₁ l₂ : List α}
    (h₁ : NoDup l₁) (h₂ : NoDup l₂) (hdisj : ∀ x ∈ l₁, x ∉ l₂) : NoDup (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons x xs ih =>
    rcases h₁ with ⟨hnot, hxs⟩
    refine ⟨?_, ih hxs (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnot h1
    · exact hdisj x (List.mem_cons_self ..) h2

theorem allBits_noDup (n : Nat) : NoDup (allBits n) := by
  induction n with
  | zero => exact ⟨by simp, trivial⟩
  | succ n ih =>
    unfold allBits
    apply noDup_append
    · exact noDup_map_inj (fun _ _ h => List.cons.inj h |>.2) ih
    · exact noDup_map_inj (fun _ _ h => List.cons.inj h |>.2) ih
    · intro x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hEq⟩
      cases hEq

/-- Remove the first occurrence of `a` from a list (decidable equality). -/
def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

theorem eraseOne_length_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    (eraseOne a l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold eraseOne
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      simp only [List.mem_cons] at h
      rcases h with rfl | hxs
      · exact absurd rfl hxa
      · have := ih hxs; omega

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a x : α} {l : List α}
    (hmem : x ∈ l) (hne : x ≠ a) : x ∈ eraseOne a l := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    unfold eraseOne
    simp only [List.mem_cons] at hmem
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte]
      rcases hmem with rfl | hys
      · exact absurd hya hne
      · exact hys
    · simp only [hya, ↓reduceIte, List.mem_cons]
      rcases hmem with rfl | hys
      · exact Or.inl rfl
      · exact Or.inr (ih hys)

/-- Pigeonhole principle: any duplicate-free list `A` longer than `B` contains an element not in `B`. -/
theorem exists_mem_not_mem {α : Type} [DecidableEq α] {A B : List α}
    (hND : NoDup A) (hLen : B.length < A.length) : ∃ x ∈ A, x ∉ B := by
  induction A generalizing B with
  | nil => simp at hLen
  | cons a as ih =>
    rcases hND with ⟨hnot, has⟩
    by_cases haB : a ∈ B
    · have hlen' : (eraseOne a B).length < as.length := by
        have := eraseOne_length_of_mem haB
        simp only [List.length_cons] at hLen
        omega
      rcases ih has hlen' with ⟨x, hxas, hxnot⟩
      refine ⟨x, List.mem_cons_of_mem a hxas, ?_⟩
      intro hxB
      have hne : x ≠ a := fun hEq => hnot (hEq ▸ hxas)
      exact hxnot (mem_eraseOne_of_ne hxB hne)
    · exact ⟨a, List.mem_cons_self .., haB⟩

theorem exists_unqueried_bits (n : Nat) (avoid : List (List Bool)) (h : avoid.length < 2 ^ n) :
    ∃ y : List Bool, y.length = n ∧ y ∉ avoid := by
  have hlt : avoid.length < (allBits n).length := by rw [allBits_length]; exact h
  rcases exists_mem_not_mem (allBits_noDup n) hlt with ⟨y, hyMem, hyNot⟩
  exact ⟨y, allBits_elem_length n y hyMem, hyNot⟩

/-!
  ## 5. Stage-by-Stage Diagonalizing Unique-Witness Oracle `A`
-/

/-- Time bound of stage `i` on input length `n`. -/
noncomputable def stageTime (i n : Nat) : Nat :=
  let spec := enumSpec i
  spec.2.1 * (n + 1) ^ spec.2.2

/-- Strictly increasing sequence of diagonalization lengths `n_0 < n_1 < ...`. -/
noncomputable def stageLen : Nat → Nat
  | 0 =>
    let spec := enumSpec 0
    polyBeatsExpLen spec.2.1 spec.2.2 1
  | i + 1 =>
    let prev := stageLen i
    let prevT := stageTime i prev
    let spec := enumSpec (i + 1)
    polyBeatsExpLen spec.2.1 spec.2.2 (prev + prevT + 1)

theorem stageTime_lt_two_pow (i : Nat) :
    stageTime i (stageLen i) < 2 ^ (stageLen i) := by
  cases i with
  | zero =>
    unfold stageTime stageLen
    exact polyBeatsExpLen_lt _ _ _
  | succ i =>
    unfold stageTime stageLen
    exact polyBeatsExpLen_lt _ _ _

theorem stageLen_step_gt (i : Nat) :
    stageLen i + stageTime i (stageLen i) < stageLen (i + 1) := by
  have hge := polyBeatsExpLen_ge (enumSpec (i + 1)).2.1 (enumSpec (i + 1)).2.2
    (stageLen i + stageTime i (stageLen i) + 1)
  change stageLen i + stageTime i (stageLen i) + 1 ≤ stageLen (i + 1) at hge
  omega

theorem stageLen_strictMono {i j : Nat} (hlt : i < j) :
    stageLen i < stageLen j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := stageLen_step_gt j
    by_cases hEq : i = j
    · subst hEq; omega
    · have := ih (by omega); omega

theorem stageTime_lt_stageLen_of_lt {i j : Nat} (hlt : i < j) :
    stageTime i (stageLen i) < stageLen j := by
  have h1 := stageLen_step_gt i
  by_cases hEq : i + 1 = j
  · subst hEq; omega
  · have h2 := stageLen_strictMono (by omega : i + 1 < j)
    omega

theorem stageLen_injective {i j : Nat} (h : stageLen i = stageLen j) : i = j := by
  apply Classical.byContradiction
  intro hne
  by_cases hlt : i < j
  · have := stageLen_strictMono hlt; omega
  · have := stageLen_strictMono (by omega : j < i); omega

/-- Whether `n` belongs to the range of `stageLen`. -/
def isStageLen (n : Nat) : Prop := ∃ i : Nat, stageLen i = n

/-- Helper: choose the diagonalizing `(tag_k, secret_k)` for stage `k` given oracle `O_k`. -/
noncomputable def chooseStageEntry (k : Nat) (O_k : Lang) : Bool × List Bool :=
  let spec := enumSpec k
  let M := spec.1
  let n := stageLen k
  let t := stageTime k n
  let input := List.replicate n true
  let qs := M.queries O_k t (M.initConfig input)
  let avoid := qs.map List.tail
  let hex : ∃ y : List Bool, y.length = n ∧ y ∉ avoid := by
    apply exists_unqueried_bits n avoid
    have h1 : avoid.length = qs.length := List.length_map ..
    have h2 : qs.length ≤ t := M.queries_length_le O_k t (M.initConfig input)
    have h3 : t < 2 ^ n := stageTime_lt_two_pow k
    omega
  let y := Classical.choose hex
  let b := if M.status (M.run O_k t input).state = .accept then false else true
  (b, y)

theorem chooseStageEntry_spec (k : Nat) (O_k : Lang) :
    let M := (enumSpec k).1
    let n := stageLen k
    let t := stageTime k n
    let input := List.replicate n true
    let e := chooseStageEntry k O_k
    e.2.length = n ∧
    e.2 ∉ (M.queries O_k t (M.initConfig input)).map List.tail ∧
    e.1 = (if M.status (M.run O_k t input).state = .accept then false else true) := by
  unfold chooseStageEntry
  dsimp only
  have hex : ∃ y : List Bool, y.length = stageLen k ∧
      y ∉ ((enumSpec k).1.queries O_k (stageTime k (stageLen k))
            ((enumSpec k).1.initConfig (List.replicate (stageLen k) true))).map List.tail := by
    apply exists_unqueried_bits (stageLen k)
    have h1 : (((enumSpec k).1.queries O_k (stageTime k (stageLen k))
      ((enumSpec k).1.initConfig (List.replicate (stageLen k) true))).map List.tail).length =
      ((enumSpec k).1.queries O_k (stageTime k (stageLen k))
      ((enumSpec k).1.initConfig (List.replicate (stageLen k) true))).length := List.length_map ..
    have h2 := (enumSpec k).1.queries_length_le O_k (stageTime k (stageLen k))
      ((enumSpec k).1.initConfig (List.replicate (stageLen k) true))
    have h3 := stageTime_lt_two_pow k
    omega
  have hspec := Classical.choose_spec hex
  exact ⟨hspec.1, hspec.2, rfl⟩

/-- Build the finite-stage oracle induced by a prefix list of stage entries. -/
def listOracle (prev : List (Bool × List Bool)) : Lang := fun w =>
  (∃ (j : Nat) (hj : j < prev.length),
    let p := prev[j]'hj
    w = p.1 :: p.2) ∨
  (∃ n, ¬ isStageLen n ∧ w = false :: List.replicate n false)

/-- Finite-stage diagonalization choices for stages `0, ..., k - 1`. -/
noncomputable def stageOracleData : (k : Nat) → List (Bool × List Bool)
  | 0 => []
  | k + 1 =>
    let prev := stageOracleData k
    prev ++ [chooseStageEntry k (listOracle prev)]

theorem stageOracleData_succ (k : Nat) :
    stageOracleData (k + 1) = stageOracleData k ++ [chooseStageEntry k (listOracle (stageOracleData k))] :=
  rfl

theorem stageOracleData_length (k : Nat) : (stageOracleData k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stageOracleData_succ, List.length_append, ih]
    rfl

theorem stageOracleData_prefix {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (j : Nat) (hj : j < k₁) :
    (stageOracleData k₂)[j]'(by rw [stageOracleData_length]; omega) =
    (stageOracleData k₁)[j]'(by rw [stageOracleData_length]; omega) := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    by_cases hEq : k₁ = k₂ + 1
    · subst hEq; rfl
    · have hle' : k₁ ≤ k₂ := by omega
      have hstep : (stageOracleData (k₂ + 1))[j]'(by rw [stageOracleData_length]; omega) =
                   (stageOracleData k₂)[j]'(by rw [stageOracleData_length]; omega) := by
        simp only [stageOracleData_succ]
        exact List.getElem_append_left (by rw [stageOracleData_length]; omega)
      rw [hstep, ih hle']

/-- The finalized pair `(tag_i, secret_i)` chosen at stage `i`. -/
noncomputable def stageEntry (i : Nat) : Bool × List Bool :=
  (stageOracleData (i + 1))[i]'(by rw [stageOracleData_length]; omega)

theorem stageOracleData_getElem (k j : Nat) (hj : j < k) :
    (stageOracleData k)[j]'(by rw [stageOracleData_length]; omega) = stageEntry j := by
  unfold stageEntry
  exact stageOracleData_prefix (by omega : j + 1 ≤ k) j (by omega)

/-- The finite-stage oracle `O_k` used when simulating stage `k`. -/
def partialOracle (k : Nat) : Lang := fun w =>
  (∃ j < k, w = (stageEntry j).1 :: (stageEntry j).2) ∨
  (∃ n, ¬ isStageLen n ∧ w = false :: List.replicate n false)

theorem listOracle_stageOracleData (k : Nat) :
    listOracle (stageOracleData k) = partialOracle k := by
  funext w
  apply propext
  unfold listOracle partialOracle
  constructor
  · rintro (⟨j, hj, hEq⟩ | hdef)
    · left
      have hj' : j < k := by rwa [stageOracleData_length] at hj
      refine ⟨j, hj', ?_⟩
      simpa [stageOracleData_getElem k j hj'] using hEq
    · exact Or.inr hdef
  · rintro (⟨j, hj, hEq⟩ | hdef)
    · left
      have hj' : j < (stageOracleData k).length := by rw [stageOracleData_length]; exact hj
      refine ⟨j, hj', ?_⟩
      simpa [stageOracleData_getElem k j hj] using hEq
    · exact Or.inr hdef

theorem stageEntry_eq_choose (k : Nat) :
    stageEntry k = chooseStageEntry k (partialOracle k) := by
  unfold stageEntry
  simp only [stageOracleData_succ]
  rw [List.getElem_append_right (by rw [stageOracleData_length]; exact Nat.le_refl k)]
  simp only [stageOracleData_length, Nat.sub_self, List.getElem_cons_zero, listOracle_stageOracleData]

theorem stageEntry_spec (k : Nat) :
    let spec := enumSpec k
    let M := spec.1
    let n := stageLen k
    let t := stageTime k n
    let input := List.replicate n true
    let e := stageEntry k
    e.2.length = n ∧
    e.2 ∉ (M.queries (partialOracle k) t (M.initConfig input)).map List.tail ∧
    e.1 = (if M.status (M.run (partialOracle k) t input).state = .accept then false else true) := by
  dsimp only
  rw [stageEntry_eq_choose k]
  exact chooseStageEntry_spec k (partialOracle k)

/-- The complete diagonalizing unique-witness oracle `A`. -/
def diagOracle : Lang := fun w =>
  (∃ i : Nat, w = (stageEntry i).1 :: (stageEntry i).2) ∨
  (∃ n : Nat, ¬ isStageLen n ∧ w = false :: List.replicate n false)

/-- The diagonalizing language `L_A ∈ (NP ∩ coNP)^A \ P^A`. -/
def diagLang : Lang := fun x =>
  ∃ y : List Bool, y.length = x.length ∧ diagOracle (true :: y)

/-- Key structural property: `diagOracle` contains a UNIQUE tagged string at every length `n + 1`,
    so `¬ diagLang x` is equivalent to the existence of a `false`-tagged witness of length `x.length`. -/
theorem not_diagLang_iff (x : List Bool) :
    ¬ diagLang x ↔ ∃ y : List Bool, y.length = x.length ∧ diagOracle (false :: y) := by
  constructor
  · intro hnot
    by_cases hst : isStageLen x.length
    · rcases hst with ⟨i, hi⟩
      have hlen : (stageEntry i).2.length = x.length := by
        rw [(stageEntry_spec i).1, hi]
      cases htag : (stageEntry i).1 with
      | false =>
        refine ⟨(stageEntry i).2, hlen, Or.inl ⟨i, by rw [htag]⟩⟩
      | true =>
        exfalso
        apply hnot
        exact ⟨(stageEntry i).2, hlen, Or.inl ⟨i, by rw [htag]⟩⟩
    · refine ⟨List.replicate x.length false, List.length_replicate ..,
              Or.inr ⟨x.length, hst, rfl⟩⟩
  · rintro ⟨y, hylen, hfalse⟩ ⟨z, hzlen, htrue⟩
    rcases htrue with ⟨i, hi_eq⟩ | ⟨n, _, hn_eq⟩
    · injection hi_eq with htag_i hy_i
      have hlen_i : stageLen i = x.length := by
        have := (stageEntry_spec i).1
        rw [← hy_i] at this
        omega
      rcases hfalse with ⟨j, hj_eq⟩ | ⟨m, hm_not, hm_eq⟩
      · injection hj_eq with htag_j hy_j
        have hlen_j : stageLen j = x.length := by
          have := (stageEntry_spec j).1
          rw [← hy_j] at this
          omega
        have hij : i = j := stageLen_injective (by omega)
        subst hij
        rw [← htag_i] at htag_j
        cases htag_j
      · injection hm_eq with _ hrep
        have hm_len : m = x.length := by
          have := congrArg List.length hrep
          simp [hylen] at this
          omega
        exact hm_not ⟨i, by omega⟩
    · injection hn_eq with hcontra _
      cases hcontra

/-!
  ## 6. Proof that `diagLang ∉ P^diagOracle`
-/

theorem diagLang_not_inP_Oracle : ¬ InP_Oracle diagOracle diagLang := by
  rintro ⟨M, T, ⟨c, d, hPoly⟩, hDec⟩
  rcases enumSpec_surjective M c d with ⟨k, hk⟩
  let n := stageLen k
  let t := stageTime k n
  let input := List.replicate n true
  have hspec := stageEntry_spec k
  dsimp only at hspec
  have hM_eq : (enumSpec k).1 = M := by rw [hk]
  have ht_eq : t = c * (n + 1) ^ d := by
    unfold t stageTime
    rw [hk]
  -- Every query made by `M` at stage `k` under `partialOracle k` agrees with `diagOracle`.
  have hAgree : ∀ q ∈ M.queries (partialOracle k) t (M.initConfig input),
      partialOracle k q ↔ diagOracle q := by
    intro q hq
    have hqlen : q.length ≤ t := by
      have h := M.queries_elem_length_le (partialOracle k) t (M.initConfig input) q hq
      simpa [OracleDTM.initConfig] using h
    constructor
    · rintro (⟨j, _, hEq⟩ | hdef)
      · exact Or.inl ⟨j, hEq⟩
      · exact Or.inr hdef
    · rintro (⟨j, hEq⟩ | hdef)
      · left
        have hj_len : q.length = stageLen j + 1 := by
          rw [hEq, List.length_cons, (stageEntry_spec j).1]
        by_cases hjk : j < k
        · exact ⟨j, hjk, hEq⟩
        · exfalso
          by_cases hEqk : j = k
          · subst hEqk
            have hmem_tail : (stageEntry j).2 ∈
                (M.queries (partialOracle j) t (M.initConfig input)).map List.tail := by
              rw [List.mem_map]
              refine ⟨q, hq, ?_⟩
              rw [hEq]
              rfl
            have hnot_mem := hspec.2.1
            rw [hM_eq] at hnot_mem
            exact hnot_mem hmem_tail
          · have hkj : k < j := by omega
            have hlt : t < stageLen j := stageTime_lt_stageLen_of_lt hkj
            omega
      · exact Or.inr hdef
  have hrun_eq : M.run diagOracle t input = M.run (partialOracle k) t input :=
    M.runFrom_congr_of_queries (partialOracle k) diagOracle t (M.initConfig input) hAgree
  -- Compare `M.run diagOracle (T n) input` with `M.run diagOracle t input` via `T n ≤ t`.
  have hTn_le : T input.length ≤ t := by
    have hlen_in : input.length = n := List.length_replicate ..
    rw [hlen_in, ht_eq]
    exact hPoly n
  have ⟨hHalt, hIff⟩ := hDec input
  have hstat : M.run diagOracle t input = M.run diagOracle (T input.length) input := by
    have ⟨delta, hdelta⟩ := Nat.exists_eq_add_of_le hTn_le
    rw [hdelta]
    unfold OracleDTM.run
    rw [OracleDTM.runFrom_add]
    exact OracleDTM.runFrom_of_halted M diagOracle delta _ hHalt
  -- Check `diagLang input ↔ (stageEntry k).1 = true`.
  have hDiag_iff : diagLang input ↔ (stageEntry k).1 = true := by
    constructor
    · rintro ⟨y, hylen, hA⟩
      have hylen' : y.length = n := by simpa [input] using hylen
      rcases hA with ⟨j, hj⟩ | ⟨m, _, hm⟩
      · injection hj with htag hy
        have hlen_j : stageLen j = n := by
          have := (stageEntry_spec j).1
          rw [← hy] at this
          omega
        have hjk : j = k := stageLen_injective hlen_j
        subst hjk
        exact htag.symm
      · injection hm with hcontra _
        cases hcontra
    · intro htrue
      refine ⟨(stageEntry k).2, ?_, Or.inl ⟨k, by rw [htrue]⟩⟩
      simpa [input] using hspec.1
  have hTag := hspec.2.2
  rw [hM_eq] at hTag
  rw [← hrun_eq, hstat] at hTag
  by_cases hAcc : M.status (M.run diagOracle (T input.length) input).state = .accept
  · have hIn : diagLang input := hIff.mpr hAcc
    have hT : (stageEntry k).1 = true := hDiag_iff.mp hIn
    simp [hAcc] at hTag
    rw [hTag] at hT
    cases hT
  · have hNotIn : ¬ diagLang input := fun h => hAcc (hIff.mp h)
    simp [hAcc] at hTag
    exact hNotIn (hDiag_iff.mpr hTag)

/-!
  ## 7. Proof that `diagLang ∈ NP^diagOracle ∩ coNP^diagOracle`

  We construct an explicit 6-state, 2-tape linear-time verifier `tagVerifier (b : Bool)`
  that parses `encodePairBits x y = doubleBits x ++ [false, true] ++ y`, checks `|y| = |x|`
  using tape 1 as a unary counter, pushes `b :: y` onto the oracle query tape, and accepts
  iff `O (b :: y)`.
-/

/-- Explicit 6-state, 2-tape `OracleDTM` verifying `|y| = |x| ∧ O (b :: y)` on input
    `encodePairBits x y` in `|encodePairBits x y| + 1` steps.

    States:
    - 0: reading first bit of doubled pair from `x` (`0` -> 1, `1` -> 2, else reject)
    - 1: saw `0` as first bit of pair:
         if `0` -> write `bit1` on tape 1, move tape 1 right, goto 0;
         if `1` -> separator `[0, 1]`! push `b` to query buffer, move tape 1 left, goto 3;
         else reject
    - 2: saw `1` as first bit of pair:
         if `1` -> write `bit1` on tape 1, move tape 1 right, goto 0;
         else reject
    - 3: scanning `y` in lockstep with tape 1 moving left:
         if tape0 = bit `c` and tape1 = `bit1` -> push `c`, tape0 right, tape1 left, stay 3;
         if tape0 = `blank` and tape1 = `blank` -> query `(4, 5)`!
         else reject
    - 4: accept
    - 5: reject
-/
def tagVerifier (b : Bool) : OracleDTM where
  numWorkTapes := 1
  numStates := 5
  numExtraSyms := 0
  start := ⟨0, by omega⟩
  status := fun q =>
    if q.val = 4 then .accept
    else if q.val = 5 then .reject
    else .running
  stepFn := fun q s =>
    let s0 := s ⟨0, by omega⟩
    let s1 := s ⟨1, by omega⟩
    let stayBoth : Fin 2 → Sym 0 × Dir := fun i => (s i, .stay)
    match q.val with
    | 0 =>
      if s0 = Sym.bit0 then
        (⟨1, by omega⟩, fun i => if i.val = 0 then (s0, .right) else (s1, .stay), .noop)
      else if s0 = Sym.bit1 then
        (⟨2, by omega⟩, fun i => if i.val = 0 then (s0, .right) else (s1, .stay), .noop)
      else
        (⟨5, by omega⟩, stayBoth, .noop)
    | 1 =>
      if s0 = Sym.bit0 then
        (⟨0, by omega⟩, fun i => if i.val = 0 then (s0, .right) else (Sym.bit1, .right), .noop)
      else if s0 = Sym.bit1 then
        (⟨3, by omega⟩, fun i => if i.val = 0 then (s0, .right) else (s1, .left), .push b)
      else
        (⟨5, by omega⟩, stayBoth, .noop)
    | 2 =>
      if s0 = Sym.bit1 then
        (⟨0, by omega⟩, fun i => if i.val = 0 then (s0, .right) else (Sym.bit1, .right), .noop)
      else
        (⟨5, by omega⟩, stayBoth, .noop)
    | 3 =>
      if s0 = Sym.bit0 ∧ s1 = Sym.bit1 then
        (⟨3, by omega⟩, fun i => if i.val = 0 then (s0, .right) else (s1, .left), .push false)
      else if s0 = Sym.bit1 ∧ s1 = Sym.bit1 then
        (⟨3, by omega⟩, fun i => if i.val = 0 then (s0, .right) else (s1, .left), .push true)
      else if s0 = Sym.blank ∧ s1 = Sym.blank then
        (⟨5, by omega⟩, stayBoth, .query 4 5)
      else
        (⟨5, by omega⟩, stayBoth, .noop)
    | _ =>
      (⟨5, by omega⟩, stayBoth, .noop)

/-- Tape 1 representation with `k` ones strictly to the left of a blank head. -/
def counterTapeAtBlank (k : Nat) (right : List (Sym 0)) : Tape (Sym 0) :=
  { left := List.replicate k Sym.bit1, head := Sym.blank, right := right }

/-- Tape 1 representation during countdown phase with `k` ones remaining (head is `bit1` if `k > 0`). -/
def counterTapeReading : Nat → List (Sym 0) → Tape (Sym 0)
  | 0, right => { left := [], head := Sym.blank, right := right }
  | k + 1, right => { left := List.replicate k Sym.bit1, head := Sym.bit1, right := right }

def pairTapes (t0 t1 : Tape (Sym 0)) : Fin 2 → Tape (Sym 0) :=
  fun i => if i.val = 0 then t0 else t1

theorem funext_fin2 {α : Type} {f g : Fin 2 → α}
    (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩) : f = g := by
  funext i
  rcases i with ⟨iv, hiv⟩
  have : iv = 0 ∨ iv = 1 := by omega
  rcases this with rfl | rfl
  · exact h0
  · exact h1

theorem tagVerifier_mkState_eq {b : Bool} (n : Nat) (h : n < 6) :
    (⟨n, h⟩ : Fin ((tagVerifier b).numStates + 1)) = ⟨n, h⟩ := rfl

theorem tagVerifier_step_pair (b : Bool) (O : Lang) (a : Bool) (left0 : List (Sym 0))
    (tail : List Bool) (k : Nat) :
    (tagVerifier b).runFrom O 2
      { state := (⟨0, by omega⟩ : Fin 6)
        tapes := pairTapes (scanTape left0 (a :: a :: tail)) (counterTapeAtBlank k [])
        queryRev := [] } =
    { state := (⟨0, by omega⟩ : Fin 6)
      tapes := pairTapes (scanTape (Sym.ofBool a :: Sym.ofBool a :: left0) tail)
                         (counterTapeAtBlank (k + 1) [])
      queryRev := [] } := by
  have hrep : (Sym.bit1 : Sym 0) :: List.replicate k Sym.bit1 = List.replicate (k + 1) Sym.bit1 := by
    simp [List.replicate_succ]
  cases a <;> cases tail with
  | nil =>
    apply congrArg (fun t => ({ state := (⟨0, by omega⟩ : Fin 6), tapes := t, queryRev := [] } : OracleDTM.Config (tagVerifier b)))
    apply funext_fin2
    · rfl
    · change Tape.mk (Sym.bit1 :: List.replicate k Sym.bit1) Sym.blank [] = counterTapeAtBlank (k + 1) []
      simp [counterTapeAtBlank, hrep]
  | cons c cs =>
    apply congrArg (fun t => ({ state := (⟨0, by omega⟩ : Fin 6), tapes := t, queryRev := [] } : OracleDTM.Config (tagVerifier b)))
    apply funext_fin2
    · rfl
    · change Tape.mk (Sym.bit1 :: List.replicate k Sym.bit1) Sym.blank [] = counterTapeAtBlank (k + 1) []
      simp [counterTapeAtBlank, hrep]

theorem tagVerifier_phase1 (b : Bool) (O : Lang) (x : List Bool) (tail : List Bool) :
    ∀ (left0 : List (Sym 0)) (k : Nat),
      let c0 : OracleDTM.Config (tagVerifier b) :=
        { state := (⟨0, by omega⟩ : Fin 6)
          tapes := pairTapes (scanTape left0 (doubleBits x ++ tail)) (counterTapeAtBlank k [])
          queryRev := [] }
      (tagVerifier b).runFrom O (2 * x.length) c0 =
        { state := (⟨0, by omega⟩ : Fin 6)
          tapes := pairTapes (scanTape (((doubleBits x).map Sym.ofBool).reverse ++ left0) tail)
                             (counterTapeAtBlank (k + x.length) [])
          queryRev := [] } := by
  induction x with
  | nil =>
    intro left0 k
    simp [doubleBits, OracleDTM.runFrom]
  | cons a rest ih =>
    intro left0 k
    dsimp only
    have hlen : 2 * (a :: rest).length = 2 + 2 * rest.length := by simp; omega
    rw [hlen, OracleDTM.runFrom_add]
    simp only [doubleBits, List.cons_append]
    rw [tagVerifier_step_pair b O a left0 (doubleBits rest ++ tail) k]
    have hih := ih (Sym.ofBool a :: Sym.ofBool a :: left0) (k + 1)
    dsimp only at hih
    rw [hih]
    have hadd : k + 1 + rest.length = k + (rest.length + 1) := by omega
    simp only [List.length_cons, hadd, List.map_cons, List.reverse_cons, List.append_assoc,
               List.cons_append, List.nil_append]

theorem tagVerifier_phase2_step_ok (b : Bool) (O : Lang) (a : Bool) (left0 : List (Sym 0))
    (rest : List Bool) (k' : Nat) (right1 : List (Sym 0)) (acc : List Bool) :
    (tagVerifier b).step O
      { state := (⟨3, by omega⟩ : Fin 6)
        tapes := pairTapes (scanTape left0 (a :: rest)) (counterTapeReading (k' + 1) right1)
        queryRev := acc } =
    { state := (⟨3, by omega⟩ : Fin 6)
      tapes := pairTapes (scanTape (Sym.ofBool a :: left0) rest)
                         (counterTapeReading k' (Sym.bit1 :: right1))
      queryRev := a :: acc } := by
  cases a <;> cases rest <;> cases k' with
  | zero =>
    apply congrArg (fun t => ({ state := (⟨3, by omega⟩ : Fin 6), tapes := t, queryRev := _ } : OracleDTM.Config (tagVerifier b)))
    apply funext_fin2 <;> rfl
  | succ m =>
    apply congrArg (fun t => ({ state := (⟨3, by omega⟩ : Fin 6), tapes := t, queryRev := _ } : OracleDTM.Config (tagVerifier b)))
    apply funext_fin2 <;> rfl

theorem tagVerifier_phase2_step_short (b : Bool) (O : Lang) (a : Bool) (left0 : List (Sym 0))
    (rest : List Bool) (right1 : List (Sym 0)) (acc : List Bool) :
    ((tagVerifier b).step O
      { state := (⟨3, by omega⟩ : Fin 6)
        tapes := pairTapes (scanTape left0 (a :: rest)) (counterTapeReading 0 right1)
        queryRev := acc }).state = (⟨5, by omega⟩ : Fin 6) := by
  cases a <;> rfl

theorem tagVerifier_phase2 (b : Bool) (O : Lang) (y : List Bool) :
    ∀ (k : Nat) (left0 : List (Sym 0)) (right1 : List (Sym 0)) (acc : List Bool),
      let c : OracleDTM.Config (tagVerifier b) :=
        { state := (⟨3, by omega⟩ : Fin 6)
          tapes := pairTapes (scanTape left0 y) (counterTapeReading k right1)
          queryRev := acc }
      let cf := (tagVerifier b).runFrom O (y.length + 1) c
      (tagVerifier b).status cf.state ≠ .running ∧
      ((y.length = k ∧ O (acc.reverse ++ y)) ↔ (tagVerifier b).status cf.state = .accept) := by
  induction y with
  | nil =>
    intro k left0 right1 acc
    dsimp only
    cases k with
    | zero =>
      have hst : ((tagVerifier b).runFrom O 1
          { state := (⟨3, by omega⟩ : Fin 6)
            tapes := pairTapes (scanTape left0 []) (counterTapeReading 0 right1)
            queryRev := acc }).state =
          (if @decide (O acc.reverse) (Classical.propDecidable _) then (⟨4, by omega⟩ : Fin 6) else ⟨5, by omega⟩) := by
        by_cases hO : O acc.reverse
        · change (if @decide (O acc.reverse) (Classical.propDecidable _) then (⟨4, by omega⟩ : Fin 6) else ⟨5, by omega⟩) = _
          rfl
        · change (if @decide (O acc.reverse) (Classical.propDecidable _) then (⟨4, by omega⟩ : Fin 6) else ⟨5, by omega⟩) = _
          rfl
      simp only [List.length_nil, Nat.zero_add, List.append_nil, true_and]
      rw [hst]
      by_cases hO : O acc.reverse
      · simp only [hO, decide_true, ↓reduceIte]
        exact ⟨(fun h => by cases h), ⟨fun _ => rfl, fun _ => trivial⟩⟩
      · simp only [hO, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(fun h => by cases h), ⟨fun h => False.elim h, fun h => by cases h⟩⟩
    | succ k' =>
      have hst : ((tagVerifier b).runFrom O 1
          { state := (⟨3, by omega⟩ : Fin 6)
            tapes := pairTapes (scanTape left0 []) (counterTapeReading (k' + 1) right1)
            queryRev := acc }).state = (⟨5, by omega⟩ : Fin 6) := rfl
      simp only [List.length_nil, Nat.zero_add]
      rw [hst]
      refine ⟨(fun h => by cases h), ?_⟩
      constructor
      · intro ⟨hlen, _⟩; omega
      · intro h; cases h
  | cons a rest ih =>
    intro k left0 right1 acc
    dsimp only
    simp only [List.length_cons]
    rw [Nat.succ_add, OracleDTM.runFrom]
    cases k with
    | zero =>
      have hstep := tagVerifier_phase2_step_short b O a left0 rest right1 acc
      have hhalted : (tagVerifier b).status ((tagVerifier b).step O
          { state := (⟨3, by omega⟩ : Fin 6)
            tapes := pairTapes (scanTape left0 (a :: rest)) (counterTapeReading 0 right1)
            queryRev := acc }).state ≠ .running := by
        rw [hstep]; intro h; cases h
      rw [OracleDTM.runFrom_of_halted (tagVerifier b) O _ _ hhalted, hstep]
      refine ⟨(fun h => by cases h), ?_⟩
      constructor
      · intro ⟨hlen, _⟩; omega
      · intro h; cases h
    | succ k' =>
      rw [tagVerifier_phase2_step_ok b O a left0 rest k' right1 acc]
      have hih := ih k' (Sym.ofBool a :: left0) (Sym.bit1 :: right1) (a :: acc)
      simpa [List.reverse_cons, List.append_assoc] using hih

theorem tagVerifier_sep (b : Bool) (O : Lang) (left0 : List (Sym 0)) (k : Nat) (y : List Bool) :
    (tagVerifier b).runFrom O 2
      { state := (⟨0, by omega⟩ : Fin 6)
        tapes := pairTapes (scanTape left0 ([false, true] ++ y)) (counterTapeAtBlank k [])
        queryRev := [] } =
    { state := (⟨3, by omega⟩ : Fin 6)
      tapes := pairTapes (scanTape (Sym.bit1 :: Sym.bit0 :: left0) y)
                         (counterTapeReading k [Sym.blank])
      queryRev := [b] } := by
  cases y <;> cases k with
  | zero =>
    apply congrArg (fun t => ({ state := (⟨3, by omega⟩ : Fin 6), tapes := t, queryRev := [b] } : OracleDTM.Config (tagVerifier b)))
    apply funext_fin2 <;> rfl
  | succ m =>
    apply congrArg (fun t => ({ state := (⟨3, by omega⟩ : Fin 6), tapes := t, queryRev := [b] } : OracleDTM.Config (tagVerifier b)))
    apply funext_fin2 <;> rfl

theorem tagVerifier_correct (b : Bool) (O : Lang) (x y : List Bool) :
    let w := encodePairBits x y
    let cf := (tagVerifier b).run O (w.length + 1) w
    (tagVerifier b).status cf.state ≠ .running ∧
    ((y.length = x.length ∧ O (b :: y)) ↔ (tagVerifier b).status cf.state = .accept) := by
  dsimp only
  have hlen : (encodePairBits x y).length + 1 = 2 * x.length + 2 + (y.length + 1) := by
    simp [encodePairBits, doubleBits_length]; omega
  unfold OracleDTM.run
  rw [hlen,
      OracleDTM.runFrom_add (tagVerifier b) O (2 * x.length + 2) (y.length + 1),
      OracleDTM.runFrom_add (tagVerifier b) O (2 * x.length) 2]
  have hinit : (tagVerifier b).initConfig (encodePairBits x y) =
      { state := (⟨0, by omega⟩ : Fin 6)
        tapes := pairTapes (scanTape [] (doubleBits x ++ ([false, true] ++ y)))
                           (counterTapeAtBlank 0 [])
        queryRev := [] } := by
    have hEq : encodePairBits x y = doubleBits x ++ ([false, true] ++ y) := by
      simp [encodePairBits, List.append_assoc]
    rw [hEq]
    cases hlist : doubleBits x ++ ([false, true] ++ y) with
    | nil =>
      have : (doubleBits x ++ ([false, true] ++ y)).length = 0 := by rw [hlist]; rfl
      simp at this
    | cons c cs =>
      apply congrArg (fun t => ({ state := (⟨0, by omega⟩ : Fin 6), tapes := t, queryRev := [] } : OracleDTM.Config (tagVerifier b)))
      apply funext_fin2 <;> rfl
  rw [hinit]
  have hp1 := tagVerifier_phase1 b O x ([false, true] ++ y) [] 0
  dsimp only at hp1
  rw [hp1]
  simp only [Nat.zero_add]
  rw [tagVerifier_sep b O (((doubleBits x).map Sym.ofBool).reverse ++ []) x.length y]
  have hp2 := tagVerifier_phase2 b O y x.length
    (Sym.bit1 :: Sym.bit0 :: (((doubleBits x).map Sym.ofBool).reverse ++ [])) [Sym.blank] [b]
  simpa using hp2

theorem diagLang_inNP_Oracle : InNP_Oracle diagOracle diagLang := by
  refine ⟨tagVerifier true, fun n => n + 1, fun n => n,
          PolyBound.add_const 1, PolyBound.add_const 0, ?_, ?_⟩
  · intro x y _
    exact (tagVerifier_correct true diagOracle x y).1
  · intro x
    dsimp only
    constructor
    · rintro ⟨y, hylen, hA⟩
      refine ⟨y, by omega, (tagVerifier_correct true diagOracle x y).2.mp ⟨hylen, hA⟩⟩
    · rintro ⟨y, _, hAcc⟩
      have ⟨hylen, hA⟩ := (tagVerifier_correct true diagOracle x y).2.mpr hAcc
      exact ⟨y, hylen, hA⟩

theorem diagLang_inCoNP_Oracle : InCoNP_Oracle diagOracle diagLang := by
  refine ⟨tagVerifier false, fun n => n + 1, fun n => n,
          PolyBound.add_const 1, PolyBound.add_const 0, ?_, ?_⟩
  · intro x y _
    exact (tagVerifier_correct false diagOracle x y).1
  · intro x
    dsimp only
    rw [not_diagLang_iff x]
    constructor
    · rintro ⟨y, hylen, hA⟩
      refine ⟨y, by omega, (tagVerifier_correct false diagOracle x y).2.mp ⟨hylen, hA⟩⟩
    · rintro ⟨y, _, hAcc⟩
      have ⟨hylen, hA⟩ := (tagVerifier_correct false diagOracle x y).2.mpr hAcc
      exact ⟨y, hylen, hA⟩

/-!
  ## 8. Main Relativization Barrier Theorems
-/

/-- **Relativization Separation (`(NP ∩ coNP)^A ≠ P^A`)**:
    There exist an oracle `A` and a language `L` such that `L ∈ NP^A ∩ coNP^A`
    and `L ∉ P^A`. -/
theorem relativization_barrier_NP_inter_coNP_ne_P :
    ∃ (A L : Lang), InNP_Oracle A L ∧ InCoNP_Oracle A L ∧ ¬ InP_Oracle A L :=
  ⟨diagOracle, diagLang, diagLang_inNP_Oracle, diagLang_inCoNP_Oracle, diagLang_not_inP_Oracle⟩

/-- **Relativization Collapse for `DIV`**:
    There exists an oracle `B` relative to which `DIV ∈ P^B`. -/
theorem relativization_collapse_DIV :
    ∃ (B : Lang), InP_Oracle B DIV :=
  ⟨DIV, InP_Oracle_self DIV⟩

end NeonLean
