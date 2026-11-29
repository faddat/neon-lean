/-
  NeonLean/ShubSmaleBarrier.lean

  Direction A — Stage 3: Exact Shub–Smale τ-Complexity Model (`IntSLP`),
  Modular Homomorphism, Magnitude Bounds, and the Exact Cryptanalytic Target Conjecture.

  1. Exact integer straight-line programs (`IntSLP`) over `ℤ` (`one`, `add`, `sub`, `mul`).
  2. Exact modular homomorphism (`IntSLP.toModSLP_eval`):
     evaluating `P.toModSLP` modulo any `N ≥ 1` matches `P.eval % N` identically,
     preserving gate count `P.toModSLP.size = P.size`.
  3. Double-exponential growth theorem (`doubleExpSLP_eval`, `doubleExpSLP_size`):
     `τ(2^(2^k)) ≤ k + 2`, proving formally that exponential magnitude alone is NOT
     an obstruction to `poly(log k)`-size SLPs for `k!`.
  4. Universal double-exponential magnitude bound (`IntSLP.eval_natAbs_le`):
     every `IntSLP` of size `s` computes an integer of absolute value `≤ 2^(2^s)`.
  5. Exact formal target conjecture `ShubSmaleSmoothHard` and conditional cryptanalytic breaks:
     - `neg_shubSmaleSmoothHard_breaks_rsa`: refuting `ShubSmaleSmoothHard` yields a
       modulus-independent `poly(log k)`-size `ModSLP` family that deterministically breaks
       EVERY valid RSA key `(N, p, q, e)`.
     - `neg_shubSmaleSmoothHard_inverts_blum_rabin`: refuting `ShubSmaleSmoothHard`
       deterministically inverts the Rabin trapdoor on EVERY Blum integer `N = p * q`.
-/

import NeonLean.Encoding
import NeonLean.Div
import NeonLean.Crypto
import NeonLean.AlgebraicAttack

namespace NeonLean

/-!
  ## 1. Exact Integer Straight-Line Programs (`IntSLP`) — Shub–Smale τ-Complexity
-/

/-- A single arithmetic gate in an exact integer straight-line program over `ℤ`
    (the Shub–Smale τ-complexity model). -/
inductive IntGate where
  | one : IntGate
  | add (i j : Nat) : IntGate
  | sub (i j : Nat) : IntGate
  | mul (i j : Nat) : IntGate
  deriving DecidableEq, Repr

/-- An integer straight-line program is a sequence of `IntGate`s. -/
abbrev IntSLP := List IntGate

def IntSLP.size (P : IntSLP) : Nat := P.length

def readIntReg (regs : List Int) (i : Nat) : Int :=
  regs.getD i 0

def IntGate.eval (regs : List Int) : IntGate → Int
  | .one => 1
  | .add i j => readIntReg regs i + readIntReg regs j
  | .sub i j => readIntReg regs i - readIntReg regs j
  | .mul i j => readIntReg regs i * readIntReg regs j

def IntSLP.execAux (regs : List Int) : IntSLP → List Int
  | [] => regs
  | g :: gs => IntSLP.execAux (regs ++ [g.eval regs]) gs

def IntSLP.eval (P : IntSLP) : Int :=
  (IntSLP.execAux [] P).getLastD 0

/-- Compile an `IntGate` directly to a `ModGate` (1-to-1 gate preserving). -/
def IntGate.toModGate : IntGate → ModGate
  | .one => .const 1
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

/-- Compile an `IntSLP` directly to a `ModSLP` (same gate count, independent of modulus `N`). -/
def IntSLP.toModSLP (P : IntSLP) : ModSLP :=
  P.map IntGate.toModGate

theorem IntSLP.toModSLP_size (P : IntSLP) : P.toModSLP.size = P.size := by
  simp [IntSLP.toModSLP, ModSLP.size, IntSLP.size]

/-!
  ## 2. Exact Modular Homomorphism (`IntSLP.toModSLP_eval`)
-/

/-- Canonical reduction of a list of integers modulo `N` into `Nat` residues in `[0, N)`. -/
def reduceRegs (N : Nat) (regs : List Int) : List Nat :=
  regs.map (fun z => (z % (N : Int)).toNat)

theorem readReg_reduceRegs {N : Nat} (hN : 0 < N) (regs : List Int) (i : Nat) :
    ((readReg (reduceRegs N regs) i : Nat) : Int) = readIntReg regs i % (N : Int) := by
  induction regs generalizing i with
  | nil =>
    simp [reduceRegs, readReg, readIntReg]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [reduceRegs, List.map_cons, readReg, readIntReg, List.getD_cons_zero]
      exact Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
    | succ i' =>
      simp only [reduceRegs, List.map_cons, readReg, readIntReg, List.getD_cons_succ]
      exact ih i'

theorem intGate_toModGate_eval {N : Nat} (hN : 0 < N) (regs : List Int) (g : IntGate) :
    (g.toModGate.eval N (reduceRegs N regs) : Int) = g.eval regs % (N : Int) := by
  have hNint : (0 : Int) < (N : Int) := by omega
  cases g with
  | one =>
    simp [IntGate.toModGate, ModGate.eval, IntGate.eval, Int.natCast_emod]
  | add i j =>
    simp only [IntGate.toModGate, ModGate.eval, IntGate.eval]
    rw [Int.natCast_emod, Int.natCast_add, readReg_reduceRegs hN, readReg_reduceRegs hN,
        ← Int.add_emod]
  | mul i j =>
    simp only [IntGate.toModGate, ModGate.eval, IntGate.eval]
    rw [Int.natCast_emod, Int.natCast_mul, readReg_reduceRegs hN, readReg_reduceRegs hN,
        ← Int.mul_emod]
  | sub i j =>
    simp only [IntGate.toModGate, ModGate.eval, IntGate.eval]
    have ha : ((readReg (reduceRegs N regs) i : Nat) : Int) = readIntReg regs i % (N : Int) :=
      readReg_reduceRegs hN regs i
    have hb : ((readReg (reduceRegs N regs) j : Nat) : Int) = readIntReg regs j % (N : Int) :=
      readReg_reduceRegs hN regs j
    have hb_lt' : ((readReg (reduceRegs N regs) j : Nat) : Int) < (N : Int) := by
      rw [hb]; exact Int.emod_lt_of_pos _ hNint
    have hb_mod : readReg (reduceRegs N regs) j % N = readReg (reduceRegs N regs) j :=
      Nat.mod_eq_of_lt (by omega)
    rw [hb_mod]
    have hcast : (((readReg (reduceRegs N regs) i + (N - readReg (reduceRegs N regs) j) : Nat) : Int)) =
                 ((readReg (reduceRegs N regs) i : Nat) : Int) -
                 ((readReg (reduceRegs N regs) j : Nat) : Int) + (N : Int) * 1 := by
      omega
    rw [Int.natCast_emod, hcast, Int.add_mul_emod_self_left, ha, hb, ← Int.sub_emod]

theorem IntSLP.execAux_toModSLP {N : Nat} (hN : 0 < N) (regs : List Int) (P : IntSLP) :
    ModSLP.execAux N (reduceRegs N regs) P.toModSLP = reduceRegs N (IntSLP.execAux regs P) := by
  induction P generalizing regs with
  | nil => rfl
  | cons g gs ih =>
    simp only [IntSLP.toModSLP, List.map_cons, ModSLP.execAux, IntSLP.execAux]
    have hv : g.toModGate.eval N (reduceRegs N regs) = (g.eval regs % (N : Int)).toNat := by
      have h := intGate_toModGate_eval hN regs g
      have hnn : 0 ≤ g.eval regs % (N : Int) := Int.emod_nonneg _ (by omega)
      have h2 : (((g.eval regs % (N : Int)).toNat : Nat) : Int) = g.eval regs % (N : Int) :=
        Int.toNat_of_nonneg hnn
      exact Int.ofNat.inj (h.trans h2.symm)
    rw [hv]
    have happ : reduceRegs N regs ++ [(g.eval regs % (N : Int)).toNat] =
                reduceRegs N (regs ++ [g.eval regs]) := by
      simp [reduceRegs]
    rw [happ]
    exact ih (regs ++ [g.eval regs])

theorem getLastD_reduceRegs {N : Nat} (hN : 0 < N) (l : List Int) :
    ((reduceRegs N l).getLastD 0 : Int) = l.getLastD 0 % (N : Int) := by
  induction l with
  | nil => simp [reduceRegs]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [reduceRegs, List.map_cons, List.map_nil, List.getLastD]
      exact Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
    | cons b bs =>
      have h1 : (reduceRegs N (a :: b :: bs)).getLastD 0 = (reduceRegs N (b :: bs)).getLastD 0 := rfl
      have h2 : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
      rw [h1, h2]
      exact ih

/-- **Exact Modular Homomorphism Theorem**:
    For every `IntSLP` `P` and every modulus `N ≥ 1`, executing `P.toModSLP` modulo `N`
    yields `(P.eval % N).toNat`, and if `P.eval = (M : Int)` for `M : ℕ`, then
    `P.toModSLP.eval N = M % N`. -/
theorem IntSLP.toModSLP_eval {N : Nat} (hN : 0 < N) (P : IntSLP) :
    (P.toModSLP.eval N : Int) = P.eval % (N : Int) := by
  unfold ModSLP.eval IntSLP.eval
  have hnil : ([] : List Nat) = reduceRegs N [] := rfl
  rw [hnil, IntSLP.execAux_toModSLP hN [] P]
  exact getLastD_reduceRegs hN (IntSLP.execAux [] P)

theorem IntSLP.toModSLP_eval_of_nat {N M : Nat} (hN : 0 < N) (P : IntSLP)
    (hEval : P.eval = (M : Int)) :
    P.toModSLP.eval N = M % N := by
  have h := P.toModSLP_eval hN
  rw [hEval, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

/-!
  ## 3. Double-Exponential Growth in Linear τ-Complexity (`τ(2^(2^k)) ≤ k + 2`)
-/

/-- Straight-line program computing `2^(2^k)` in `k + 2` gates:
    gate 0 = `1`, gate 1 = `1 + 1 = 2`, gate `i + 2` = `(gate (i + 1))^2`. -/
def doubleExpSLP : Nat → IntSLP
  | 0 => [.one, .add 0 0]
  | k + 1 => doubleExpSLP k ++ [.mul (k + 1) (k + 1)]

theorem doubleExpSLP_size (k : Nat) : (doubleExpSLP k).size = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : doubleExpSLP (k + 1) = doubleExpSLP k ++ [.mul (k + 1) (k + 1)] := rfl
    unfold IntSLP.size at ih ⊢
    rw [hstep, List.length_append, ih]
    simp

theorem IntSLP.execAux_append (regs : List Int) (P Q : IntSLP) :
    IntSLP.execAux regs (P ++ Q) = IntSLP.execAux (IntSLP.execAux regs P) Q := by
  induction P generalizing regs with
  | nil => rfl
  | cons g gs ih => simp [IntSLP.execAux, ih]

theorem readIntReg_append_last (regs : List Int) (v : Int) :
    readIntReg (regs ++ [v]) regs.length = v := by
  unfold readIntReg
  simp [List.getD_eq_getElem?_getD]

theorem getLastD_eq_readIntReg (l : List Int) (h : 0 < l.length) :
    l.getLastD 0 = readIntReg l (l.length - 1) := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [readIntReg]
    | cons b bs =>
      have hpos : 0 < (b :: bs).length := by simp
      have hih := ih hpos
      have hgl : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
      rw [hgl, hih]
      unfold readIntReg
      simp [List.getD_eq_getElem?_getD]

theorem doubleExpSLP_exec (k : Nat) :
    let regs := IntSLP.execAux [] (doubleExpSLP k)
    regs.length = k + 2 ∧ readIntReg regs (k + 1) = ((2 ^ (2 ^ k) : Nat) : Int) := by
  induction k with
  | zero =>
    simp [doubleExpSLP, IntSLP.execAux, IntGate.eval, readIntReg]
  | succ k ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hlen, hval⟩
    have hsucc : doubleExpSLP (k + 1) = doubleExpSLP k ++ [.mul (k + 1) (k + 1)] := rfl
    rw [hsucc, IntSLP.execAux_append]
    let regs := IntSLP.execAux [] (doubleExpSLP k)
    have hregs_len : regs.length = k + 2 := hlen
    have hstep : IntSLP.execAux regs [.mul (k + 1) (k + 1)] =
        regs ++ [readIntReg regs (k + 1) * readIntReg regs (k + 1)] := rfl
    rw [hstep, hval]
    constructor
    · simp [hregs_len]
    · have hk : k + 1 + 1 = regs.length := by omega
      rw [hk, readIntReg_append_last, ← Int.natCast_mul, ← Nat.pow_add]
      have hexp : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [hexp]

/-- **Double-Exponential Growth Theorem**: `doubleExpSLP k` has size `k + 2` and computes
    `2^(2^k)` exactly, proving that large integer magnitude alone does not rule out
    small straight-line programs. -/
theorem doubleExpSLP_eval (k : Nat) :
    (doubleExpSLP k).eval = ((2 ^ (2 ^ k) : Nat) : Int) := by
  have ⟨hlen, hval⟩ := doubleExpSLP_exec k
  unfold IntSLP.eval
  rw [getLastD_eq_readIntReg _ (by omega), hlen]
  simpa using hval

/-!
  ## 4. Universal Double-Exponential Magnitude Upper Bound for `IntSLP`
-/

theorem IntSLP.execAux_bound (P : IntSLP) :
    ∀ (regs : List Int),
      (∀ z ∈ regs, z.natAbs ≤ 2 ^ (2 ^ regs.length)) →
      ∀ z ∈ IntSLP.execAux regs P, z.natAbs ≤ 2 ^ (2 ^ (regs.length + P.length)) := by
  induction P with
  | nil =>
    intro regs hregs z hz
    simpa [IntSLP.execAux] using hregs z hz
  | cons g gs ih =>
    intro regs hregs z hz
    simp only [IntSLP.execAux] at hz
    have hstep_bound : (g.eval regs).natAbs ≤ 2 ^ (2 ^ (regs.length + 1)) := by
      have hread : ∀ i, (readIntReg regs i).natAbs ≤ 2 ^ (2 ^ regs.length) := by
        intro i
        unfold readIntReg
        rw [List.getD_eq_getElem?_getD]
        cases hget : regs[i]? with
        | none => simp
        | some v =>
          simp only [Option.getD_some]
          exact hregs v (List.mem_of_getElem? hget)
      have hpow_step : 2 ^ (2 ^ regs.length) * 2 ^ (2 ^ regs.length) = 2 ^ (2 ^ (regs.length + 1)) := by
        rw [← Nat.pow_add]
        have : 2 ^ regs.length + 2 ^ regs.length = 2 ^ (regs.length + 1) := by
          rw [Nat.pow_succ]; omega
        rw [this]
      have hpow_ge2 : 2 ≤ 2 ^ (2 ^ regs.length) := by
        have h1 : 1 ≤ 2 ^ regs.length := Nat.one_le_pow _ _ (by omega)
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (2 ^ regs.length) := Nat.pow_le_pow_right (by omega) h1
      cases g with
      | one =>
        simp only [IntGate.eval, Int.natAbs_one]
        exact Nat.one_le_pow _ _ (by omega)
      | add i j =>
        simp only [IntGate.eval]
        have h1 := Int.natAbs_add_le (readIntReg regs i) (readIntReg regs j)
        have hi := hread i
        have hj := hread j
        have hsum : 2 ^ (2 ^ regs.length) + 2 ^ (2 ^ regs.length) ≤
                    2 ^ (2 ^ regs.length) * 2 ^ (2 ^ regs.length) := by
          calc 2 ^ (2 ^ regs.length) + 2 ^ (2 ^ regs.length)
              = 2 * 2 ^ (2 ^ regs.length) := by omega
            _ ≤ 2 ^ (2 ^ regs.length) * 2 ^ (2 ^ regs.length) :=
              Nat.mul_le_mul_right _ hpow_ge2
        omega
      | sub i j =>
        simp only [IntGate.eval]
        have hsub_eq : readIntReg regs i - readIntReg regs j =
                       readIntReg regs i + (-readIntReg regs j) := by omega
        rw [hsub_eq]
        have h1 := Int.natAbs_add_le (readIntReg regs i) (-readIntReg regs j)
        rw [Int.natAbs_neg] at h1
        have hi := hread i
        have hj := hread j
        have hsum : 2 ^ (2 ^ regs.length) + 2 ^ (2 ^ regs.length) ≤
                    2 ^ (2 ^ regs.length) * 2 ^ (2 ^ regs.length) := by
          calc 2 ^ (2 ^ regs.length) + 2 ^ (2 ^ regs.length)
              = 2 * 2 ^ (2 ^ regs.length) := by omega
            _ ≤ 2 ^ (2 ^ regs.length) * 2 ^ (2 ^ regs.length) :=
              Nat.mul_le_mul_right _ hpow_ge2
        omega
      | mul i j =>
        simp only [IntGate.eval, Int.natAbs_mul]
        have hi := hread i
        have hj := hread j
        calc (readIntReg regs i).natAbs * (readIntReg regs j).natAbs
            ≤ 2 ^ (2 ^ regs.length) * 2 ^ (2 ^ regs.length) := Nat.mul_le_mul hi hj
          _ = 2 ^ (2 ^ (regs.length + 1)) := hpow_step
    have hregs' : ∀ w ∈ regs ++ [g.eval regs], w.natAbs ≤ 2 ^ (2 ^ (regs ++ [g.eval regs]).length) := by
      intro w hw
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      rcases List.mem_append.mp hw with h1 | h2
      · have hle := hregs w h1
        have hmon : 2 ^ (2 ^ regs.length) ≤ 2 ^ (2 ^ (regs.length + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      · simp only [List.mem_singleton] at h2
        subst h2
        exact hstep_bound
    have hrec := ih (regs ++ [g.eval regs]) hregs' z hz
    simp only [List.length_append, List.length_cons, List.length_nil] at hrec ⊢
    have hEq : regs.length + 1 + gs.length = regs.length + (gs.length + 1) := by omega
    rwa [hEq] at hrec

/-- **Universal Magnitude Bound**: Every `IntSLP` `P` of size `s` computes an integer
    with `|P.eval| ≤ 2^(2^s)`. -/
theorem IntSLP.eval_natAbs_le (P : IntSLP) : P.eval.natAbs ≤ 2 ^ (2 ^ P.size) := by
  unfold IntSLP.eval IntSLP.size
  have hall := IntSLP.execAux_bound P [] (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add] at hall
  cases hlist : IntSLP.execAux [] P with
  | nil => simp
  | cons a rest =>
    have hmem : (a :: rest).getLastD 0 ∈ a :: rest := by
      clear hall hlist
      induction rest generalizing a with
      | nil => simp
      | cons b bs ih =>
        have hgl : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
        rw [hgl]
        exact List.mem_cons_of_mem a (ih b)
    exact hall _ (hlist ▸ hmem)

/-!
  ## 5. Exact Shub–Smale Target Conjecture and Cryptanalytic Consequence Theorems
-/

/-- **Formal Target Conjecture (`ShubSmaleSmoothHard`)**:
    There is no polynomial-size family of integer straight-line programs
    `(P k).size ≤ c * (bitLen k + 1)^d` computing a `k`-smooth divisor-indicator multiple `M_k`
    (such as `k!`, `lcm(1..k)`, or `k#`).

    - Refuting this conjecture breaks EVERY RSA and Blum-Rabin key deterministically in
      non-uniform polynomial arithmetic size (`P/poly`).
    - Proving this conjecture requires establishing super-polynomial lower bounds on
      integer straight-line programs (`τ`-complexity), a major open problem in algebraic
      complexity theory. -/
def ShubSmaleSmoothHard : Prop :=
  ¬ ∃ (c d : Nat) (P : Nat → IntSLP),
    ∀ k : Nat, (P k).size ≤ c * (bitLen k + 1) ^ d ∧
      ∃ M : Nat, IsSmoothMultiple k M ∧ (P k).eval = (M : Int)

/-- **Shub–Smale Threat to RSA Theorem**:
    If `¬ ShubSmaleSmoothHard`, then there exist universal constants `c, d : Nat` and a
    **modulus-independent** `ModSLP` family `prog : Nat → ModSLP` of gate size
    `≤ c * (bitLen k + 1)^d` that deterministically breaks EVERY valid RSA key `(N, p, q, e)`:
    recovering `{p, q}`, recovering `d_priv < φ(N)`, decrypting every message `m < N`,
    and querying the circuit at most `bitLen N` times. -/
theorem neg_shubSmaleSmoothHard_breaks_rsa (hRefute : ¬ ShubSmaleSmoothHard) :
    ∃ (c d : Nat) (prog : Nat → ModSLP),
      (∀ k, (prog k).size ≤ c * (bitLen k + 1) ^ d) ∧
      (∀ (N p q e : Nat), ValidRSAKey N p q e →
        let res := rsaRecoverKey (slpDivOracle (fun _ k => prog k) N) N e
        ((res.1 = p ∧ res.2.1 = q) ∨ (res.1 = q ∧ res.2.1 = p)) ∧
        res.2.2.1 < rsaPhi p q ∧
        (e * res.2.2.1) % rsaPhi p q = 1 ∧
        (∀ m, m < N → ((m ^ e % N) ^ res.2.2.1) % N = m) ∧
        res.2.2.2 ≤ bitLen N) := by
  have hex : ∃ (c d : Nat) (P : Nat → IntSLP),
      ∀ k : Nat, (P k).size ≤ c * (bitLen k + 1) ^ d ∧
        ∃ M : Nat, IsSmoothMultiple k M ∧ (P k).eval = (M : Int) := by
    apply Classical.byContradiction
    intro hno
    exact hRefute hno
  rcases hex with ⟨c, d, P, hP⟩
  refine ⟨c, d, fun k => (P k).toModSLP, ?_, ?_⟩
  · intro k
    rw [IntSLP.toModSLP_size]
    exact (hP k).1
  · intro N p q e hKey
    have hN2 : 2 ≤ N := by
      rcases hKey with ⟨⟨hp, hq, _, rfl⟩, _, _⟩
      calc 2 ≤ 2 * 2 := by omega
        _ ≤ p * q := Nat.mul_le_mul hp.1 hq.1
    have hSmooth : ∀ k, ∃ M, IsSmoothMultiple k M ∧ ((P k).toModSLP).eval N = M % N := by
      intro k
      rcases (hP k).2 with ⟨M, hM, hEval⟩
      exact ⟨M, hM, (P k).toModSLP_eval_of_nat (by omega) hEval⟩
    have hOracle := slpDivOracle_correct (fun _ k => (P k).toModSLP) hN2 hSmooth
    exact rsaRecoverKey_breaks_rsa hKey (slpDivOracle (fun _ k => (P k).toModSLP) N) hOracle

/-- **Shub–Smale Threat to Rabin Theorem**:
    If `¬ ShubSmaleSmoothHard`, then there exist universal constants `c, d : Nat` and a
    modulus-independent `ModSLP` family `prog : Nat → ModSLP` of gate size
    `≤ c * (bitLen k + 1)^d` that deterministically inverts the Rabin squaring map
    `m ↦ m^2 mod N` on EVERY Blum integer `N = p * q` in at most `bitLen N` evaluations. -/
theorem neg_shubSmaleSmoothHard_inverts_blum_rabin (hRefute : ¬ ShubSmaleSmoothHard) :
    ∃ (c d : Nat) (prog : Nat → ModSLP),
      (∀ k, (prog k).size ≤ c * (bitLen k + 1) ^ d) ∧
      (∀ (N p q m : Nat), IsBlumModulus N p q →
        let ciph := (m * m) % N
        let res := rabinInvertBlum (slpDivOracle (fun _ k => prog k) N) N ciph
        res.1 < N ∧ (res.1 * res.1) % N = ciph ∧ res.2 ≤ bitLen N) := by
  have hex : ∃ (c d : Nat) (P : Nat → IntSLP),
      ∀ k : Nat, (P k).size ≤ c * (bitLen k + 1) ^ d ∧
        ∃ M : Nat, IsSmoothMultiple k M ∧ (P k).eval = (M : Int) := by
    apply Classical.byContradiction
    intro hno
    exact hRefute hno
  rcases hex with ⟨c, d, P, hP⟩
  refine ⟨c, d, fun k => (P k).toModSLP, ?_, ?_⟩
  · intro k
    rw [IntSLP.toModSLP_size]
    exact (hP k).1
  · intro N p q m hBlum
    have hN2 : 2 ≤ N := by
      rcases hBlum with ⟨⟨hp, hq, _, rfl⟩, _, _⟩
      calc 2 ≤ 2 * 2 := by omega
        _ ≤ p * q := Nat.mul_le_mul hp.1 hq.1
    have hSmooth : ∀ k, ∃ M, IsSmoothMultiple k M ∧ ((P k).toModSLP).eval N = M % N := by
      intro k
      rcases (hP k).2 with ⟨M, hM, hEval⟩
      exact ⟨M, hM, (P k).toModSLP_eval_of_nat (by omega) hEval⟩
    have hOracle := slpDivOracle_correct (fun _ k => (P k).toModSLP) hN2 hSmooth
    exact rabinInvertBlum_inverts hBlum (slpDivOracle (fun _ k => (P k).toModSLP) N) hOracle

end NeonLean
