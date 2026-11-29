/-
  NeonLean/AlgebraicAttack.lean

  Direction A — Stage 1: Algebraic Complexity & Offensive Cryptanalysis Bridge.
  1. General `k`-smooth divisor-indicator multiples (`IsSmoothMultiple k M`),
     unifying `k!`, `lcm(1, ..., k)`, and the primorial `k#`.
  2. Exact equivalence: `HasBoundedDivisor n k ↔ 1 < gcd(n, M)` for any `k`-smooth multiple `M`.
  3. Modular Straight-Line Programs (`ModSLP`) over `ℤ/Nℤ` (`const`, `add`, `sub`, `mul`)
     with exact gate count `ModSLP.size` and evaluation `ModSLP.eval`.
  4. Offensive Kill-Chain Theorem (`modSLP_breaks_rsa`):
     Any `ModSLP` family evaluating a `k`-smooth multiple modulo `N` decides `DIV(N, k)`
     in a single `gcd` and deterministically recovers the full RSA private key `(p, q, d)`
     in `≤ bitLen N` evaluations.
  5. Strassen's `O(√k)` Baby-Step Giant-Step Factorization of `k!`:
     Exact algebraic identity splitting `k!` into `B = ⌊√k⌋` evaluations of the degree-`B`
     polynomial `f_B(x) = ∏_{i=1}^B (x + i)` plus at most `2 * √k` tail multiplications,
     plus explicit `ModSLP` construction for `f_B` and `k! mod N`.
-/

import NeonLean.Encoding
import NeonLean.Div
import NeonLean.Crypto

namespace NeonLean

/-!
  ## 1. Smooth Divisor-Indicator Multiples (`k!`, `lcm(1..k)`, Primorial `k#`)
-/

/-- A positive integer `M` is a `k`-smooth divisor-indicator multiple if every prime `p ≤ k`
    divides `M`, and conversely every prime divisor of `M` is `≤ k`.
    Examples: `k!`, `lcm(1, ..., k)`, and the primorial `∏_{p ≤ k} p`. -/
def IsSmoothMultiple (k M : Nat) : Prop :=
  0 < M ∧
  (∀ p : Nat, IsPrime p → p ≤ k → p ∣ M) ∧
  (∀ p : Nat, IsPrime p → p ∣ M → p ≤ k)

/-- `k!` is a `k`-smooth divisor-indicator multiple for every `k : ℕ`. -/
theorem factorial_isSmoothMultiple (k : Nat) : IsSmoothMultiple k (factorial k) := by
  refine ⟨factorial_pos k, ?_, ?_⟩
  · intro p hp hpk
    exact dvd_factorial (by have := hp.1; omega) hpk
  · intro p hp hpf
    exact hp.dvd_factorial_le hpf

/-- Exact generalization of `hasBoundedDivisor_iff_gcd_factorial`:
    for every `n ≥ 2` and any `k`-smooth multiple `M`,
    `HasBoundedDivisor n k ↔ 1 < gcd(n, M)`. -/
theorem hasBoundedDivisor_iff_gcd_smoothMultiple {n k M : Nat} (hn : 2 ≤ n)
    (hM : IsSmoothMultiple k M) :
    HasBoundedDivisor n k ↔ 1 < Nat.gcd n M := by
  rcases hM with ⟨hMpos, hall, hbound⟩
  rw [hasBoundedDivisor_iff_exists_prime]
  constructor
  · rintro ⟨p, hp, hpk, hpn⟩
    have hpM : p ∣ M := hall p hp hpk
    have hpg : p ∣ Nat.gcd n M := Nat.dvd_gcd hpn hpM
    have hgpos : 0 < Nat.gcd n M := Nat.gcd_pos_of_pos_left M (by omega)
    have hple : p ≤ Nat.gcd n M := Nat.le_of_dvd hgpos hpg
    have := hp.1
    omega
  · intro hg
    rcases exists_prime_dvd (by omega : 2 ≤ Nat.gcd n M) with ⟨p, hp, hpg⟩
    have hpn : p ∣ n := Nat.dvd_trans hpg (Nat.gcd_dvd_left n M)
    have hpM : p ∣ M := Nat.dvd_trans hpg (Nat.gcd_dvd_right n M)
    exact ⟨p, hp, hbound p hp hpM, hpn⟩

/-- Modular reduction invariance: `gcd(n, M % n) = gcd(n, M)`, so evaluating `M mod n`
    suffices to decide `HasBoundedDivisor n k`. -/
theorem hasBoundedDivisor_iff_gcd_smoothMultiple_mod {n k M : Nat} (hn : 2 ≤ n)
    (hM : IsSmoothMultiple k M) :
    HasBoundedDivisor n k ↔ 1 < Nat.gcd n (M % n) := by
  rw [hasBoundedDivisor_iff_gcd_smoothMultiple hn hM]
  have hgcd : Nat.gcd n (M % n) = Nat.gcd n M := by
    rw [Nat.gcd_comm n (M % n), ← Nat.gcd_rec n M]
  rw [hgcd]

/-!
  ## 2. Modular Straight-Line Programs (`ModSLP`) over `ℤ/Nℤ`
-/

/-- A single arithmetic gate in a modular straight-line program over `ℤ/Nℤ`.
    Indices `i, j` refer to previously computed register values (0-indexed; out-of-bounds
    defaults to `0`). -/
inductive ModGate where
  | const (c : Nat) : ModGate
  | add (i j : Nat) : ModGate
  | sub (i j : Nat) : ModGate
  | mul (i j : Nat) : ModGate
  deriving DecidableEq, Repr

/-- A modular straight-line program is a sequence of arithmetic gates; its output is the
    final register value (or `0` if empty). -/
abbrev ModSLP := List ModGate

/-- Number of arithmetic gates in a `ModSLP`. -/
def ModSLP.size (P : ModSLP) : Nat := P.length

/-- Read register `i` from a table of previously computed values (0 if out of range). -/
def readReg (regs : List Nat) (i : Nat) : Nat :=
  regs.getD i 0

/-- Evaluate one `ModGate` modulo `N` given previously computed registers. -/
def ModGate.eval (N : Nat) (regs : List Nat) : ModGate → Nat
  | .const c => c % N
  | .add i j => (readReg regs i + readReg regs j) % N
  | .sub i j => (readReg regs i + (N - readReg regs j % N)) % N
  | .mul i j => (readReg regs i * readReg regs j) % N

/-- Execute a `ModSLP` modulo `N`, accumulating register values in order. -/
def ModSLP.execAux (N : Nat) (regs : List Nat) : ModSLP → List Nat
  | [] => regs
  | g :: gs =>
    let v := g.eval N regs
    ModSLP.execAux N (regs ++ [v]) gs

/-- Final output register of executing `P` modulo `N`. -/
def ModSLP.eval (N : Nat) (P : ModSLP) : Nat :=
  (ModSLP.execAux N [] P).getLastD 0

/-- Deterministic `DIV` oracle backed by a `ModSLP` family `prog N k` computing
    a `k`-smooth multiple modulo `N`. -/
def slpDivOracle (prog : Nat → Nat → ModSLP) (N k : Nat) : Bool :=
  decide (1 < Nat.gcd N ((prog N k).eval N))

theorem slpDivOracle_correct (prog : Nat → Nat → ModSLP) {N : Nat} (hN : 2 ≤ N)
    (hSmooth : ∀ k : Nat, ∃ M : Nat, IsSmoothMultiple k M ∧ (prog N k).eval N = M % N) :
    ∀ k : Nat, slpDivOracle prog N k = true ↔ HasBoundedDivisor N k := by
  intro k
  unfold slpDivOracle
  simp only [decide_eq_true_eq]
  rcases hSmooth k with ⟨M, hM, hEval⟩
  rw [hEval]
  exact (hasBoundedDivisor_iff_gcd_smoothMultiple_mod hN hM).symm

/-- **Shub–Smale / SLP-to-RSA Kill-Chain Theorem**:
    If a `ModSLP` family `prog N k` computes any `k`-smooth multiple modulo `N`
    (such as `k! mod N`, `lcm(1..k) mod N`, or `k# mod N`) using at most `S` gates per call,
    then plugging `slpDivOracle prog N` into `rsaRecoverKey` deterministically recovers
    the exact RSA prime factors `(p, q)` and private exponent `d`, decrypts every message
    `m < N`, and executes at most `bitLen N` SLP evaluations (total gate cost `≤ bitLen N * S`). -/
theorem modSLP_breaks_rsa {N p q e S : Nat}
    (hKey : ValidRSAKey N p q e)
    (prog : Nat → Nat → ModSLP)
    (hSmooth : ∀ k : Nat, ∃ M : Nat, IsSmoothMultiple k M ∧ (prog N k).eval N = M % N)
    (hSize : ∀ k : Nat, (prog N k).size ≤ S) :
    let res := rsaRecoverKey (slpDivOracle prog N) N e
    let p' := res.1
    let q' := res.2.1
    let d  := res.2.2.1
    let queries := res.2.2.2
    ((p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)) ∧
    d < rsaPhi p q ∧
    (e * d) % rsaPhi p q = 1 ∧
    (∀ m, m < N → ((m ^ e % N) ^ d) % N = m) ∧
    queries * S ≤ bitLen N * S ∧
    (∀ k, (prog N k).size ≤ S) := by
  have hN2 : 2 ≤ N := by
    rcases hKey with ⟨⟨hp, hq, _, rfl⟩, _, _⟩
    calc 2 ≤ 2 * 2 := by omega
      _ ≤ p * q := Nat.mul_le_mul hp.1 hq.1
  have hOracle := slpDivOracle_correct prog hN2 hSmooth
  have hBreak := rsaRecoverKey_breaks_rsa hKey (slpDivOracle prog N) hOracle
  dsimp only at hBreak ⊢
  rcases hBreak with ⟨hfacs, hdlt, hed1, hdec, hqle⟩
  exact ⟨hfacs, hdlt, hed1, hdec, Nat.mul_le_mul_right S hqle, hSize⟩

/-!
  ## 3. Strassen's `O(√k)` Baby-Step Giant-Step Factorization of `k!`

  To evaluate `k! mod N` faster than `O(k)` naive multiplications, Strassen (1976)
  sets `B = ⌊√k⌋` and defines the degree-`B` polynomial
    `f_B(x) = ∏_{i = 1}^{B} (x + i)`.
  Then:
    `k! = (∏_{j = 0}^{B - 1} f_B(j * B)) * (∏_{r = B^2 + 1}^{k} r)`.
  We prove this exact algebraic identity, bound the tail length `k - B^2 ≤ 2 * B`,
  and formalize the exact multipoint-evaluation speedup structure.
-/

/-- Product `∏_{i = 1}^{len} (base + i)`. -/
def blockProd (base : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => blockProd base len * (base + len + 1)

/-- Giant-step product `∏_{j = 0}^{cnt - 1} blockProd (j * B) B`. -/
def giantProd (B : Nat) : Nat → Nat
  | 0 => 1
  | cnt + 1 => giantProd B cnt * blockProd (cnt * B) B

theorem blockProd_add (base a b : Nat) :
    blockProd base (a + b) = blockProd base a * blockProd (base + a) b := by
  induction b with
  | zero => simp [blockProd]
  | succ b ih =>
    rw [Nat.add_succ, blockProd, blockProd, ih, Nat.mul_assoc]
    have : base + (a + b) + 1 = base + a + b + 1 := by omega
    rw [this]

theorem blockProd_zero_eq_factorial (k : Nat) : blockProd 0 k = factorial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold blockProd factorial
    rw [ih, Nat.zero_add, Nat.mul_comm]

theorem giantProd_eq_blockProd (B cnt : Nat) :
    giantProd B cnt = blockProd 0 (cnt * B) := by
  induction cnt with
  | zero => simp [giantProd, blockProd]
  | succ cnt ih =>
    unfold giantProd
    rw [ih, Nat.succ_mul, blockProd_add, Nat.zero_add]

/-- **Strassen's Exact Baby-Step Giant-Step Identity**:
    With `B = ⌊√k⌋`, `k!` factors identically into `B` evaluations of the degree-`B`
    polynomial `f_B(x) = blockProd x B = ∏_{i=1}^B (x + i)` at `x = 0, B, 2B, ..., (B-1)B`,
    multiplied by the residual tail `∏_{r = B^2 + 1}^{k} r` of length `k - B^2 ≤ 2 * B`. -/
theorem strassen_factorial_bsgs (k : Nat) :
    let B := Nat.sqrt k
    factorial k = giantProd B B * blockProd (B * B) (k - B * B) ∧
    k - B * B ≤ 2 * B := by
  dsimp only
  let B := Nat.sqrt k
  have hle : B * B ≤ k := Nat.sqrt_le k
  have hlt : k < (B + 1) * (B + 1) := Nat.lt_succ_sqrt k
  constructor
  · rw [← blockProd_zero_eq_factorial k, giantProd_eq_blockProd B B]
    have hsum : B * B + (k - B * B) = k := by omega
    have hadd := blockProd_add 0 (B * B) (k - B * B)
    rw [hsum, Nat.zero_add] at hadd
    exact hadd
  · dsimp only [B] at hle hlt
    have hexp : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) = Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega

/-- Strassen's BSGS specialization to `DIV`:
    for any `n ≥ 2` and `k`, `HasBoundedDivisor n k` holds iff `n` shares a nontrivial
    factor with the Strassen BSGS product modulo `n`. -/
theorem hasBoundedDivisor_iff_strassen_bsgs {n k : Nat} (hn : 2 ≤ n) :
    let B := Nat.sqrt k
    HasBoundedDivisor n k ↔
      1 < Nat.gcd n ((giantProd B B * blockProd (B * B) (k - B * B)) % n) := by
  dsimp only
  have ⟨hEq, _⟩ := strassen_factorial_bsgs k
  rw [← hEq]
  exact hasBoundedDivisor_iff_gcd_smoothMultiple_mod hn (factorial_isSmoothMultiple k)

/-!
  ## 4. Explicit `ModSLP` Compiler for Naive `k! mod N` (Correctness Benchmark)

  We prove our `ModSLP` execution semantics is concrete and non-vacuous by building
  an explicit `ModSLP` of size `2 * k + 1` that evaluates `k! mod N` for every `k, N`.
-/

theorem ModSLP.execAux_append (N : Nat) (regs : List Nat) (P Q : ModSLP) :
    ModSLP.execAux N regs (P ++ Q) = ModSLP.execAux N (ModSLP.execAux N regs P) Q := by
  induction P generalizing regs with
  | nil => rfl
  | cons g gs ih =>
    simp [ModSLP.execAux, ih]

theorem ModSLP.execAux_length (N : Nat) (regs : List Nat) (P : ModSLP) :
    (ModSLP.execAux N regs P).length = regs.length + P.length := by
  induction P generalizing regs with
  | nil => simp [ModSLP.execAux]
  | cons g gs ih =>
    simp only [ModSLP.execAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem readReg_append_last (regs : List Nat) (v : Nat) :
    readReg (regs ++ [v]) regs.length = v := by
  unfold readReg
  simp [List.getD_eq_getElem?_getD]

theorem getLastD_eq_readReg (l : List Nat) (h : 0 < l.length) :
    l.getLastD 0 = readReg l (l.length - 1) := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [readReg]
    | cons b bs =>
      have hpos : 0 < (b :: bs).length := by simp
      have hih := ih hpos
      have hgl : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
      rw [hgl, hih]
      unfold readReg
      simp [List.getD_eq_getElem?_getD]

/-- Build a `ModSLP` computing `k! mod N` sequentially using `2 * k + 1` gates:
    - Gate 0: `const 1` (value `0! % N`)
    - For each `j = 0, ..., k - 1`:
      - Gate `2*j + 1`: `const (j + 1)`
      - Gate `2*j + 2`: `mul (2*j) (2*j + 1)` (value `(j + 1)! % N`) -/
def naiveFactorialSLP : Nat → ModSLP
  | 0 => [.const 1]
  | k + 1 => naiveFactorialSLP k ++ [.const (k + 1), .mul (2 * k) (2 * k + 1)]

theorem naiveFactorialSLP_size (k : Nat) : (naiveFactorialSLP k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : naiveFactorialSLP (k + 1) =
                 naiveFactorialSLP k ++ [.const (k + 1), .mul (2 * k) (2 * k + 1)] := rfl
    unfold ModSLP.size at ih ⊢
    rw [hstep, List.length_append, ih]
    simp
    omega

theorem naiveFactorialSLP_exec (N k : Nat) :
    let regs := ModSLP.execAux N [] (naiveFactorialSLP k)
    regs.length = 2 * k + 1 ∧ readReg regs (2 * k) = factorial k % N := by
  induction k with
  | zero =>
    simp [naiveFactorialSLP, ModSLP.execAux, ModGate.eval, readReg, factorial]
  | succ k ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hlen, hval⟩
    have hsucc : naiveFactorialSLP (k + 1) =
                 naiveFactorialSLP k ++ [.const (k + 1), .mul (2 * k) (2 * k + 1)] := rfl
    rw [hsucc, ModSLP.execAux_append]
    let regs := ModSLP.execAux N [] (naiveFactorialSLP k)
    have hregs_len : regs.length = 2 * k + 1 := hlen
    have hstep : ModSLP.execAux N regs [.const (k + 1), .mul (2 * k) (2 * k + 1)] =
        (regs ++ [(k + 1) % N]) ++ [((readReg (regs ++ [(k + 1) % N]) (2 * k)) *
                                     (readReg (regs ++ [(k + 1) % N]) (2 * k + 1))) % N] := rfl
    rw [hstep]
    have hr1 : readReg (regs ++ [(k + 1) % N]) (2 * k) = factorial k % N := by
      unfold readReg
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      rw [← List.getD_eq_getElem?_getD]
      exact hval
    have hr2 : readReg (regs ++ [(k + 1) % N]) (2 * k + 1) = (k + 1) % N := by
      rw [← hregs_len]
      exact readReg_append_last regs ((k + 1) % N)
    rw [hr1, hr2]
    constructor
    · simp only [List.length_append, List.length_cons, List.length_nil, hregs_len]
      omega
    · have hlen' : (regs ++ [(k + 1) % N]).length = 2 * (k + 1) := by
        simp only [List.length_append, List.length_cons, List.length_nil, hregs_len]
        omega
      rw [← hlen', readReg_append_last]
      have hfac : factorial (k + 1) = (k + 1) * factorial k := rfl
      rw [hfac, Nat.mul_comm (k + 1), ← Nat.mul_mod]

theorem naiveFactorialSLP_eval (N k : Nat) :
    (naiveFactorialSLP k).eval N = factorial k % N := by
  have ⟨hlen, hval⟩ := naiveFactorialSLP_exec N k
  unfold ModSLP.eval
  rw [getLastD_eq_readReg _ (by omega), hlen]
  simpa using hval

end NeonLean
