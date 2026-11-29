/-
  NeonLean/Div.lean

  Formalization of the bounded divisor decision language
    DIV = { (n, k) ∈ ℕ × ℕ | ∃ d, 1 < d ≤ k ∧ d ∣ n }
  and foundational computational number theory / structural complexity theorems:
  1. Prime-factor characterization of `HasBoundedDivisor`.
  2. Compositeness characterization at `k = n - 1` and `k = √n`.
  3. Exact factorial-GCD equivalence (`HasBoundedDivisor n k ↔ 1 < gcd(n, k!)` for `n ≥ 2`),
     bridging `DIV` to straight-line program complexity of factorials (Shub–Smale / Strassen).
  4. Verified logarithmic-query binary search reduction from least prime factor
     (and hence integer factoring) to `DIV`.
  5. Explicit linear-time DTM deciding the `k = 2` slice `DIV_k2 ∈ P`.
-/

import NeonLean.Encoding
import NeonLean.Complexity

namespace NeonLean

/-- Arithmetic bounded-divisor predicate:
    there exists a divisor `d` of `n` with `1 < d ≤ k`. -/
def HasBoundedDivisor (n k : Nat) : Prop :=
  ∃ d : Nat, 1 < d ∧ d ≤ k ∧ d ∣ n

/-- The formal bounded-divisor decision language `DIV ⊆ {0, 1}*`. -/
def DIV : Lang :=
  fun w => ∃ n k : Nat, w = encodePair n k ∧ HasBoundedDivisor n k

theorem DIV_encodePair_iff (n k : Nat) :
    DIV (encodePair n k) ↔ HasBoundedDivisor n k := by
  constructor
  · rintro ⟨n', k', hEq, hDiv⟩
    have ⟨hn, hk⟩ := encodePair_injective hEq
    subst hn; subst hk
    exact hDiv
  · intro hDiv
    exact ⟨n, k, rfl, hDiv⟩

/-- Elementary primality predicate on `ℕ`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

/-- Every integer `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hPrime : IsPrime n
    · exact ⟨n, hPrime, Nat.dvd_refl n⟩
    · unfold IsPrime at hPrime
      have hnot : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun h => hPrime ⟨hn, h⟩
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd
        apply Classical.byContradiction
        intro hne
        apply hno
        exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩
      rcases hex with ⟨d, hdvd, hne1, hnen⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < n := by omega
      rcases ih d hdlt hd2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩

/-- Fundamental reduction: `HasBoundedDivisor n k` holds iff `n` has a prime divisor `p ≤ k`
    (valid unconditionally for all `n, k : ℕ`, including `n = 0` and `n = 1`). -/
theorem hasBoundedDivisor_iff_exists_prime (n k : Nat) :
    HasBoundedDivisor n k ↔ ∃ p : Nat, IsPrime p ∧ p ≤ k ∧ p ∣ n := by
  constructor
  · rintro ⟨d, hd1, hdk, hdn⟩
    rcases exists_prime_dvd (by omega : 2 ≤ d) with ⟨p, hp, hpd⟩
    have hpd_le : p ≤ d := Nat.le_of_dvd (by omega) hpd
    exact ⟨p, hp, Nat.le_trans hpd_le hdk, Nat.dvd_trans hpd hdn⟩
  · rintro ⟨p, hp, hpk, hpn⟩
    exact ⟨p, by have := hp.1; omega, hpk, hpn⟩

/-- Monotonicity of `HasBoundedDivisor` in the bound `k`. -/
theorem hasBoundedDivisor_mono {n k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    (h : HasBoundedDivisor n k₁) : HasBoundedDivisor n k₂ := by
  rcases h with ⟨d, hd1, hdk, hdn⟩
  exact ⟨d, hd1, Nat.le_trans hdk hk, hdn⟩

theorem not_hasBoundedDivisor_le_one (n : Nat) {k : Nat} (hk : k ≤ 1) :
    ¬ HasBoundedDivisor n k := by
  rintro ⟨d, hd1, hdk, _⟩
  omega

theorem hasBoundedDivisor_self {n : Nat} (hn : 2 ≤ n) :
    HasBoundedDivisor n n :=
  ⟨n, by omega, Nat.le_refl n, Nat.dvd_refl n⟩

/-- Compositeness characterization at `k = n - 1`. -/
theorem hasBoundedDivisor_pred_iff_not_prime {n : Nat} (hn : 2 ≤ n) :
    HasBoundedDivisor n (n - 1) ↔ ¬ IsPrime n := by
  constructor
  · rintro ⟨d, hd1, hdn1, hdvd⟩ hp
    rcases hp.2 d hdvd with rfl | rfl <;> omega
  · intro hnot
    have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      refine ⟨hn, fun d hd => ?_⟩
      apply Classical.byContradiction
      intro hne
      apply hno
      exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩
    rcases hex with ⟨d, hdvd, hne1, hnen⟩
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact ⟨d, by omega, by omega, hdvd⟩

theorem le_sqrt_of_mul_le {a n : Nat} (h : a * a ≤ n) : a ≤ Nat.sqrt n := by
  apply Classical.byContradiction
  intro hlt
  have hge : Nat.sqrt n + 1 ≤ a := by omega
  have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul hge hge
  have hsucc : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  omega

/-- Sharp compositeness characterization at `k = ⌊√n⌋`. -/
theorem hasBoundedDivisor_sqrt_iff_not_prime {n : Nat} (hn : 2 ≤ n) :
    HasBoundedDivisor n (Nat.sqrt n) ↔ ¬ IsPrime n := by
  constructor
  · intro h
    have hsq_lt : Nat.sqrt n < n := by
      have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      apply Classical.byContradiction
      intro hge
      have hge' : n ≤ Nat.sqrt n := by omega
      have hmul : n * n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hge' hge'
      have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
      omega
    exact (hasBoundedDivisor_pred_iff_not_prime hn).mp
      (hasBoundedDivisor_mono (by omega) h)
  · intro hnot
    rcases (hasBoundedDivisor_pred_iff_not_prime hn).mpr hnot with ⟨d, hd1, hdn1, ⟨q, hq⟩⟩
    have hq_pos : 0 < q := by
      apply Classical.byContradiction
      intro h0
      have hq0 : q = 0 := by omega
      subst hq0
      simp at hq
      omega
    have hq_gt1 : 1 < q := by
      apply Classical.byContradiction
      intro hle1
      have hq1 : q = 1 := by omega
      subst hq1
      simp at hq
      omega
    by_cases hdq : d ≤ q
    · have hdd : d * d ≤ n := by
        calc d * d ≤ d * q := Nat.mul_le_mul_left d hdq
          _ = n := hq.symm
      exact ⟨d, hd1, le_sqrt_of_mul_le hdd, ⟨q, hq⟩⟩
    · have hqq : q * q ≤ n := by
        calc q * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
          _ = n := hq.symm
      exact ⟨q, hq_gt1, le_sqrt_of_mul_le hqq, ⟨d, by rw [Nat.mul_comm]; exact hq⟩⟩

/-!
  ## Factorial–GCD Equivalence (Bridge to Algebraic Complexity / Shub–Smale)
-/

/-- Standard factorial function `k!`. -/
def factorial : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factorial k

theorem factorial_pos (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => simp [factorial]
  | succ k ih =>
    unfold factorial
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem dvd_factorial {d k : Nat} (hd1 : 1 ≤ d) (hdk : d ≤ k) : d ∣ factorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold factorial
    by_cases hEq : d = k + 1
    · subst hEq
      exact Nat.dvd_mul_right (k + 1) (factorial k)
    · have hle : d ≤ k := by omega
      exact Nat.dvd_trans (ih hle) (Nat.dvd_mul_left (factorial k) (k + 1))

/-- Euclid's lemma proved directly via `Nat.gcd`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hg_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hg1 : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) hg_dvd with h1 | hp_eq
      · exact h1
      · exfalso
        have := Nat.gcd_dvd_right p a
        rw [hp_eq] at this
        exact hpa this
    have h1 : p ∣ p * b := Nat.dvd_mul_right p b
    have hgcd : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd h1 hdvd
    rw [Nat.gcd_mul_right, hg1, Nat.one_mul] at hgcd
    exact hgcd

theorem IsPrime.dvd_factorial_le {p k : Nat} (hp : IsPrime p) (hdvd : p ∣ factorial k) :
    p ≤ k := by
  induction k with
  | zero =>
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    have := hp.1
    omega
  | succ k ih =>
    unfold factorial at hdvd
    rcases hp.dvd_mul hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact Nat.le_trans (ih h2) (Nat.le_succ k)

/-- Exact algebraic equivalence: for all `n ≥ 2` and `k : ℕ`,
    `HasBoundedDivisor n k ↔ 1 < gcd(n, k!)`. -/
theorem hasBoundedDivisor_iff_gcd_factorial {n k : Nat} (hn : 2 ≤ n) :
    HasBoundedDivisor n k ↔ 1 < Nat.gcd n (factorial k) := by
  constructor
  · rintro ⟨d, hd1, hdk, hdn⟩
    have hdf : d ∣ factorial k := dvd_factorial (by omega) hdk
    have hdg : d ∣ Nat.gcd n (factorial k) := Nat.dvd_gcd hdn hdf
    have hgpos : 0 < Nat.gcd n (factorial k) :=
      Nat.gcd_pos_of_pos_left (factorial k) (by omega)
    have hdle : d ≤ Nat.gcd n (factorial k) := Nat.le_of_dvd hgpos hdg
    omega
  · intro hg
    rcases exists_prime_dvd (by omega : 2 ≤ Nat.gcd n (factorial k)) with ⟨p, hp, hpg⟩
    have hpn : p ∣ n := Nat.dvd_trans hpg (Nat.gcd_dvd_left n (factorial k))
    have hpf : p ∣ factorial k := Nat.dvd_trans hpg (Nat.gcd_dvd_right n (factorial k))
    have hpk : p ≤ k := hp.dvd_factorial_le hpf
    exact (hasBoundedDivisor_iff_exists_prime n k).mpr ⟨p, hp, hpk, hpn⟩

/-!
  ## Binary-Search Self-Reducibility (`LPF ≤_T^P DIV`)

  Given an oracle for `k ↦ HasBoundedDivisor n k`, binary search locates the
  least prime factor of `n` using at most `bitLen (hi - lo)` adaptive queries.
-/

/-- Binary search for the smallest `p ∈ (lo, hi]` with `oracle p = true`,
    returning both the found threshold and the exact number of oracle queries made. -/
def binarySearchFirst (oracle : Nat → Bool) (lo hi : Nat) : Nat × Nat :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if oracle mid then
      let res := binarySearchFirst oracle lo mid
      (res.1, res.2 + 1)
    else
      let res := binarySearchFirst oracle mid hi
      (res.1, res.2 + 1)
  else
    (hi, 0)
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Correctness of `binarySearchFirst` for any monotone Boolean predicate. -/
theorem binarySearchFirst_spec (oracle : Nat → Bool)
    (hMono : ∀ a b, a ≤ b → oracle a = true → oracle b = true)
    (lo hi : Nat) (hlt : lo < hi)
    (hLo : oracle lo = false) (hHi : oracle hi = true) :
    let p := (binarySearchFirst oracle lo hi).1
    lo < p ∧ p ≤ hi ∧ oracle p = true ∧ (∀ x, x < p → oracle x = false) := by
  induction hdiff : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind d ih =>
    unfold binarySearchFirst
    split
    · rename_i hstep
      have hmid_gt : lo < (lo + hi) / 2 := by omega
      have hmid_lt : (lo + hi) / 2 < hi := by omega
      cases hmid : oracle ((lo + hi) / 2) with
      | true =>
        simp only [hmid, ↓reduceIte]
        have hsub : (lo + hi) / 2 - lo < d := by omega
        have hres := ih ((lo + hi) / 2 - lo) hsub lo ((lo + hi) / 2) hmid_gt hLo hmid rfl
        refine ⟨hres.1, Nat.le_trans hres.2.1 (Nat.le_of_lt hmid_lt), hres.2.2.1, hres.2.2.2⟩
      | false =>
        simp only [hmid, Bool.false_eq_true, ↓reduceIte]
        have hsub : hi - (lo + hi) / 2 < d := by omega
        have hres := ih (hi - (lo + hi) / 2) hsub ((lo + hi) / 2) hi hmid_lt hmid hHi rfl
        refine ⟨Nat.lt_trans hmid_gt hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩
    · rename_i hnotstep
      refine ⟨by omega, Nat.le_refl hi, hHi, ?_⟩
      intro x hx
      cases hx_val : oracle x with
      | false => rfl
      | true =>
        have hle : x ≤ lo := by omega
        have htrue := hMono x lo hle hx_val
        rw [hLo] at htrue
        cases htrue

/-- Tight query-complexity bound: `binarySearchFirst` makes at most `bitLen (hi - lo - 1)` queries. -/
theorem binarySearchFirst_queries_le_bitLen_pred (oracle : Nat → Bool) (lo hi : Nat) :
    (binarySearchFirst oracle lo hi).2 ≤ bitLen (hi - lo - 1) := by
  induction hdiff : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind d ih =>
    unfold binarySearchFirst
    split
    · rename_i hst
      have hd1_pos : 0 < d - 1 := by omega
      have hbl : bitLen (d - 1) = bitLen ((d - 1) / 2) + 1 := by
        unfold bitLen
        rw [toBits_pos hd1_pos, List.length_cons]
      rw [hbl]
      cases hmid : oracle ((lo + hi) / 2) with
      | true =>
        simp only [hmid, ↓reduceIte]
        have hsub_lt : (lo + hi) / 2 - lo < d := by omega
        have hsub_le : (lo + hi) / 2 - lo - 1 ≤ (d - 1) / 2 := by omega
        have hrec := ih ((lo + hi) / 2 - lo) hsub_lt lo ((lo + hi) / 2) rfl
        have hmon := bitLen_mono hsub_le
        omega
      | false =>
        simp only [hmid, Bool.false_eq_true, ↓reduceIte]
        have hsub_lt : hi - (lo + hi) / 2 < d := by omega
        have hsub_le : hi - (lo + hi) / 2 - 1 ≤ (d - 1) / 2 := by omega
        have hrec := ih (hi - (lo + hi) / 2) hsub_lt ((lo + hi) / 2) hi rfl
        have hmon := bitLen_mono hsub_le
        omega
    · simp

/-- Logarithmic query-complexity bound: `binarySearchFirst` makes at most
    `bitLen (hi - lo)` oracle queries. -/
theorem binarySearchFirst_queries_le_bitLen (oracle : Nat → Bool) (lo hi : Nat) :
    (binarySearchFirst oracle lo hi).2 ≤ bitLen (hi - lo) :=
  Nat.le_trans
    (binarySearchFirst_queries_le_bitLen_pred oracle lo hi)
    (bitLen_mono (by omega))

/-- Exact specialization: given any oracle deciding `HasBoundedDivisor n`,
    `binarySearchFirst` recovers the **least prime factor** of `n` using at most
    `bitLen n` adaptive queries. -/
theorem div_oracle_finds_least_prime_factor {n : Nat} (hn : 2 ≤ n)
    (oracle : Nat → Bool)
    (hOracle : ∀ k, oracle k = true ↔ HasBoundedDivisor n k) :
    let res := binarySearchFirst oracle 1 n
    IsPrime res.1 ∧ res.1 ∣ n ∧ (∀ d, 1 < d → d ∣ n → res.1 ≤ d) ∧ res.2 ≤ bitLen n := by
  have hMono : ∀ a b, a ≤ b → oracle a = true → oracle b = true := by
    intro a b hab ha
    exact (hOracle b).mpr (hasBoundedDivisor_mono hab ((hOracle a).mp ha))
  have hLo : oracle 1 = false := by
    cases h1 : oracle 1 with
    | false => rfl
    | true =>
      exact absurd ((hOracle 1).mp h1) (not_hasBoundedDivisor_le_one n (Nat.le_refl 1))
  have hHi : oracle n = true := (hOracle n).mpr (hasBoundedDivisor_self hn)
  have hspec := binarySearchFirst_spec oracle hMono 1 n (by omega) hLo hHi
  have hq : (binarySearchFirst oracle 1 n).2 ≤ bitLen n :=
    Nat.le_trans (binarySearchFirst_queries_le_bitLen oracle 1 n) (bitLen_mono (by omega))
  dsimp only
  generalize hres_eq : binarySearchFirst oracle 1 n = res at hspec hq ⊢
  rcases hspec with ⟨hp_gt1, hp_len, hp_true, hp_min⟩
  have hp_div : HasBoundedDivisor n res.1 := (hOracle res.1).mp hp_true
  rcases hp_div with ⟨d₀, hd₀1, hd₀p, hd₀n⟩
  have hd₀_eq : d₀ = res.1 := by
    apply Classical.byContradiction
    intro hne
    have hlt : d₀ < res.1 := by omega
    have hfalse := hp_min d₀ hlt
    have htrue : oracle d₀ = true :=
      (hOracle d₀).mpr ⟨d₀, hd₀1, Nat.le_refl d₀, hd₀n⟩
    rw [hfalse] at htrue
    cases htrue
  have hres_dvd : res.1 ∣ n := hd₀_eq ▸ hd₀n
  have hleast : ∀ d, 1 < d → d ∣ n → res.1 ≤ d := by
    intro d hd1 hdn
    apply Classical.byContradiction
    intro hlt
    have hd_lt_p : d < res.1 := by omega
    have hfalse := hp_min d hd_lt_p
    have htrue : oracle d = true :=
      (hOracle d).mpr ⟨d, hd1, Nat.le_refl d, hdn⟩
    rw [hfalse] at htrue
    cases htrue
  have hprime : IsPrime res.1 := by
    refine ⟨by omega, fun d hdp => ?_⟩
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdp (by omega)
    have hle : d ≤ res.1 := Nat.le_of_dvd (by omega) hdp
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right
      have hdn : d ∣ n := Nat.dvd_trans hdp hres_dvd
      have hge := hleast d (by omega) hdn
      omega
  exact ⟨hprime, hres_dvd, hleast, hq⟩

/-!
  ## Concrete DTM Witness on a Non-Trivial Slice of `DIV`

  To demonstrate that our `DTM` + `encodePair` + `InP` formalization is directly
  usable, we prove that the `k = 2` slice
    `DIV_k2 = { encodePair n 2 | HasBoundedDivisor n 2 }`
  belongs to `InP` via an explicit 1-tape linear-time DTM.
-/

def DIV_k2 : Lang :=
  fun w => ∃ n : Nat, w = encodePair n 2 ∧ HasBoundedDivisor n 2

theorem hasBoundedDivisor_two_iff (n : Nat) :
    HasBoundedDivisor n 2 ↔ 2 ∣ n := by
  constructor
  · rintro ⟨d, hd1, hd2, hdn⟩
    have : d = 2 := by omega
    subst this
    exact hdn
  · intro h2n
    exact ⟨2, by omega, by omega, h2n⟩

theorem toBits_one : toBits 1 = [true] := by
  rw [toBits_pos (by omega)]
  simp [toBits_zero]

theorem toBits_two : toBits 2 = [false, true] := by
  rw [toBits_pos (by omega)]
  simp [toBits_one]

/-- Exact bit-pattern characterization of positive canonical `toBits` outputs. -/
def isCanonicalPosBits (bs : List Bool) : Prop :=
  bs ≠ [] ∧ bs.getLast? = some true

theorem toBits_canonical_pos {n : Nat} (hn : 0 < n) :
    isCanonicalPosBits (toBits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [toBits_pos hn]
    by_cases h1 : n = 1
    · subst h1
      simp [isCanonicalPosBits, toBits_zero]
    · have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have ⟨hne, hlast⟩ := ih (n / 2) hdiv_lt hdiv_pos
      refine ⟨by simp, ?_⟩
      cases h : toBits (n / 2) with
      | nil => exact absurd h hne
      | cons b bs =>
        rw [h] at hlast
        simpa [List.getLast?_cons_cons] using hlast

theorem canonical_pos_exists_toBits (bs : List Bool) (h : isCanonicalPosBits bs) :
    ∃ n : Nat, 0 < n ∧ toBits n = bs := by
  induction bs with
  | nil => exact absurd rfl h.1
  | cons b rest ih =>
    cases rest with
    | nil =>
      have hb : b = true := by
        have := h.2
        simp at this
        exact this
      subst hb
      exact ⟨1, by omega, toBits_one⟩
    | cons b' rest' =>
      have hrest : isCanonicalPosBits (b' :: rest') := by
        refine ⟨by simp, ?_⟩
        have := h.2
        simpa [List.getLast?_cons_cons] using this
      rcases ih hrest with ⟨m, hmpos, hm⟩
      let n := 2 * m + (if b then 1 else 0)
      refine ⟨n, by omega, ?_⟩
      rw [toBits_pos (by omega : 0 < n)]
      have hmod : (n % 2 == 1) = b := by
        cases b <;> simp [n] <;> omega
      have hdiv : n / 2 = m := by
        cases b <;> simp [n] <;> omega
      rw [hmod, hdiv, hm]

/-- Concrete 12-state 1-tape DTM deciding `DIV_k2` in `|w| + 1` steps. -/
def divK2DTM : DTM where
  numWorkTapes := 0
  numStates := 11
  numExtraSyms := 0
  start := ⟨0, by omega⟩
  status := fun q =>
    if q.val = 10 then .accept
    else if q.val = 11 then .reject
    else .running
  stepFn := fun q s =>
    let sym := s ⟨0, by omega⟩
    let nextQ : Fin 12 :=
      match q.val with
      | 0 =>
        if sym = Sym.bit0 then ⟨1, by omega⟩ else ⟨11, by omega⟩
      | 1 =>
        if sym = Sym.bit1 then ⟨6, by omega⟩
        else if sym = Sym.bit0 then ⟨2, by omega⟩
        else ⟨11, by omega⟩
      | 2 =>
        if sym = Sym.bit0 then ⟨4, by omega⟩
        else if sym = Sym.bit1 then ⟨5, by omega⟩
        else ⟨11, by omega⟩
      | 3 =>
        if sym = Sym.bit0 then ⟨9, by omega⟩
        else if sym = Sym.bit1 then ⟨5, by omega⟩
        else ⟨11, by omega⟩
      | 4 =>
        if sym = Sym.bit0 then ⟨2, by omega⟩ else ⟨11, by omega⟩
      | 5 =>
        if sym = Sym.bit1 then ⟨3, by omega⟩ else ⟨11, by omega⟩
      | 6 =>
        if sym = Sym.bit0 then ⟨7, by omega⟩ else ⟨11, by omega⟩
      | 7 =>
        if sym = Sym.bit1 then ⟨8, by omega⟩ else ⟨11, by omega⟩
      | 8 =>
        if sym = Sym.blank then ⟨10, by omega⟩ else ⟨11, by omega⟩
      | 9 =>
        if sym = Sym.bit0 then ⟨2, by omega⟩
        else if sym = Sym.bit1 then ⟨6, by omega⟩
        else ⟨11, by omega⟩
      | _ => ⟨11, by omega⟩
    (nextQ, fun _ => (sym, .right))

/-- Pure DFA transition function mirrored by `divK2DTM`. -/
def divK2Delta (q : Nat) (b : Bool) : Nat :=
  match q, b with
  | 0, false => 1
  | 1, true  => 6
  | 1, false => 2
  | 2, false => 4
  | 2, true  => 5
  | 3, false => 9
  | 3, true  => 5
  | 4, false => 2
  | 5, true  => 3
  | 6, false => 7
  | 7, true  => 8
  | 9, false => 2
  | 9, true  => 6
  | _, _     => 11

def divK2Eval : Nat → List Bool → Nat
  | q, [] => q
  | q, b :: bs => divK2Eval (divK2Delta q b) bs

theorem divK2Eval_reject (bs : List Bool) : divK2Eval 11 bs = 11 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simpa [divK2Eval, divK2Delta] using ih

theorem divK2Eval_append (q : Nat) (xs ys : List Bool) :
    divK2Eval q (xs ++ ys) = divK2Eval (divK2Eval q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih (divK2Delta q b)

theorem getLast?_cons_ne_none {α : Type} (x : α) (xs : List α) :
    (x :: xs).getLast? ≠ none := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [List.getLast?_cons_cons]
    exact ih y

theorem divK2Eval_doubleBits_2 (bs : List Bool) :
    divK2Eval 2 (doubleBits bs) =
      match bs.getLast? with
      | none => 2
      | some false => 2
      | some true => 3 := by
  have hgen : ∀ (q : Nat) (hq : q = 2 ∨ q = 3),
      divK2Eval q (doubleBits bs) =
        match bs.getLast? with
        | none => q
        | some false => 2
        | some true => 3 := by
    induction bs with
    | nil =>
      intro q _
      rfl
    | cons b rest ih =>
      intro q hq
      have hstep : divK2Eval q (b :: b :: doubleBits rest) =
                   divK2Eval (if b then 3 else 2) (doubleBits rest) := by
        rcases hq with rfl | rfl <;> cases b <;> rfl
      rw [doubleBits, hstep]
      have hih := ih (if b then 3 else 2) (by cases b <;> simp)
      rw [hih]
      cases rest with
      | nil => cases b <;> rfl
      | cons b' rest' =>
        rw [List.getLast?_cons_cons]
        cases hlast : (b' :: rest').getLast? with
        | none => exact absurd hlast (getLast?_cons_ne_none b' rest')
        | some v => cases v <;> rfl
  exact hgen 2 (Or.inl rfl)

theorem divK2Eval_eq_8_iff (w : List Bool) :
    divK2Eval 0 w = 8 ↔ DIV_k2 w := by
  constructor
  · intro h8
    have h6 : ∀ ys : List Bool, divK2Eval 6 ys = 8 → ys = [false, true] := by
      intro ys h
      cases ys with
      | nil => simp [divK2Eval] at h
      | cons b1 r1 =>
        cases b1
        · cases r1 with
          | nil => simp [divK2Eval, divK2Delta] at h
          | cons b2 r2 =>
            cases b2
            · simp [divK2Eval, divK2Delta, divK2Eval_reject] at h
            · cases r2 with
              | nil => rfl
              | cons b3 r3 =>
                cases b3 <;> simp [divK2Eval, divK2Delta, divK2Eval_reject] at h
        · simp [divK2Eval, divK2Delta, divK2Eval_reject] at h
    have hsuffix : ∀ (len : Nat) (xs : List Bool) (q : Nat),
        xs.length = len → (q = 2 ∨ q = 3) → divK2Eval q xs = 8 →
        ∃ rest : List Bool,
          xs = doubleBits rest ++ [false, true, false, true] ∧
          ((rest = [] ∧ q = 3) ∨ isCanonicalPosBits rest) := by
      intro len
      induction len using Nat.strongRecOn with
      | ind len ih =>
        intro xs q hlen hq hrun
        cases xs with
        | nil =>
          rcases hq with rfl | rfl <;> simp [divK2Eval] at hrun
        | cons b1 r1 =>
          cases r1 with
          | nil =>
            rcases hq with rfl | rfl <;> cases b1 <;> simp [divK2Eval, divK2Delta] at hrun
          | cons b2 r2 =>
            rcases hq with rfl | rfl
            · cases b1 <;> cases b2
              · simp [divK2Eval, divK2Delta] at hrun
                have hlt : r2.length < len := by subst hlen; simp; omega
                rcases ih r2.length hlt r2 2 rfl (Or.inl rfl) hrun with ⟨rest, hEq, hcond⟩
                refine ⟨false :: rest, ?_, Or.inr ?_⟩
                · simpa [doubleBits] using hEq
                · rcases hcond with ⟨_, hcontra⟩ | hcanon
                  · omega
                  · refine ⟨by simp, ?_⟩
                    cases hrest : rest with
                    | nil => exact absurd hrest hcanon.1
                    | cons x xs' =>
                      rw [hrest] at hcanon
                      simpa [List.getLast?_cons_cons] using hcanon.2
              · simp [divK2Eval, divK2Delta, divK2Eval_reject] at hrun
              · simp [divK2Eval, divK2Delta, divK2Eval_reject] at hrun
              · simp [divK2Eval, divK2Delta] at hrun
                have hlt : r2.length < len := by subst hlen; simp; omega
                rcases ih r2.length hlt r2 3 rfl (Or.inr rfl) hrun with ⟨rest, hEq, hcond⟩
                refine ⟨true :: rest, ?_, Or.inr ?_⟩
                · simpa [doubleBits] using hEq
                · rcases hcond with ⟨rfl, _⟩ | hcanon
                  · simp [isCanonicalPosBits]
                  · refine ⟨by simp, ?_⟩
                    cases hrest : rest with
                    | nil => exact absurd hrest hcanon.1
                    | cons x xs' =>
                      rw [hrest] at hcanon
                      simpa [List.getLast?_cons_cons] using hcanon.2
            · cases b1 <;> cases b2
              · simp [divK2Eval, divK2Delta] at hrun
                have hlt : r2.length < len := by subst hlen; simp; omega
                rcases ih r2.length hlt r2 2 rfl (Or.inl rfl) hrun with ⟨rest, hEq, hcond⟩
                refine ⟨false :: rest, ?_, Or.inr ?_⟩
                · simpa [doubleBits] using hEq
                · rcases hcond with ⟨_, hcontra⟩ | hcanon
                  · omega
                  · refine ⟨by simp, ?_⟩
                    cases hrest : rest with
                    | nil => exact absurd hrest hcanon.1
                    | cons x xs' =>
                      rw [hrest] at hcanon
                      simpa [List.getLast?_cons_cons] using hcanon.2
              · simp [divK2Eval, divK2Delta] at hrun
                have hr2 := h6 r2 hrun
                subst hr2
                exact ⟨[], rfl, Or.inl ⟨rfl, rfl⟩⟩
              · simp [divK2Eval, divK2Delta, divK2Eval_reject] at hrun
              · simp [divK2Eval, divK2Delta] at hrun
                have hlt : r2.length < len := by subst hlen; simp; omega
                rcases ih r2.length hlt r2 3 rfl (Or.inr rfl) hrun with ⟨rest, hEq, hcond⟩
                refine ⟨true :: rest, ?_, Or.inr ?_⟩
                · simpa [doubleBits] using hEq
                · rcases hcond with ⟨rfl, _⟩ | hcanon
                  · simp [isCanonicalPosBits]
                  · refine ⟨by simp, ?_⟩
                    cases hrest : rest with
                    | nil => exact absurd hrest hcanon.1
                    | cons x xs' =>
                      rw [hrest] at hcanon
                      simpa [List.getLast?_cons_cons] using hcanon.2
    cases w with
    | nil => simp [divK2Eval] at h8
    | cons b1 r1 =>
      cases b1
      · cases r1 with
        | nil => simp [divK2Eval, divK2Delta] at h8
        | cons b2 r2 =>
          cases b2
          · simp [divK2Eval, divK2Delta] at h8
            rcases hsuffix r2.length r2 2 rfl (Or.inl rfl) h8 with ⟨rest, hr2, hcond⟩
            have hcanon : isCanonicalPosBits rest := by
              rcases hcond with ⟨_, hcontra⟩ | hcanon
              · omega
              · exact hcanon
            rcases canonical_pos_exists_toBits rest hcanon with ⟨m, hmpos, hm⟩
            refine ⟨2 * m, ?_, (hasBoundedDivisor_two_iff (2 * m)).mpr ⟨m, rfl⟩⟩
            have htb : toBits (2 * m) = false :: rest := by
              rw [toBits_pos (by omega : 0 < 2 * m)]
              have hmod : (2 * m) % 2 = 0 := by omega
              have hdiv : (2 * m) / 2 = m := by omega
              simp [hmod, hdiv, hm]
            rw [encodePair, htb, toBits_two, doubleBits, hr2]
            simp [List.append_assoc]
          · simp [divK2Eval, divK2Delta] at h8
            have hr2 := h6 r2 h8
            subst hr2
            refine ⟨0, ?_, (hasBoundedDivisor_two_iff 0).mpr ⟨0, rfl⟩⟩
            simp [encodePair, toBits_zero, toBits_two, doubleBits]
      · simp [divK2Eval, divK2Delta, divK2Eval_reject] at h8
  · rintro ⟨n, rfl, hDiv⟩
    have h2n : 2 ∣ n := (hasBoundedDivisor_two_iff n).mp hDiv
    cases n with
    | zero =>
      simp [encodePair, toBits_zero, toBits_two, doubleBits, divK2Eval, divK2Delta]
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have heven : (m + 1) % 2 = 0 := by omega
      have htb : toBits (m + 1) = false :: toBits ((m + 1) / 2) := by
        rw [toBits_pos hpos]
        simp [heven]
      have hdiv_pos : 0 < (m + 1) / 2 := by omega
      have hrest_canon := toBits_canonical_pos hdiv_pos
      rw [encodePair, htb, toBits_two, doubleBits]
      simp only [List.cons_append, List.append_assoc]
      rw [divK2Eval, divK2Delta, divK2Eval, divK2Delta]
      rw [divK2Eval_append, divK2Eval_doubleBits_2, hrest_canon.2]
      decide

theorem divK2Delta_lt (q : Nat) (b : Bool) : divK2Delta q b < divK2DTM.numStates + 1 := by
  cases b <;> match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 =>
    simp [divK2Delta, divK2DTM]

theorem divK2Delta_ne_10 (q : Nat) (b : Bool) : divK2Delta q b ≠ 10 := by
  cases b <;> match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 =>
    simp [divK2Delta]

theorem divK2DTM_step_bool (q : Fin (divK2DTM.numStates + 1))
    (hq10 : q.val ≠ 10) (hq11 : q.val ≠ 11) (b : Bool)
    (left : List (Sym 0)) (rest : List Bool) :
    divK2DTM.step
      { state := q
        tapes := fun _ => scanTape left (b :: rest) } =
      { state := ⟨divK2Delta q.val b, divK2Delta_lt q.val b⟩
        tapes := fun _ => scanTape (Sym.ofBool b :: left) rest } := by
  rcases q with ⟨qv, hqv⟩
  change qv < 12 at hqv
  change qv ≠ 10 at hq10
  change qv ≠ 11 at hq11
  have hcases : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 ∨ qv = 4 ∨ qv = 5 ∨
                qv = 6 ∨ qv = 7 ∨ qv = 8 ∨ qv = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases b <;> cases rest <;> rfl

theorem divK2DTM_step_blank (q : Fin (divK2DTM.numStates + 1))
    (hq10 : q.val ≠ 10) (left : List (Sym 0)) :
    let cf := divK2DTM.step { state := q, tapes := fun _ => scanTape left [] }
    divK2DTM.status cf.state ≠ .running ∧
    (q.val = 8 ↔ divK2DTM.status cf.state = .accept) := by
  rcases q with ⟨qv, hqv⟩
  change qv < 12 at hqv
  change qv ≠ 10 at hq10
  have hcases : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 ∨ qv = 4 ∨ qv = 5 ∨
                qv = 6 ∨ qv = 7 ∨ qv = 8 ∨ qv = 9 ∨ qv = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨(fun h => by cases h), ?_⟩
    constructor <;> intro h <;> first | rfl | omega | cases h

/-- The `k = 2` slice `DIV_k2` is in `P`, witnessed by the linear-time DTM `divK2DTM`. -/
theorem DIV_k2_inP : InP DIV_k2 := by
  refine ⟨divK2DTM, fun n => n + 1, PolyBound.add_const 1, ?_⟩
  intro w
  have hsim : ∀ (bs : List Bool) (q : Fin (divK2DTM.numStates + 1))
      (hq10 : q.val ≠ 10) (left : List (Sym 0)),
      let c : DTM.Config divK2DTM :=
        { state := q
          tapes := fun _ => scanTape left bs }
      let cf := divK2DTM.runFrom (bs.length + 1) c
      divK2DTM.status cf.state ≠ .running ∧
      (divK2Eval q.val bs = 8 ↔ divK2DTM.status cf.state = .accept) := by
    intro bs
    induction bs with
    | nil =>
      intro q hq10 left
      simpa [DTM.runFrom, divK2Eval] using divK2DTM_step_blank q hq10 left
    | cons b rest ih =>
      intro q hq10 left
      simp only [List.length_cons, divK2Eval]
      rw [Nat.succ_add, DTM.runFrom]
      by_cases h11 : q.val = 11
      · have hq11 : q = ⟨11, by decide⟩ := Fin.ext h11
        subst hq11
        have hhalted : divK2DTM.status ⟨11, by decide⟩ ≠ .running := by decide
        rw [DTM.step_of_halted divK2DTM _ hhalted,
            DTM.runFrom_of_halted divK2DTM _ _ hhalted]
        simp only [divK2Delta, divK2Eval_reject]
        exact ⟨by decide, by decide⟩
      · have hstep := divK2DTM_step_bool q hq10 h11 b left rest
        rw [hstep]
        exact ih ⟨divK2Delta q.val b, divK2Delta_lt q.val b⟩
          (divK2Delta_ne_10 q.val b) (Sym.ofBool b :: left)
  have hinit : divK2DTM.initConfig w =
      { state := ⟨0, by decide⟩
        tapes := fun _ => scanTape [] w } := by
    cases w <;> simp [DTM.initConfig, divK2DTM, scanTape, Tape.ofList, Tape.blank]
    all_goals (funext i; have hi : i.val = 0 := by omega; simp [hi])
  have hres := hsim w ⟨0, by decide⟩ (by decide) []
  dsimp only at hres ⊢
  unfold DTM.run
  rw [hinit]
  refine ⟨hres.1, ?_⟩
  rw [← divK2Eval_eq_8_iff w]
  exact hres.2

end NeonLean
