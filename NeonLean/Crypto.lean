/-
  NeonLean/Crypto.lean

  Cryptographic reductions connecting the bounded divisor language `DIV`
  to complete integer factorization, RSA private-key recovery & decryption,
  and the two-way Rabin square-root equivalence on semiprimes / Blum integers.

  All theorems are proved from scratch in pure Lean 4 (zero external dependencies,
  zero `sorry`, verified via `#print axioms`).
-/

import NeonLean.Encoding
import NeonLean.Complexity
import NeonLean.Div

namespace NeonLean

/-!
  ## 1. Coprimality & Modular Arithmetic Helpers
-/

theorem coprime_mul_dvd {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have h1 : b ∣ b * k := Nat.dvd_mul_right b k
  have hgcd : b ∣ Nat.gcd (b * k) (a * k) := Nat.dvd_gcd h1 hb
  rw [Nat.gcd_mul_right, Nat.gcd_comm, hcop, Nat.one_mul] at hgcd
  rcases hgcd with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

theorem IsPrime.coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  have hg_dvd_p : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  rcases hp.2 (Nat.gcd p q) hg_dvd_p with h1 | hp_eq
  · exact h1
  · exfalso
    have hg_dvd_q : p ∣ q := hp_eq ▸ Nat.gcd_dvd_right p q
    rcases hq.2 p hg_dvd_q with h1 | hEq
    · have := hp.1; omega
    · exact hne hEq

theorem mod_eq_mod_iff_sub_mod_eq_zero {a b m : Nat} (hle : b ≤ a) :
    a % m = b % m ↔ (a - b) % m = 0 := by
  cases m with
  | zero =>
    simp only [Nat.mod_zero]
    omega
  | succ m' =>
    have hm : 0 < m' + 1 := Nat.succ_pos m'
    have hab : a = b + (a - b) := by omega
    constructor
    · intro h
      have h1 : (b % (m' + 1) + (a - b) % (m' + 1)) % (m' + 1) = b % (m' + 1) := by
        rw [← Nat.add_mod, ← hab, h]
      have hb_lt : b % (m' + 1) < m' + 1 := Nat.mod_lt b hm
      have hd_lt : (a - b) % (m' + 1) < m' + 1 := Nat.mod_lt (a - b) hm
      by_cases hsum : b % (m' + 1) + (a - b) % (m' + 1) < m' + 1
      · rw [Nat.mod_eq_of_lt hsum] at h1
        omega
      · have hsub : (b % (m' + 1) + (a - b) % (m' + 1)) % (m' + 1) =
                    b % (m' + 1) + (a - b) % (m' + 1) - (m' + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsub] at h1
        omega
    · intro h0
      rw [hab, Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod]

/-!
  ## 2. Complete Prime Factorization via `DIV` (`≤ (bitLen n)²` Queries)
-/

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Complete prime factorization using a `DIV` oracle `oracle n k = true ↔ HasBoundedDivisor n k`.
    Returns `(primeFactors, totalQueries)`. -/
def factorAll (oracle : Nat → Nat → Bool) (n : Nat) : List Nat × Nat :=
  if _hn : 2 ≤ n then
    let res := binarySearchFirst (oracle n) 1 n
    let p := res.1
    let q1 := res.2
    if _hp : 1 < p ∧ p ∣ n then
      let sub := factorAll oracle (n / p)
      (p :: sub.1, q1 + sub.2)
    else
      ([], q1)
  else
    ([], 0)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) _hp.1

theorem bitLen_div_le_pred {n p : Nat} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    bitLen (n / p) + 1 ≤ bitLen n := by
  have hdiv_le : n / p ≤ n / 2 := Nat.div_le_div_left hp (by omega)
  have hmono : bitLen (n / p) ≤ bitLen (n / 2) := bitLen_mono hdiv_le
  have hpos : 0 < n := by omega
  have hbl : bitLen n = bitLen (n / 2) + 1 := by
    unfold bitLen
    rw [toBits_pos hpos, List.length_cons]
  omega

/-- Complete prime factorization theorem: for every `n ≥ 1` and valid `DIV` oracle,
    `factorAll oracle n` returns a list of prime factors whose product is `n`
    (with head equal to the least prime factor of `n`), using at most `(bitLen n)^2`
    adaptive `DIV` queries. -/
theorem factorAll_spec (oracle : Nat → Nat → Bool)
    (hOracle : ∀ n k, oracle n k = true ↔ HasBoundedDivisor n k)
    (n : Nat) (hn : 1 ≤ n) :
    let res := factorAll oracle n
    (∀ p ∈ res.1, IsPrime p) ∧
    listProd res.1 = n ∧
    (∀ p ∈ res.1, ∀ q, 1 < q → q ∣ n → res.1.head? = some p → p ≤ q) ∧
    res.2 ≤ bitLen n * bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn2 : 2 ≤ n
    · unfold factorAll
      rw [dite_eq_left hn2]
      have hlpf := div_oracle_finds_least_prime_factor hn2 (oracle n) (hOracle n)
      dsimp only at hlpf ⊢
      generalize hres_eq : binarySearchFirst (oracle n) 1 n = res at hlpf ⊢
      rcases hlpf with ⟨hp_prime, hp_dvd, hp_least, hq1_le⟩
      have hp_gt1 : 1 < res.1 := by have := hp_prime.1; omega
      have hcond : 1 < res.1 ∧ res.1 ∣ n := ⟨hp_gt1, hp_dvd⟩
      rw [dite_eq_left hcond]
      dsimp only
      have hsub_lt : n / res.1 < n := Nat.div_lt_self (by omega) hp_gt1
      have hsub_pos : 1 ≤ n / res.1 := by
        have hle : res.1 ≤ n := Nat.le_of_dvd (by omega) hp_dvd
        exact Nat.div_pos hle (by omega)
      have hih := ih (n / res.1) hsub_lt hsub_pos
      dsimp only at hih
      rcases hih with ⟨hsub_prime, hsub_prod, _, hsub_q⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hpMem
        simp only [List.mem_cons] at hpMem
        rcases hpMem with rfl | hpSub
        · exact hp_prime
        · exact hsub_prime p hpSub
      · simp only [listProd, hsub_prod]
        exact Nat.mul_div_cancel' hp_dvd
      · intro p _ q hq1 hqn hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact hp_least q hq1 hqn
      · have hbl_drop : bitLen (n / res.1) + 1 ≤ bitLen n :=
          bitLen_div_le_pred hn2 hp_prime.1
        have hbl_pos : 1 ≤ bitLen n := by omega
        have hb'_sq : bitLen (n / res.1) * bitLen (n / res.1) ≤ (bitLen n - 1) * (bitLen n - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hident : bitLen n + (bitLen n - 1) * (bitLen n - 1) ≤ bitLen n * bitLen n := by
          cases hbl_eq : bitLen n with
          | zero => omega
          | succ k =>
            simp only [Nat.add_sub_cancel]
            have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
              omega
            omega
        omega
    · have hn1 : n = 1 := by omega
      subst hn1
      unfold factorAll
      simp [listProd]

/-!
  ## 3. Extended Euclidean Algorithm & Modular Inverse
-/

/-- Extended Euclidean algorithm returning `(g, x, y)` with `g = gcd(a, b)`
    and Bézout's identity `a * x + b * y = g`. -/
def egcd (a b : Nat) : Nat × Int × Int :=
  if _hb : b = 0 then
    (a, 1, 0)
  else
    let res := egcd b (a % b)
    (res.1, res.2.2, res.2.1 - ((a / b : Nat) : Int) * res.2.2)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

theorem egcd_spec (a b : Nat) :
    let res := egcd a b
    res.1 = Nat.gcd a b ∧
    (a : Int) * res.2.1 + (b : Int) * res.2.2 = (res.1 : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold egcd
    split
    · rename_i hb
      subst hb
      simp [Nat.gcd_zero_right]
    · rename_i hb
      have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
      have hlt : a % b < b := Nat.mod_lt a hb_pos
      have hih := ih (a % b) hlt b
      dsimp only at hih ⊢
      rcases hih with ⟨hgcd, hbez⟩
      constructor
      · rw [hgcd, Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm]
      · have hdiv_nat : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
          have := congrArg (fun t : Nat => (t : Int)) hdiv_nat
          simpa [Int.natCast_add, Int.natCast_mul] using this
        have hcalc : (a : Int) * (egcd b (a % b)).2.2 +
                     (b : Int) * ((egcd b (a % b)).2.1 - ((a / b : Nat) : Int) * (egcd b (a % b)).2.2) =
                     (b : Int) * (egcd b (a % b)).2.1 + ((a % b : Nat) : Int) * (egcd b (a % b)).2.2 := by
          rw [hdiv, Int.add_mul, Int.mul_sub, Int.mul_assoc]
          omega
        rw [hcalc]
        exact hbez

/-- Deterministic modular inverse `e⁻¹ mod m` computed via `egcd`. -/
def modInv (e m : Nat) : Nat :=
  let res := egcd e m
  (res.2.1 % (m : Int)).toNat

theorem modInv_spec {e m : Nat} (hm : 0 < m) (hcop : Nat.gcd e m = 1) :
    modInv e m < m ∧ (e * modInv e m) % m = 1 % m := by
  unfold modInv
  have hspec := egcd_spec e m
  dsimp only at hspec ⊢
  rcases hspec with ⟨hg, hbez⟩
  rw [hcop] at hg
  rw [hg] at hbez
  have hm_int_pos : (0 : Int) < (m : Int) := by omega
  have hmod_nonneg : 0 ≤ (egcd e m).2.1 % (m : Int) := Int.emod_nonneg _ (by omega)
  have hmod_lt : (egcd e m).2.1 % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hm_int_pos
  have htoNat_eq : ((((egcd e m).2.1 % (m : Int)).toNat : Nat) : Int) = (egcd e m).2.1 % (m : Int) :=
    Int.toNat_of_nonneg hmod_nonneg
  constructor
  · omega
  · have hcong : ((e * ((egcd e m).2.1 % (m : Int)).toNat : Nat) : Int) % (m : Int) =
                 (1 : Int) % (m : Int) := by
      have hmul : ((e * ((egcd e m).2.1 % (m : Int)).toNat : Nat) : Int) =
                  (e : Int) * ((egcd e m).2.1 % (m : Int)) := by
        rw [Int.natCast_mul, htoNat_eq]
      rw [hmul, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hex_eq : (e : Int) * (egcd e m).2.1 = 1 + (m : Int) * (-(egcd e m).2.2) := by
        rw [Int.mul_neg]
        omega
      rw [hex_eq, Int.add_mul_emod_self_left]
    have h1 : (((e * ((egcd e m).2.1 % (m : Int)).toNat) % m : Nat) : Int) = ((1 % m : Nat) : Int) := by
      simpa [Int.natCast_emod] using hcong
    exact Int.ofNat.inj h1

/-!
  ## 4. Fermat's Little Theorem (Self-Contained Proof via Binomial Coefficients)
-/

/-- Binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold choose
    have hgt : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          unfold choose
          rw [ihm k' (by omega), ihm (k' + 1) (by omega)]
    rw [ih, hgt n (n + 1) (by omega)]

theorem choose_mul_factorials (n k : Nat) (hk : k ≤ n) :
    choose n k * factorial k * factorial (n - k) = factorial n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose, factorial]
    | succ k =>
      by_cases hEq : k = n
      · subst hEq
        rw [choose_self]
        simp [factorial]
      · have hk_le : k ≤ n := by omega
        have hk1_le : k + 1 ≤ n := by omega
        have ih1 := ih k hk_le
        have ih2 := ih (k + 1) hk1_le
        unfold choose
        rw [Nat.add_mul, Nat.add_mul]
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub1]
        have ht1 : choose n k * factorial (k + 1) * factorial (n - k) = (k + 1) * factorial n := by
          calc
            choose n k * factorial (k + 1) * factorial (n - k)
                = choose n k * ((k + 1) * factorial k) * factorial (n - k) := rfl
            _ = (k + 1) * (choose n k * factorial k * factorial (n - k)) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (k + 1) * factorial n := by rw [ih1]
        have hnk_eq : n - k = (n - (k + 1)) + 1 := by omega
        have hfac_nk : factorial (n - k) = (n - k) * factorial (n - (k + 1)) := by
          have hstep : factorial ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * factorial (n - (k + 1)) := rfl
          rw [← hnk_eq] at hstep
          exact hstep
        have ht2 : choose n (k + 1) * factorial (k + 1) * factorial (n - k) = (n - k) * factorial n := by
          calc
            choose n (k + 1) * factorial (k + 1) * factorial (n - k)
                = choose n (k + 1) * factorial (k + 1) * ((n - k) * factorial (n - (k + 1))) := by
                  rw [hfac_nk]
            _ = (n - k) * (choose n (k + 1) * factorial (k + 1) * factorial (n - (k + 1))) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (n - k) * factorial n := by rw [ih2]
        rw [ht1, ht2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum, factorial]

theorem IsPrime.dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  have hid := choose_mul_factorials p k (by omega)
  have hpf : p ∣ factorial p := dvd_factorial (by have := hp.1; omega) (Nat.le_refl p)
  rw [← hid] at hpf
  rcases hp.dvd_mul hpf with h1 | h2
  · rcases hp.dvd_mul h1 with hchoose | hfk
    · exact hchoose
    · exfalso
      have := hp.dvd_factorial_le hfk
      omega
  · exfalso
    have := hp.dvd_factorial_le h2
    omega

/-- Binomial expansion of `(a + 1)^n` as a finite sum `∑_{k=0}^n choose n k * a^k`. -/
def binomSum (n a : Nat) : Nat → Nat
  | 0 => choose n 0 * a ^ 0
  | k + 1 => binomSum n a k + choose n (k + 1) * a ^ (k + 1)

theorem binomSum_succ_eq (n a : Nat) :
    binomSum (n + 1) a (n + 1) = (a + 1) * binomSum n a n := by
  have hpart : ∀ k, k ≤ n →
      binomSum (n + 1) a k + choose n k * a ^ (k + 1) = (a + 1) * binomSum n a k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [binomSum, choose, Nat.pow_zero, Nat.pow_succ]
      omega
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hbs1 : binomSum (n + 1) a (k + 1) =
                  binomSum (n + 1) a k + (choose n k + choose n (k + 1)) * a ^ (k + 1) := rfl
      have hbs2 : binomSum n a (k + 1) =
                  binomSum n a k + choose n (k + 1) * a ^ (k + 1) := rfl
      rw [hbs1, hbs2, Nat.add_mul, Nat.mul_add]
      have hpow : a * (choose n (k + 1) * a ^ (k + 1)) = choose n (k + 1) * a ^ (k + 1 + 1) := by
        calc
          a * (choose n (k + 1) * a ^ (k + 1))
              = choose n (k + 1) * (a ^ (k + 1) * a) := by
                rw [Nat.mul_left_comm, Nat.mul_comm a (a ^ (k + 1))]
          _ = choose n (k + 1) * a ^ (k + 1 + 1) := rfl
      have hmul1 : (a + 1) * (choose n (k + 1) * a ^ (k + 1)) =
                   choose n (k + 1) * a ^ (k + 1 + 1) + choose n (k + 1) * a ^ (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul, hpow]
      rw [hmul1]
      omega
  have hfull := hpart n (Nat.le_refl n)
  have hbs : binomSum (n + 1) a (n + 1) =
             binomSum (n + 1) a n + choose (n + 1) (n + 1) * a ^ (n + 1) := rfl
  rw [hbs, choose_self (n + 1)]
  rw [choose_self n] at hfull
  exact hfull

theorem pow_add_one_eq_binomSum (n a : Nat) : (a + 1) ^ n = binomSum n a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, ih, binomSum_succ_eq]

theorem binomSum_interior_dvd {p a : Nat} (hp : IsPrime p) :
    ∀ k, 1 ≤ k → k < p → p ∣ (binomSum p a k - 1) := by
  intro k hk1 hkp
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [binomSum, choose, Nat.pow_zero, Nat.mul_one, Nat.add_sub_cancel_left]
      exact Nat.dvd_trans (hp.dvd_choose (by omega) hkp) (Nat.dvd_mul_right _ _)
    | succ m =>
      have hm_dvd := ih (by omega) (by omega)
      have hterm_dvd : p ∣ choose p (m + 2) * a ^ (m + 2) :=
        Nat.dvd_trans (hp.dvd_choose (by omega) hkp) (Nat.dvd_mul_right _ _)
      have hge1 : 1 ≤ binomSum p a (m + 1) := by
        clear hm_dvd hterm_dvd ih
        induction (m + 1) with
        | zero => simp [binomSum, choose]
        | succ r ihr => unfold binomSum; omega
      unfold binomSum
      have hsub : binomSum p a (m + 1) + choose p (m + 2) * a ^ (m + 2) - 1 =
                  (binomSum p a (m + 1) - 1) + choose p (m + 2) * a ^ (m + 2) := by omega
      rw [hsub]
      exact Nat.dvd_add hm_dvd hterm_dvd

/-- Freshman's dream: `(a + 1)^p % p = (a^p + 1) % p` for every prime `p`. -/
theorem pow_succ_mod_prime {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp2 : 2 ≤ p := hp.1
  rw [pow_add_one_eq_binomSum]
  have hp_eq : p = (p - 1) + 1 := by omega
  have hbs : binomSum p a p = binomSum p a (p - 1) + choose p p * a ^ p := by
    have hstep : binomSum p a ((p - 1) + 1) =
                 binomSum p a (p - 1) + choose p ((p - 1) + 1) * a ^ ((p - 1) + 1) := rfl
    rw [← hp_eq] at hstep
    exact hstep
  rw [hbs, choose_self, Nat.one_mul]
  have hint := @binomSum_interior_dvd p a hp (p - 1) (by omega) (by omega)
  have hge1 : 1 ≤ binomSum p a (p - 1) := by
    clear hint
    induction (p - 1) with
    | zero => simp [binomSum, choose]
    | succ r ihr => unfold binomSum; omega
  rcases hint with ⟨c, hc⟩
  have hsum : binomSum p a (p - 1) + a ^ p = (a ^ p + 1) + p * c := by omega
  rw [hsum, Nat.add_mul_mod_self_left]

/-- Fermat's Little Theorem (additive form): `a^p % p = a % p` for all prime `p` and `a : ℕ`. -/
theorem fermat_little_pow {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp_pos : 0 < p := by have := hp.1; omega
    have h0 : 0 ^ p = 0 := Nat.zero_pow hp_pos
    rw [h0]
  | succ a ih =>
    rw [pow_succ_mod_prime hp a]
    rw [Nat.add_mod, ih, ← Nat.add_mod]

/-- Fermat's Little Theorem (multiplicative form): if `p` is prime and `¬ (p ∣ a)`,
    then `a^(p - 1) % p = 1`. -/
theorem fermat_little {p a : Nat} (hp : IsPrime p) (hndvd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hpow := fermat_little_pow hp a
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hpow_split : a * a ^ (p - 1) = a ^ p := by
    have hstep : a ^ ((p - 1) + 1) = a ^ (p - 1) * a := Nat.pow_succ a (p - 1)
    rw [← hp1, Nat.mul_comm] at hstep
    exact hstep.symm
  have ha_pos : 0 < a := by
    apply Classical.byContradiction
    intro h0
    have : a = 0 := by omega
    subst this
    exact hndvd (Nat.dvd_zero p)
  have hpow_ge : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a ha_pos
  have hdvd_diff : p ∣ a * (a ^ (p - 1) - 1) := by
    have hmul : a * (a ^ (p - 1) - 1) = a ^ p - a := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow_split]
    rw [hmul]
    have hle : a ≤ a ^ p := by
      have : a * 1 ≤ a * a ^ (p - 1) := Nat.mul_le_mul_left a hpow_ge
      rw [hpow_split, Nat.mul_one] at this
      exact this
    exact Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hle).mp hpow)
  rcases hp.dvd_mul hdvd_diff with hpa | hdvd1
  · exact absurd hpa hndvd
  · rcases hdvd1 with ⟨k, hk⟩
    have heq : a ^ (p - 1) = 1 + p * k := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hp.1; omega)]

/-!
  ## 5. RSA Cryptosystem Break from a `DIV` Oracle
-/

/-- An RSA modulus `N = p * q` with distinct primes `p` and `q`. -/
def IsRSAModulus (N p q : Nat) : Prop :=
  IsPrime p ∧ IsPrime q ∧ p ≠ q ∧ N = p * q

/-- Euler's totient for an RSA modulus `N = p * q`. -/
def rsaPhi (p q : Nat) : Nat := (p - 1) * (q - 1)

/-- Valid RSA public key `(N, e)` with hidden prime factors `p, q`. -/
def ValidRSAKey (N p q e : Nat) : Prop :=
  IsRSAModulus N p q ∧ 1 < e ∧ Nat.gcd e (rsaPhi p q) = 1

/-- Deterministic RSA key-recovery attack using a `DIV` oracle for `N`.
    Returns `(p', q', d, numQueries)`. -/
def rsaRecoverKey (oracle : Nat → Bool) (N e : Nat) : Nat × Nat × Nat × Nat :=
  let res := binarySearchFirst oracle 1 N
  let p := res.1
  let q := N / p
  let phi := rsaPhi p q
  let d := modInv e phi
  (p, q, d, res.2)

theorem pow_mod_eq_of_mod_eq {a b k m : Nat} (h : a % m = b % m) :
    a ^ k % m = b ^ k % m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, h, ← Nat.mul_mod]

/-- Core RSA decryption congruence modulo a single prime factor `p`:
    for any `a, t : ℕ`, `a^(1 + t * (p - 1)) % p = a % p`. -/
theorem pow_one_add_mul_pred_mod_prime {p : Nat} (hp : IsPrime p) (a t : Nat) :
    a ^ (1 + t * (p - 1)) % p = a % p := by
  by_cases hpa : p ∣ a
  · rcases hpa with ⟨k, rfl⟩
    rw [Nat.pow_add, Nat.pow_one, Nat.mul_mod, Nat.mul_mod_right, Nat.zero_mul, Nat.zero_mod]
  · rw [Nat.pow_add, Nat.pow_one, Nat.mul_mod]
    have hpow : a ^ (t * (p - 1)) % p = 1 := by
      rw [Nat.mul_comm, Nat.pow_mul]
      have h1 : (a ^ (p - 1)) ^ t % p = 1 ^ t % p :=
        pow_mod_eq_of_mod_eq (by rw [fermat_little hp hpa, Nat.mod_eq_of_lt (by have := hp.1; omega)])
      rw [h1, Nat.one_pow, Nat.mod_eq_of_lt (by have := hp.1; omega)]
    rw [hpow, Nat.mul_one, Nat.mod_mod]

/-- Full RSA decryption correctness for EVERY message `m < N` (no coprimality needed):
    if `N = p * q` with distinct primes `p ≠ q` and `(e * d) % ((p-1)*(q-1)) = 1`,
    then `((m ^ e % N) ^ d) % N = m`. -/
theorem rsa_decrypt_correct {N p q e d m : Nat}
    (hMod : IsRSAModulus N p q) (hd : (e * d) % rsaPhi p q = 1) (hm : m < N) :
    ((m ^ e % N) ^ d) % N = m := by
  rcases hMod with ⟨hp, hq, hne, rfl⟩
  have hphi_pos : 0 < rsaPhi p q :=
    Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)
  have hed_eq : e * d = 1 + (e * d / rsaPhi p q) * rsaPhi p q := by
    have hdiv := Nat.div_add_mod (e * d) (rsaPhi p q)
    rw [hd, Nat.mul_comm] at hdiv
    omega
  have hstep : ((m ^ e % (p * q)) ^ d) % (p * q) = m ^ (e * d) % (p * q) := by
    rw [pow_mod_eq_of_mod_eq (Nat.mod_mod (m ^ e) (p * q)), ← Nat.pow_mul]
  rw [hstep]
  have hmod_p : m ^ (e * d) % p = m % p := by
    rw [hed_eq]
    have hmul : (e * d / rsaPhi p q) * rsaPhi p q =
                ((e * d / rsaPhi p q) * (q - 1)) * (p - 1) := by
      unfold rsaPhi
      rw [Nat.mul_comm (p - 1) (q - 1), ← Nat.mul_assoc]
    rw [hmul]
    exact pow_one_add_mul_pred_mod_prime hp m _
  have hmod_q : m ^ (e * d) % q = m % q := by
    rw [hed_eq]
    have hmul : (e * d / rsaPhi p q) * rsaPhi p q =
                ((e * d / rsaPhi p q) * (p - 1)) * (q - 1) := by
      unfold rsaPhi
      rw [← Nat.mul_assoc]
    rw [hmul]
    exact pow_one_add_mul_pred_mod_prime hq m _
  have hge : m ≤ m ^ (e * d) := by
    cases m with
    | zero => exact Nat.zero_le _
    | succ m' =>
      have hed_pos : 1 ≤ e * d := by omega
      calc m' + 1 = (m' + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (m' + 1) ^ (e * d) := Nat.pow_le_pow_right (Nat.succ_pos m') hed_pos
  have hp_dvd : p ∣ (m ^ (e * d) - m) :=
    Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hge).mp hmod_p)
  have hq_dvd : q ∣ (m ^ (e * d) - m) :=
    Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hge).mp hmod_q)
  have hpq_dvd : p * q ∣ (m ^ (e * d) - m) :=
    coprime_mul_dvd (hp.coprime_of_ne hq hne) hp_dvd hq_dvd
  have hmod_pq : m ^ (e * d) % (p * q) = m % (p * q) :=
    (mod_eq_mod_iff_sub_mod_eq_zero hge).mpr (Nat.mod_eq_zero_of_dvd hpq_dvd)
  rw [hmod_pq, Nat.mod_eq_of_lt hm]

/-- **Main RSA Break Theorem**: Given any `DIV` oracle for an RSA modulus `N = p * q`
    and public exponent `e`, `rsaRecoverKey` deterministically recovers the exact prime
    factors, recovers the private exponent `d < φ(N)`, decrypts every message `m < N`,
    and makes at most `bitLen N` oracle queries. -/
theorem rsaRecoverKey_breaks_rsa {N p q e : Nat}
    (hKey : ValidRSAKey N p q e)
    (oracle : Nat → Bool)
    (hOracle : ∀ k, oracle k = true ↔ HasBoundedDivisor N k) :
    let res := rsaRecoverKey oracle N e
    let p' := res.1
    let q' := res.2.1
    let d  := res.2.2.1
    let queries := res.2.2.2
    ((p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)) ∧
    d < rsaPhi p q ∧
    (e * d) % rsaPhi p q = 1 ∧
    (∀ m, m < N → ((m ^ e % N) ^ d) % N = m) ∧
    queries ≤ bitLen N := by
  rcases hKey with ⟨⟨hp, hq, hne, rfl⟩, he1, hcop⟩
  have hN2 : 2 ≤ p * q := by
    calc 2 ≤ 2 * 2 := by omega
      _ ≤ p * q := Nat.mul_le_mul hp.1 hq.1
  have hlpf := div_oracle_finds_least_prime_factor hN2 oracle hOracle
  dsimp only at hlpf
  rcases hlpf with ⟨hp'_prime, hp'_dvd, hp'_least, hq_le⟩
  unfold rsaRecoverKey
  dsimp only
  generalize hp'_eq : (binarySearchFirst oracle 1 (p * q)).1 = p' at hp'_prime hp'_dvd hp'_least ⊢
  have hcases : (p' = p ∧ p * q / p' = q) ∨ (p' = q ∧ p * q / p' = p) := by
    rcases hp'_prime.dvd_mul hp'_dvd with hdp | hdq
    · rcases hp.2 p' hdp with h1 | hEq
      · have := hp'_prime.1; omega
      · left
        refine ⟨hEq, ?_⟩
        rw [hEq]
        exact Nat.mul_div_cancel_left q (by have := hp.1; omega)
    · rcases hq.2 p' hdq with h1 | hEq
      · have := hp'_prime.1; omega
      · right
        refine ⟨hEq, ?_⟩
        rw [hEq, Nat.mul_comm]
        exact Nat.mul_div_cancel_left p (by have := hq.1; omega)
  have hphi_eq : rsaPhi p' (p * q / p') = rsaPhi p q := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]
    · rw [h2, h1, rsaPhi, rsaPhi, Nat.mul_comm]
  have hphi_ge2 : 2 ≤ rsaPhi p q := by
    unfold rsaPhi
    have hp1 : 2 ≤ p := hp.1
    have hq1 : 2 ≤ q := hq.1
    have hmax : 3 ≤ p ∨ 3 ≤ q := by omega
    rcases hmax with hp3 | hq3
    · calc 2 = 2 * 1 := by omega
        _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    · calc 2 = 1 * 2 := by omega
        _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [hphi_eq]
  have hinv := modInv_spec (by omega : 0 < rsaPhi p q) hcop
  have hed1 : (e * modInv e (rsaPhi p q)) % rsaPhi p q = 1 := by
    rw [hinv.2, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hcases, hinv.1, hed1, ?_, hq_le⟩
  intro m hm
  exact rsa_decrypt_correct ⟨hp, hq, hne, rfl⟩ hed1 hm

/-!
  ## 6. Two-Way Rabin Cryptosystem Equivalence

  (A) **Rabin Collision → Factoring & `DIV`**: any nontrivial square-root collision
      `x^2 ≡ y^2 (mod N)` with `x ≢ ±y (mod N)` yields a prime factor of `N = p * q`
      via `gcd(|x - y|, N)`.
  (B) **`DIV` → Inverting the Rabin Trapdoor on Blum Integers**: for any Blum modulus
      `N = p * q` (`p ≡ q ≡ 3 (mod 4)`), a `DIV` oracle recovers `(p, q)` in `≤ bitLen N`
      queries and deterministically extracts a square root of `m^2 mod N` via CRT.
-/

/-- Absolute difference of two natural numbers. -/
def natDist (x y : Nat) : Nat :=
  if y ≤ x then x - y else y - x

/-- **Rabin Collision Factoring Theorem**:
    Given `N = p * q` (distinct primes) and `x, y` with `x^2 ≡ y^2 (mod N)`
    and `x ≢ y (mod N)`, `(x + y) ≢ 0 (mod N)`, `d := gcd(|x - y|, N)` is
    equal to either `p` or `q` (a nontrivial prime factor of `N`). -/
theorem rabin_collision_factors_semiprime {N p q x y : Nat}
    (hMod : IsRSAModulus N p q)
    (hSq : (x * x) % N = (y * y) % N)
    (hNe : x % N ≠ y % N)
    (hAddNe : (x + y) % N ≠ 0) :
    let d := Nat.gcd (natDist x y) N
    (d = p ∨ d = q) ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  rcases hMod with ⟨hp, hq, hne, rfl⟩
  have hmain : ∀ a b : Nat, b ≤ a →
      (a * a) % (p * q) = (b * b) % (p * q) →
      a % (p * q) ≠ b % (p * q) →
      (a + b) % (p * q) ≠ 0 →
      Nat.gcd (a - b) (p * q) = p ∨ Nat.gcd (a - b) (p * q) = q := by
    intro a b hba hsq hne_mod hadd_ne
    have hbb_le : b * b ≤ a * a := Nat.mul_le_mul hba hba
    have hdiff_mul : (a - b) * (a + b) = a * a - b * b := by
      have h1 : (a - b) * (a + b) + b * b = a * a := by
        rw [Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
        have hba_mul : b * a = a * b := Nat.mul_comm b a
        have hle1 : b * a ≤ a * a := Nat.mul_le_mul_right a hba
        have hle2 : b * b ≤ a * b := Nat.mul_le_mul_right b hba
        omega
      omega
    have hpq_dvd_prod : p * q ∣ (a - b) * (a + b) := by
      rw [hdiff_mul]
      exact Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hbb_le).mp hsq)
    have hp_dvd_prod : p ∣ (a - b) * (a + b) :=
      Nat.dvd_trans (Nat.dvd_mul_right p q) hpq_dvd_prod
    have hq_dvd_prod : q ∣ (a - b) * (a + b) :=
      Nat.dvd_trans (Nat.dvd_mul_left q p) hpq_dvd_prod
    have hnot_both_sub : ¬ (p ∣ (a - b) ∧ q ∣ (a - b)) := by
      rintro ⟨hpa, hqa⟩
      have hpq_sub : p * q ∣ (a - b) := coprime_mul_dvd (hp.coprime_of_ne hq hne) hpa hqa
      exact hne_mod ((mod_eq_mod_iff_sub_mod_eq_zero hba).mpr (Nat.mod_eq_zero_of_dvd hpq_sub))
    have hnot_both_add : ¬ (p ∣ (a + b) ∧ q ∣ (a + b)) := by
      rintro ⟨hpa, hqa⟩
      have hpq_add : p * q ∣ (a + b) := coprime_mul_dvd (hp.coprime_of_ne hq hne) hpa hqa
      exact hadd_ne (Nat.mod_eq_zero_of_dvd hpq_add)
    rcases hp.dvd_mul hp_dvd_prod with hp_sub | hp_add
    · have hq_not_sub : ¬ (q ∣ (a - b)) := fun hq_sub => hnot_both_sub ⟨hp_sub, hq_sub⟩
      left
      have hg_dvd_pq : Nat.gcd (a - b) (p * q) ∣ p * q := Nat.gcd_dvd_right _ _
      have hp_dvd_g : p ∣ Nat.gcd (a - b) (p * q) :=
        Nat.dvd_gcd hp_sub (Nat.dvd_mul_right p q)
      rcases hp_dvd_g with ⟨k, hk⟩
      have hk_dvd_q : k ∣ q := by
        rcases hg_dvd_pq with ⟨m, hm⟩
        rw [hk, Nat.mul_assoc] at hm
        have hpos : 0 < p := by have := hp.1; omega
        have hq_eq : q = k * m := Nat.eq_of_mul_eq_mul_left hpos hm
        exact ⟨m, hq_eq⟩
      rcases hq.2 k hk_dvd_q with hk1 | hkq
      · rw [hk1, Nat.mul_one] at hk
        exact hk
      · exfalso
        rw [hkq] at hk
        have hq_dvd_g : q ∣ Nat.gcd (a - b) (p * q) := ⟨p, by rw [hk, Nat.mul_comm]⟩
        exact hq_not_sub (Nat.dvd_trans hq_dvd_g (Nat.gcd_dvd_left _ _))
    · have hq_not_add : ¬ (q ∣ (a + b)) := fun hq_add => hnot_both_add ⟨hp_add, hq_add⟩
      have hq_sub : q ∣ (a - b) := by
        rcases hq.dvd_mul hq_dvd_prod with h | h
        · exact h
        · exact absurd h hq_not_add
      have hp_not_sub : ¬ (p ∣ (a - b)) := fun hp_sub => hnot_both_sub ⟨hp_sub, hq_sub⟩
      right
      have hg_dvd_pq : Nat.gcd (a - b) (p * q) ∣ p * q := Nat.gcd_dvd_right _ _
      have hq_dvd_g : q ∣ Nat.gcd (a - b) (p * q) :=
        Nat.dvd_gcd hq_sub (Nat.dvd_mul_left q p)
      rcases hq_dvd_g with ⟨k, hk⟩
      have hk_dvd_p : k ∣ p := by
        rcases hg_dvd_pq with ⟨m, hm⟩
        rw [hk, Nat.mul_assoc] at hm
        have hpos : 0 < q := by have := hq.1; omega
        have hp_eq : p = k * m := by
          apply Nat.eq_of_mul_eq_mul_left hpos
          rw [Nat.mul_comm] at hm
          exact hm
        exact ⟨m, hp_eq⟩
      rcases hp.2 k hk_dvd_p with hk1 | hkp
      · rw [hk1, Nat.mul_one] at hk
        exact hk
      · exfalso
        rw [hkp] at hk
        have hp_dvd_g : p ∣ Nat.gcd (a - b) (p * q) := ⟨q, by rw [hk, Nat.mul_comm]⟩
        exact hp_not_sub (Nat.dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _))
  have hor : Nat.gcd (natDist x y) (p * q) = p ∨ Nat.gcd (natDist x y) (p * q) = q := by
    unfold natDist
    split
    · rename_i hyx
      exact hmain x y hyx hSq hNe hAddNe
    · rename_i hnot
      have hxy : x ≤ y := by omega
      exact hmain y x hxy hSq.symm hNe.symm (by rwa [Nat.add_comm])
  refine ⟨hor, ?_, ?_, Nat.gcd_dvd_right _ _⟩
  · rcases hor with hEq | hEq <;> rw [hEq]
    · have := hp.1; omega
    · have := hq.1; omega
  · have hp2 := hp.1
    have hq2 := hq.1
    rcases hor with hEq | hEq <;> rw [hEq]
    · calc p = p * 1 := (Nat.mul_one p).symm
        _ < p * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · calc q = 1 * q := (Nat.one_mul q).symm
        _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- A Blum modulus `N = p * q` with distinct primes `p ≡ q ≡ 3 (mod 4)`. -/
def IsBlumModulus (N p q : Nat) : Prop :=
  IsRSAModulus N p q ∧ p % 4 = 3 ∧ q % 4 = 3

/-- Explicit CRT combination of residues `(rp mod p, rq mod q)` modulo `p * q`. -/
def crtCombine (p q rp rq : Nat) : Nat :=
  let res := egcd p q
  let u := res.2.1
  let v := res.2.2
  let N : Int := (p * q : Nat)
  let val : Int := (rp : Int) * (q : Int) * v + (rq : Int) * (p : Int) * u
  (val % N).toNat

theorem crtCombine_spec {p q rp rq : Nat} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.gcd p q = 1) :
    let r := crtCombine p q rp rq
    r < p * q ∧ r % p = rp % p ∧ r % q = rq % q := by
  unfold crtCombine
  have hspec := egcd_spec p q
  dsimp only at hspec ⊢
  rcases hspec with ⟨hg, hbez⟩
  rw [hcop] at hg
  rw [hg] at hbez
  have hNpos : 0 < p * q := Nat.mul_pos hp hq
  have hNint : (0 : Int) < ((p * q : Nat) : Int) := by omega
  generalize hval_eq :
    (rp : Int) * (q : Int) * (egcd p q).2.2 + (rq : Int) * (p : Int) * (egcd p q).2.1 = val
  have hnn : 0 ≤ val % ((p * q : Nat) : Int) := Int.emod_nonneg val (by omega)
  have hlt : val % ((p * q : Nat) : Int) < ((p * q : Nat) : Int) := Int.emod_lt_of_pos val hNint
  have htoNat : (((val % ((p * q : Nat) : Int)).toNat : Nat) : Int) = val % ((p * q : Nat) : Int) :=
    Int.toNat_of_nonneg hnn
  refine ⟨by omega, ?_, ?_⟩
  · -- mod p
    have hp_dvd_N : (p : Int) ∣ ((p * q : Nat) : Int) := ⟨(q : Int), by rw [Int.natCast_mul]⟩
    have hmod_eq : (val % ((p * q : Nat) : Int)) % (p : Int) = val % (p : Int) :=
      Int.emod_emod_of_dvd val hp_dvd_N
    have hval_p : val % (p : Int) = (rp : Int) % (p : Int) := by
      have hqv : (q : Int) * (egcd p q).2.2 = 1 - (p : Int) * (egcd p q).2.1 := by omega
      have hrewrite : val = (rp : Int) + (p : Int) * ((rq : Int) * (egcd p q).2.1 - (rp : Int) * (egcd p q).2.1) := by
        rw [← hval_eq, Int.mul_assoc (rp : Int) (q : Int) (egcd p q).2.2, hqv,
            Int.mul_sub, Int.mul_one, Int.mul_sub]
        have h1 : (rq : Int) * (p : Int) * (egcd p q).2.1 = (p : Int) * ((rq : Int) * (egcd p q).2.1) := by
          simp [Int.mul_assoc, Int.mul_left_comm]
        have h2 : (rp : Int) * ((p : Int) * (egcd p q).2.1) = (p : Int) * ((rp : Int) * (egcd p q).2.1) := by
          simp [Int.mul_left_comm]
        rw [h1, h2]
        omega
      rw [hrewrite, Int.add_mul_emod_self_left]
    have hint : ((((val % ((p * q : Nat) : Int)).toNat % p : Nat) : Int)) = ((rp % p : Nat) : Int) := by
      rw [Int.natCast_emod, htoNat, hmod_eq, hval_p, ← Int.natCast_emod]
    exact Int.ofNat.inj hint
  · -- mod q
    have hq_dvd_N : (q : Int) ∣ ((p * q : Nat) : Int) := ⟨(p : Int), by rw [Int.natCast_mul, Int.mul_comm]⟩
    have hmod_eq : (val % ((p * q : Nat) : Int)) % (q : Int) = val % (q : Int) :=
      Int.emod_emod_of_dvd val hq_dvd_N
    have hval_q : val % (q : Int) = (rq : Int) % (q : Int) := by
      have hpu : (p : Int) * (egcd p q).2.1 = 1 - (q : Int) * (egcd p q).2.2 := by omega
      have hrewrite : val = (rq : Int) + (q : Int) * ((rp : Int) * (egcd p q).2.2 - (rq : Int) * (egcd p q).2.2) := by
        rw [← hval_eq, Int.mul_assoc (rq : Int) (p : Int) (egcd p q).2.1, hpu,
            Int.mul_sub, Int.mul_one, Int.mul_sub]
        have h1 : (rp : Int) * (q : Int) * (egcd p q).2.2 = (q : Int) * ((rp : Int) * (egcd p q).2.2) := by
          simp [Int.mul_assoc, Int.mul_left_comm]
        have h2 : (rq : Int) * ((q : Int) * (egcd p q).2.2) = (q : Int) * ((rq : Int) * (egcd p q).2.2) := by
          simp [Int.mul_left_comm]
        rw [h1, h2]
        omega
      rw [hrewrite, Int.add_mul_emod_self_left]
    have hint : ((((val % ((p * q : Nat) : Int)).toNat % q : Nat) : Int)) = ((rq % q : Nat) : Int) := by
      rw [Int.natCast_emod, htoNat, hmod_eq, hval_q, ← Int.natCast_emod]
    exact Int.ofNat.inj hint

/-- Square-root formula modulo a Blum prime `p ≡ 3 (mod 4)`:
    for any `m : ℕ`, `((m^2)^((p+1)/4))^2 ≡ m^2 (mod p)`. -/
theorem blum_prime_sqrt_correct {p : Nat} (hp : IsPrime p) (hp3 : p % 4 = 3) (m : Nat) :
    let c := m * m
    let r := c ^ ((p + 1) / 4) % p
    (r * r) % p = c % p := by
  dsimp only
  have h1 : ((m * m) ^ ((p + 1) / 4) % p * ((m * m) ^ ((p + 1) / 4) % p)) % p =
            ((m * m) ^ ((p + 1) / 4) * (m * m) ^ ((p + 1) / 4)) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, ← Nat.pow_add]
  have hsum : (p + 1) / 4 + (p + 1) / 4 = (p + 1) / 2 := by omega
  rw [hsum]
  have hsq : (m * m) ^ ((p + 1) / 2) = m ^ (p + 1) := by
    have h2 : m * m = m ^ 2 := by simp [Nat.pow_succ]
    rw [h2, ← Nat.pow_mul]
    have heq : 2 * ((p + 1) / 2) = p + 1 := by omega
    rw [heq]
  rw [hsq, Nat.pow_succ, Nat.mul_mod, fermat_little_pow hp m, ← Nat.mul_mod]

/-- Deterministic Rabin trapdoor inverter on Blum integers using a `DIV` oracle.
    Given ciphertext `c` and Blum modulus `N`, returns `(root, queries)`. -/
def rabinInvertBlum (oracle : Nat → Bool) (N c : Nat) : Nat × Nat :=
  let res := binarySearchFirst oracle 1 N
  let p := res.1
  let q := N / p
  let rp := c ^ ((p + 1) / 4) % p
  let rq := c ^ ((q + 1) / 4) % q
  (crtCombine p q rp rq, res.2)

/-- **Rabin Trapdoor Inversion Theorem**:
    For every Blum modulus `N = p * q` (`p, q ≡ 3 (mod 4)`) and any message `m`,
    given ciphertext `c = (m * m) % N`, `rabinInvertBlum` with a `DIV` oracle
    deterministically finds a square root `r < N` with `(r * r) % N = c`
    in at most `bitLen N` oracle queries. -/
theorem rabinInvertBlum_inverts {N p q m : Nat}
    (hBlum : IsBlumModulus N p q)
    (oracle : Nat → Bool)
    (hOracle : ∀ k, oracle k = true ↔ HasBoundedDivisor N k) :
    let c := (m * m) % N
    let res := rabinInvertBlum oracle N c
    res.1 < N ∧ (res.1 * res.1) % N = c ∧ res.2 ≤ bitLen N := by
  rcases hBlum with ⟨⟨hp, hq, hne, rfl⟩, hp3, hq3⟩
  have hN2 : 2 ≤ p * q := by
    calc 2 ≤ 2 * 2 := by omega
      _ ≤ p * q := Nat.mul_le_mul hp.1 hq.1
  have hlpf := div_oracle_finds_least_prime_factor hN2 oracle hOracle
  dsimp only at hlpf
  rcases hlpf with ⟨hp'_prime, hp'_dvd, _, hq_le⟩
  unfold rabinInvertBlum
  dsimp only
  generalize hp'_eq : (binarySearchFirst oracle 1 (p * q)).1 = p' at hp'_prime hp'_dvd ⊢
  have hcases : (p' = p ∧ p * q / p' = q) ∨ (p' = q ∧ p * q / p' = p) := by
    rcases hp'_prime.dvd_mul hp'_dvd with hdp | hdq
    · rcases hp.2 p' hdp with h1 | hEq
      · have := hp'_prime.1; omega
      · left; exact ⟨hEq, by rw [hEq]; exact Nat.mul_div_cancel_left q (by have := hp.1; omega)⟩
    · rcases hq.2 p' hdq with h1 | hEq
      · have := hp'_prime.1; omega
      · right; exact ⟨hEq, by rw [hEq, Nat.mul_comm]; exact Nat.mul_div_cancel_left p (by have := hq.1; omega)⟩
  have hcore : ∀ (a b : Nat), IsPrime a → IsPrime b → a ≠ b → a % 4 = 3 → b % 4 = 3 →
      let c := (m * m) % (a * b)
      let ra := c ^ ((a + 1) / 4) % a
      let rb := c ^ ((b + 1) / 4) % b
      let r := crtCombine a b ra rb
      r < a * b ∧ (r * r) % (a * b) = c := by
    intro a b ha hb hab ha3 hb3
    dsimp only
    let c := (m * m) % (a * b)
    let ra := c ^ ((a + 1) / 4) % a
    let rb := c ^ ((b + 1) / 4) % b
    have hcrt := @crtCombine_spec a b ra rb
      (by have := ha.1; omega) (by have := hb.1; omega) (ha.coprime_of_ne hb hab)
    dsimp only at hcrt
    rcases hcrt with ⟨hr_lt, hr_a, hr_b⟩
    refine ⟨hr_lt, ?_⟩
    let r := crtCombine a b ra rb
    have hc_a : c % a = (m * m) % a :=
      Nat.mod_mod_of_dvd (m * m) (Nat.dvd_mul_right a b)
    have hc_b : c % b = (m * m) % b :=
      Nat.mod_mod_of_dvd (m * m) (Nat.dvd_mul_left b a)
    have hsq_a : (r * r) % a = c % a := by
      rw [Nat.mul_mod, hr_a, ← Nat.mul_mod]
      dsimp only [ra]
      have hpow_a : c ^ ((a + 1) / 4) % a = (m * m) ^ ((a + 1) / 4) % a :=
        pow_mod_eq_of_mod_eq hc_a
      rw [hpow_a, blum_prime_sqrt_correct ha ha3 m, ← hc_a]
    have hsq_b : (r * r) % b = c % b := by
      rw [Nat.mul_mod, hr_b, ← Nat.mul_mod]
      dsimp only [rb]
      have hpow_b : c ^ ((b + 1) / 4) % b = (m * m) ^ ((b + 1) / 4) % b :=
        pow_mod_eq_of_mod_eq hc_b
      rw [hpow_b, blum_prime_sqrt_correct hb hb3 m, ← hc_b]
    have hmod_ab : (r * r) % (a * b) = c % (a * b) := by
      by_cases hle : c ≤ r * r
      · have ha_dvd : a ∣ (r * r - c) :=
          Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hle).mp hsq_a)
        have hb_dvd : b ∣ (r * r - c) :=
          Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hle).mp hsq_b)
        have hab_dvd := coprime_mul_dvd (ha.coprime_of_ne hb hab) ha_dvd hb_dvd
        exact (mod_eq_mod_iff_sub_mod_eq_zero hle).mpr (Nat.mod_eq_zero_of_dvd hab_dvd)
      · have hle' : r * r ≤ c := by omega
        have ha_dvd : a ∣ (c - r * r) :=
          Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hle').mp hsq_a.symm)
        have hb_dvd : b ∣ (c - r * r) :=
          Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hle').mp hsq_b.symm)
        have hab_dvd := coprime_mul_dvd (ha.coprime_of_ne hb hab) ha_dvd hb_dvd
        exact ((mod_eq_mod_iff_sub_mod_eq_zero hle').mpr (Nat.mod_eq_zero_of_dvd hab_dvd)).symm
    rw [hmod_ab]
    exact Nat.mod_mod (m * m) (a * b)
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1]
    have ⟨hlt, hsq⟩ := hcore p q hp hq hne hp3 hq3
    exact ⟨hlt, hsq, hq_le⟩
  · rw [h2, h1]
    have hcomm : p * q = q * p := Nat.mul_comm p q
    have ⟨hlt, hsq⟩ := hcore q p hq hp hne.symm hq3 hp3
    rw [← hcomm] at hlt hsq
    exact ⟨hlt, hsq, hq_le⟩

end NeonLean
