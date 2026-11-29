/-
  NeonLean/WeakKeys.lean

  Direction A — Stage 2: Concrete Deterministic Algebraic RSA Breaks.
  1. `lcmUpTo B = lcm(1, ..., B)`, `IsSmoothMultiple B (lcmUpTo B)`,
     `B`-powersmoothness (`IsPowersmooth B m`), and `IsPowersmooth B m → m ∣ lcmUpTo B ∣ B!`.
  2. Verified binary modular exponentiation `powMod a e N = a^e % N`.
  3. **Pollard's `p - 1` RSA Break** (`pollard_pm1_factors_rsa`, `pollard_pm1_breaks_rsa`,
     `pollard_pm1_powersmooth_breaks_rsa`): deterministically factors `N = p * q` and
     recovers the full RSA private key whenever `p - 1` is `B`-powersmooth.
  4. **Fermat's Close-Prime RSA Break** (`fermat_steps_exact_bound`, `fermatFactor_breaks_rsa`):
     proves the exact step bound `s - ceilSqrt N ≤ (q - p)^2 / (8 * √N)` and proves
     deterministic Fermat search recovers `(p, q)` and the full RSA private key within
     that budget.
-/

import NeonLean.Encoding
import NeonLean.Div
import NeonLean.Crypto
import NeonLean.Pratt
import NeonLean.AlgebraicAttack

namespace NeonLean

/-!
  ## 1. `lcmUpTo B` and `B`-Powersmoothness
-/

/-- Least common multiple of `{1, 2, ..., B}`. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (k + 1) (lcmUpTo k)

theorem lcmUpTo_pos (B : Nat) : 0 < lcmUpTo B := by
  induction B with
  | zero => simp [lcmUpTo]
  | succ k ih =>
    unfold lcmUpTo
    unfold Nat.lcm
    have hg_pos : 0 < Nat.gcd (k + 1) (lcmUpTo k) :=
      Nat.gcd_pos_of_pos_left (lcmUpTo k) (Nat.succ_pos k)
    have hg_le : Nat.gcd (k + 1) (lcmUpTo k) ≤ (k + 1) * lcmUpTo k :=
      Nat.le_trans (Nat.gcd_le_left (lcmUpTo k) (Nat.succ_pos k)) (Nat.le_mul_of_pos_right _ ih)
    exact Nat.div_pos hg_le hg_pos

theorem dvd_lcmUpTo {d B : Nat} (hd1 : 1 ≤ d) (hdB : d ≤ B) : d ∣ lcmUpTo B := by
  induction B with
  | zero => omega
  | succ k ih =>
    unfold lcmUpTo
    by_cases hEq : d = k + 1
    · subst hEq
      exact Nat.dvd_lcm_left (k + 1) (lcmUpTo k)
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_right (k + 1) (lcmUpTo k))

theorem lcmUpTo_dvd_factorial_of_le {k B : Nat} (hkB : k ≤ B) : lcmUpTo k ∣ factorial B := by
  induction k with
  | zero => exact Nat.one_dvd _
  | succ k ih =>
    unfold lcmUpTo
    exact Nat.lcm_dvd (dvd_factorial (Nat.succ_pos k) hkB) (ih (by omega))

theorem lcmUpTo_dvd_factorial (B : Nat) : lcmUpTo B ∣ factorial B :=
  lcmUpTo_dvd_factorial_of_le (Nat.le_refl B)

/-- `lcm(1, ..., B)` is also a canonical `B`-smooth divisor-indicator multiple. -/
theorem lcmUpTo_isSmoothMultiple (B : Nat) : IsSmoothMultiple B (lcmUpTo B) := by
  refine ⟨lcmUpTo_pos B, ?_, ?_⟩
  · intro p hp hpB
    exact dvd_lcmUpTo (by have := hp.1; omega) hpB
  · intro p hp hpL
    exact hp.dvd_factorial_le (Nat.dvd_trans hpL (lcmUpTo_dvd_factorial B))

/-- An integer `m ≥ 1` is `B`-powersmooth if every prime power `q^e ∣ m` satisfies `q^e ≤ B`. -/
def IsPowersmooth (B m : Nat) : Prop :=
  1 ≤ m ∧ ∀ q e : Nat, IsPrime q → q ^ e ∣ m → q ^ e ≤ B

/-- Every `B`-powersmooth integer divides `lcm(1, ..., B)`. -/
theorem IsPowersmooth.dvd_lcmUpTo {B m : Nat} (h : IsPowersmooth B m) : m ∣ lcmUpTo B := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases h with ⟨hm1, hpow⟩
    by_cases hm2 : 2 ≤ m
    · rcases exists_prime_dvd hm2 with ⟨q, hq, hqm⟩
      have hsp := splitPrimePow_spec hq hm1
      dsimp only at hsp
      rcases hsp with ⟨hm_eq, hq_not_r, hr1⟩
      generalize he_eq : (splitPrimePow q m).1 = e at hm_eq
      generalize hr_eq : (splitPrimePow q m).2 = r at hm_eq hq_not_r hr1
      have he1 : 1 ≤ e := by
        apply Classical.byContradiction
        intro h0
        have he0 : e = 0 := by omega
        rw [he0, Nat.pow_zero, Nat.one_mul] at hm_eq
        rw [hm_eq] at hqm
        exact hq_not_r hqm
      have hqe_dvd_m : q ^ e ∣ m := ⟨r, hm_eq⟩
      have hqe_le_B : q ^ e ≤ B := hpow q e hq hqe_dvd_m
      have hqe_ge2 : 2 ≤ q ^ e := by
        have : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right (by have := hq.1; omega) he1
        rw [Nat.pow_one] at this
        have := hq.1; omega
      have hqe_dvd_lcm : q ^ e ∣ lcmUpTo B := NeonLean.dvd_lcmUpTo (by omega) hqe_le_B
      have hr_lt : r < m := by
        calc r = 1 * r := (Nat.one_mul r).symm
          _ < q ^ e * r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = m := hm_eq.symm
      have hr_ps : IsPowersmooth B r :=
        ⟨hr1, fun q' e' hq' hdvd => hpow q' e' hq' (Nat.dvd_trans hdvd ⟨q ^ e, by rw [Nat.mul_comm]; exact hm_eq⟩)⟩
      have hr_dvd_lcm : r ∣ lcmUpTo B := ih r hr_lt hr_ps
      have hcop : Nat.gcd (q ^ e) r = 1 := by
        have hq_cop : Nat.gcd q r = 1 := by
          rcases hq.2 (Nat.gcd q r) (Nat.gcd_dvd_left q r) with h1 | hEq
          · exact h1
          · exfalso
            have := Nat.gcd_dvd_right q r
            rw [hEq] at this
            exact hq_not_r this
        exact coprime_pow_left hq_cop
      rw [hm_eq]
      exact coprime_mul_dvd hcop hqe_dvd_lcm hr_dvd_lcm
    · have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      exact Nat.one_dvd _

/-!
  ## 2. Verified Binary Modular Exponentiation (`powMod`)
-/

/-- Fast binary modular exponentiation `a^e mod N` using `O(bitLen e)` modular multiplications. -/
def powMod (a e N : Nat) : Nat :=
  if _he : e = 0 then
    1 % N
  else
    let half := powMod a (e / 2) N
    let sq := (half * half) % N
    if e % 2 = 0 then sq else (sq * (a % N)) % N
termination_by e
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _he) (by decide)

theorem powMod_eq (a e N : Nat) : powMod a e N = a ^ e % N := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    unfold powMod
    by_cases he0 : e = 0
    · rw [dite_eq_left he0, he0, Nat.pow_zero]
    · rw [dite_eq_right he0]
      dsimp only
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      rw [ih (e / 2) hlt]
      have hsq : (a ^ (e / 2) % N * (a ^ (e / 2) % N)) % N = a ^ (2 * (e / 2)) % N := by
        rw [← Nat.mul_mod, ← Nat.pow_add]
        have : e / 2 + e / 2 = 2 * (e / 2) := by omega
        rw [this]
      rw [hsq]
      by_cases heven : e % 2 = 0
      · rw [ite_eq_left heven]
        have : 2 * (e / 2) = e := by omega
        rw [this]
      · rw [ite_eq_right heven]
        rw [← Nat.mul_mod, ← Nat.pow_succ]
        have : (2 * (e / 2)).succ = e := by omega
        rw [this]

/-!
  ## 3. Pollard's `p - 1` Deterministic RSA Break
-/

/-- Pollard `p - 1` factor extractor: `gcd(a^M mod N - 1, N)`. -/
def pollardPm1Factor (N a M : Nat) : Nat :=
  Nat.gcd (powMod a M N - 1) N

/-- Full RSA key-recovery attack via Pollard's `p - 1` method. -/
def pollardPm1RecoverKey (N e a M : Nat) : Nat × Nat × Nat :=
  let p := pollardPm1Factor N a M
  let q := N / p
  let d := modInv e (rsaPhi p q)
  (p, q, d)

/-- **Pollard's `p - 1` Factoring Theorem**:
    For an RSA modulus `N = p * q`, if `(p - 1) ∣ M`, `gcd(a, N) = 1`, and `a^M % q ≠ 1`,
    then `pollardPm1Factor N a M = p`. -/
theorem pollard_pm1_factors_rsa {N p q a M : Nat}
    (hMod : IsRSAModulus N p q)
    (hDiv : p - 1 ∣ M)
    (hCop : Nat.gcd a N = 1)
    (hNotQ : a ^ M % q ≠ 1) :
    pollardPm1Factor N a M = p := by
  rcases hMod with ⟨hp, hq, hne, rfl⟩
  unfold pollardPm1Factor
  rw [powMod_eq]
  have hp_not_a : ¬ (p ∣ a) := by
    intro hpa
    have hdvd : p ∣ Nat.gcd a (p * q) := Nat.dvd_gcd hpa (Nat.dvd_mul_right p q)
    rw [hCop] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    have := hp.1; omega
  have hpow_p : a ^ M % p = 1 := by
    rcases hDiv with ⟨k, rfl⟩
    rw [Nat.pow_mul]
    exact pow_mod_eq_one_of_pow_eq_one hp.1 (fermat_little hp hp_not_a)
  -- `a^M % (p * q) ≥ 1`, since `a^M % (p * q) = 0` would imply `p ∣ a^M`, contradicting `a^M % p = 1`.
  have hpow_ge1 : 1 ≤ a ^ M % (p * q) := by
    apply Classical.byContradiction
    intro h0
    have hz : a ^ M % (p * q) = 0 := by omega
    have hmod_p : (a ^ M % (p * q)) % p = a ^ M % p :=
      Nat.mod_mod_of_dvd (a ^ M) (Nat.dvd_mul_right p q)
    rw [hz, Nat.zero_mod, hpow_p] at hmod_p
    cases hmod_p
  -- Therefore `p ∣ (a^M % (p * q) - 1)`.
  have hp_dvd_sub : p ∣ (a ^ M % (p * q) - 1) := by
    have hmod_p : (a ^ M % (p * q)) % p = 1 % p := by
      rw [Nat.mod_mod_of_dvd (a ^ M) (Nat.dvd_mul_right p q), hpow_p,
          Nat.mod_eq_of_lt (by have := hp.1; omega)]
    exact Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hpow_ge1).mp hmod_p)
  -- Meanwhile `¬ (q ∣ (a^M % (p * q) - 1))`, since `(a^M % (p * q)) % q = a^M % q ≠ 1`.
  have hq_not_dvd_sub : ¬ (q ∣ (a ^ M % (p * q) - 1)) := by
    intro hqd
    have hmod_q : (a ^ M % (p * q)) % q = 1 % q :=
      (mod_eq_mod_iff_sub_mod_eq_zero hpow_ge1).mpr (Nat.mod_eq_zero_of_dvd hqd)
    rw [Nat.mod_mod_of_dvd (a ^ M) (Nat.dvd_mul_left q p),
        Nat.mod_eq_of_lt (a := 1) (by have := hq.1; omega)] at hmod_q
    exact hNotQ hmod_q
  -- Hence `gcd(a^M % (p * q) - 1, p * q) = p`.
  have hp_dvd_g : p ∣ Nat.gcd (a ^ M % (p * q) - 1) (p * q) :=
    Nat.dvd_gcd hp_dvd_sub (Nat.dvd_mul_right p q)
  have hg_dvd_pq : Nat.gcd (a ^ M % (p * q) - 1) (p * q) ∣ p * q :=
    Nat.gcd_dvd_right _ _
  rcases hp_dvd_g with ⟨k, hk⟩
  have hk_dvd_q : k ∣ q := by
    rcases hg_dvd_pq with ⟨m, hm⟩
    rw [hk, Nat.mul_assoc] at hm
    exact ⟨m, Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hm⟩
  rcases hq.2 k hk_dvd_q with hk1 | hkq
  · rw [hk1, Nat.mul_one] at hk
    exact hk
  · exfalso
    rw [hkq] at hk
    have hq_dvd_g : q ∣ Nat.gcd (a ^ M % (p * q) - 1) (p * q) :=
      ⟨p, by rw [hk, Nat.mul_comm]⟩
    exact hq_not_dvd_sub (Nat.dvd_trans hq_dvd_g (Nat.gcd_dvd_left _ _))

/-- **Pollard `p - 1` Full RSA Key-Break Theorem**:
    Recovers `(p, q, d)` and decrypts every message `m < N` deterministically. -/
theorem pollard_pm1_breaks_rsa {N p q e a M : Nat}
    (hKey : ValidRSAKey N p q e)
    (hDiv : p - 1 ∣ M)
    (hCop : Nat.gcd a N = 1)
    (hNotQ : a ^ M % q ≠ 1) :
    let res := pollardPm1RecoverKey N e a M
    res.1 = p ∧ res.2.1 = q ∧
    res.2.2 < rsaPhi p q ∧
    (e * res.2.2) % rsaPhi p q = 1 ∧
    (∀ m, m < N → ((m ^ e % N) ^ res.2.2) % N = m) := by
  rcases hKey with ⟨hMod, _, he_cop⟩
  have hp_eq : pollardPm1Factor N a M = p :=
    pollard_pm1_factors_rsa hMod hDiv hCop hNotQ
  rcases hMod with ⟨hp, hq, hne, rfl⟩
  unfold pollardPm1RecoverKey
  dsimp only
  rw [hp_eq]
  have hq_eq : p * q / p = q := Nat.mul_div_cancel_left q (by have := hp.1; omega)
  rw [hq_eq]
  have hphi_ge2 : 2 ≤ rsaPhi p q := by
    unfold rsaPhi
    have hp1 := hp.1; have hq1 := hq.1
    have hmax : 3 ≤ p ∨ 3 ≤ q := by omega
    rcases hmax with hp3 | hq3
    · calc 2 = 2 * 1 := by omega
        _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    · calc 2 = 1 * 2 := by omega
        _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hinv := modInv_spec (by omega : 0 < rsaPhi p q) he_cop
  have hed1 : (e * modInv e (rsaPhi p q)) % rsaPhi p q = 1 := by
    rw [hinv.2, Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, rfl, hinv.1, hed1, ?_⟩
  intro m hm
  exact rsa_decrypt_correct ⟨hp, hq, hne, rfl⟩ hed1 hm

/-- **Powersmooth RSA Weak-Key Corollary**:
    Whenever `p - 1` is `B`-powersmooth and `a^(lcm(1..B)) % q ≠ 1`,
    Pollard's `p - 1` attack with `M = lcmUpTo B` deterministically breaks RSA. -/
theorem pollard_pm1_powersmooth_breaks_rsa {N p q e a B : Nat}
    (hKey : ValidRSAKey N p q e)
    (hSmooth : IsPowersmooth B (p - 1))
    (hCop : Nat.gcd a N = 1)
    (hNotQ : a ^ (lcmUpTo B) % q ≠ 1) :
    let res := pollardPm1RecoverKey N e a (lcmUpTo B)
    res.1 = p ∧ res.2.1 = q ∧
    (∀ m, m < N → ((m ^ e % N) ^ res.2.2) % N = m) := by
  have h := pollard_pm1_breaks_rsa hKey hSmooth.dvd_lcmUpTo hCop hNotQ
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

/-!
  ## 4. Fermat's Close-Prime Deterministic RSA Break
-/

/-- Ceiling integer square root `⌈√N⌉`. -/
def ceilSqrt (N : Nat) : Nat :=
  let r := Nat.sqrt N
  if r * r = N then r else r + 1

theorem le_ceilSqrt_sq (N : Nat) : N ≤ ceilSqrt N * ceilSqrt N := by
  unfold ceilSqrt
  dsimp only
  by_cases hsq : Nat.sqrt N * Nat.sqrt N = N
  · rw [ite_eq_left hsq, hsq]
    exact Nat.le_refl N
  · rw [ite_eq_right hsq]
    have h := Nat.lt_succ_sqrt N
    simp only [Nat.succ_eq_add_one] at h
    omega

theorem sqrt_le_ceilSqrt (N : Nat) : Nat.sqrt N ≤ ceilSqrt N := by
  unfold ceilSqrt
  dsimp only
  split <;> omega

theorem ceilSqrt_le_of_le_sq {N s : Nat} (h : N ≤ s * s) : ceilSqrt N ≤ s := by
  unfold ceilSqrt
  dsimp only
  by_cases hsq : Nat.sqrt N * Nat.sqrt N = N
  · rw [ite_eq_left hsq]
    apply Classical.byContradiction
    intro hgt
    have : s + 1 ≤ Nat.sqrt N := by omega
    have hmul : (s + 1) * (s + 1) ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul this this
    have hlt : s * s < (s + 1) * (s + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  · rw [ite_eq_right hsq]
    have hle := Nat.sqrt_le N
    apply Classical.byContradiction
    intro hgt
    have hs_le : s ≤ Nat.sqrt N := by omega
    have hmul : s * s ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hs_le hs_le
    omega

/-- **Exact Fermat Step Bound**:
    For any odd primes `p < q` with `N = p * q`, let `s = (p + q) / 2` and `t = (q - p) / 2`.
    Then `s^2 = N + t^2`, `ceilSqrt N ≤ s`, and
      `s - ceilSqrt N ≤ (q - p)^2 / (8 * Nat.sqrt N)`. -/
theorem fermat_steps_exact_bound {N p q : Nat}
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hpq : p < q) (hN : N = p * q) :
    let s := (p + q) / 2
    let t := (q - p) / 2
    p = s - t ∧ q = s + t ∧ s * s = N + t * t ∧
    ceilSqrt N ≤ s ∧
    s - ceilSqrt N ≤ (q - p) * (q - p) / (8 * Nat.sqrt N) := by
  dsimp only
  let s := (p + q) / 2
  let t := (q - p) / 2
  have hs2 : 2 * s = p + q := by omega
  have ht2 : 2 * t = q - p := by omega
  have hp_eq : p = s - t := by omega
  have hq_eq : q = s + t := by omega
  have hts : t ≤ s := by omega
  have hsq_id : s * s = N + t * t := by
    have h1 : (s - t) * (s + t) + t * t = s * s := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : t * s = s * t := Nat.mul_comm t s
      have hle1 : t * s ≤ s * s := Nat.mul_le_mul_right s hts
      have hle2 : t * t ≤ s * t := Nat.mul_le_mul_right t hts
      omega
    rw [hN, hp_eq, hq_eq]
    omega
  have hceil_le : ceilSqrt N ≤ s := ceilSqrt_le_of_le_sq (by omega)
  have hN_pos : 1 ≤ N := by
    rw [hN]
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    calc 1 = 1 * 1 := by omega
      _ ≤ p * q := Nat.mul_le_mul hp1 hq1
  have hsqrt_pos : 1 ≤ Nat.sqrt N := by
    apply Classical.byContradiction
    intro h0
    have hz : Nat.sqrt N = 0 := by omega
    have hlt := Nat.lt_succ_sqrt N
    rw [hz] at hlt
    simp at hlt
    omega
  -- Prove `8 * Nat.sqrt N * (s - ceilSqrt N) ≤ (q - p) * (q - p)`.
  have hbound_mul : (s - ceilSqrt N) * (8 * Nat.sqrt N) ≤ (q - p) * (q - p) := by
    have hdiff_sq : (s - ceilSqrt N) * (s + ceilSqrt N) = s * s - ceilSqrt N * ceilSqrt N := by
      have h1 : (s - ceilSqrt N) * (s + ceilSqrt N) + ceilSqrt N * ceilSqrt N = s * s := by
        rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
        have hcomm : ceilSqrt N * s = s * ceilSqrt N := Nat.mul_comm _ _
        have hle1 : ceilSqrt N * s ≤ s * s := Nat.mul_le_mul_right s hceil_le
        have hle2 : ceilSqrt N * ceilSqrt N ≤ s * ceilSqrt N := Nat.mul_le_mul_right (ceilSqrt N) hceil_le
        omega
      omega
    have hle_t2 : (s - ceilSqrt N) * (s + ceilSqrt N) ≤ t * t := by
      have := le_ceilSqrt_sq N
      omega
    have hsum_ge : 2 * Nat.sqrt N ≤ s + ceilSqrt N := by
      have := sqrt_le_ceilSqrt N
      omega
    have h2 : (s - ceilSqrt N) * (2 * Nat.sqrt N) ≤ t * t :=
      Nat.le_trans (Nat.mul_le_mul_left (s - ceilSqrt N) hsum_ge) hle_t2
    have h4t : 4 * (t * t) = (q - p) * (q - p) := by
      have h1 : 4 * (t * t) = (2 * t) * (2 * t) := by
        rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_assoc 2 2 (t * t),
            ← Nat.mul_assoc 2 t t, Nat.mul_comm 2 t, Nat.mul_assoc t 2 t,
            ← Nat.mul_assoc 2 t (2 * t), Nat.mul_comm t 2]
      rw [h1, ht2]
    have h8 : (s - ceilSqrt N) * (8 * Nat.sqrt N) = 4 * ((s - ceilSqrt N) * (2 * Nat.sqrt N)) := by
      have h82 : 8 * Nat.sqrt N = 4 * (2 * Nat.sqrt N) := by omega
      rw [h82, Nat.mul_left_comm]
    rw [h8, ← h4t]
    exact Nat.mul_le_mul_left 4 h2
  have hdiv_le : s - ceilSqrt N ≤ (q - p) * (q - p) / (8 * Nat.sqrt N) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 8 * Nat.sqrt N)).mpr hbound_mul
  exact ⟨hp_eq, hq_eq, hsq_id, hceil_le, hdiv_le⟩

/-- Deterministic Fermat factoring loop starting at `cur` for up to `fuel` increments. -/
def fermatSearch (N cur : Nat) : Nat → Option (Nat × Nat)
  | 0 =>
    let diff := cur * cur - N
    let r := Nat.sqrt diff
    if N ≤ cur * cur ∧ r * r = diff then some (cur - r, cur + r) else none
  | fuel + 1 =>
    let diff := cur * cur - N
    let r := Nat.sqrt diff
    if N ≤ cur * cur ∧ r * r = diff then some (cur - r, cur + r)
    else fermatSearch N (cur + 1) fuel

/-- Deterministic Fermat factoring entry point with step budget `maxSteps`. -/
def fermatFactor (N maxSteps : Nat) : Option (Nat × Nat) :=
  fermatSearch N (ceilSqrt N) maxSteps

/-- Soundness of `fermatSearch`: any returned pair `(a, b)` satisfies `a * b = N`. -/
theorem fermatSearch_sound {N cur fuel a b : Nat}
    (h : fermatSearch N cur fuel = some (a, b)) :
    a * b = N ∧ a ≤ b := by
  induction fuel generalizing cur with
  | zero =>
    unfold fermatSearch at h
    dsimp only at h
    split at h
    · rename_i hcond
      injection h with hpair
      injection hpair with ha hb
      subst ha; subst hb
      have hle : Nat.sqrt (cur * cur - N) ≤ cur := by
        apply Classical.byContradiction
        intro hgt
        have : cur + 1 ≤ Nat.sqrt (cur * cur - N) := by omega
        have hmul : (cur + 1) * (cur + 1) ≤ Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) :=
          Nat.mul_le_mul this this
        have hlt : cur * cur < (cur + 1) * (cur + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        omega
      have hprod : (cur - Nat.sqrt (cur * cur - N)) * (cur + Nat.sqrt (cur * cur - N)) +
                   Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) = cur * cur := by
        rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
        have hcomm : Nat.sqrt (cur * cur - N) * cur = cur * Nat.sqrt (cur * cur - N) := Nat.mul_comm _ _
        have hle1 : Nat.sqrt (cur * cur - N) * cur ≤ cur * cur := Nat.mul_le_mul_right cur hle
        have hle2 : Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) ≤ cur * Nat.sqrt (cur * cur - N) :=
          Nat.mul_le_mul_right _ hle
        omega
      refine ⟨by omega, by omega⟩
    · cases h
  | succ fuel ih =>
    unfold fermatSearch at h
    dsimp only at h
    split at h
    · rename_i hcond
      injection h with hpair
      injection hpair with ha hb
      subst ha; subst hb
      have hle : Nat.sqrt (cur * cur - N) ≤ cur := by
        apply Classical.byContradiction
        intro hgt
        have : cur + 1 ≤ Nat.sqrt (cur * cur - N) := by omega
        have hmul : (cur + 1) * (cur + 1) ≤ Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) :=
          Nat.mul_le_mul this this
        have hlt : cur * cur < (cur + 1) * (cur + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        omega
      have hprod : (cur - Nat.sqrt (cur * cur - N)) * (cur + Nat.sqrt (cur * cur - N)) +
                   Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) = cur * cur := by
        rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
        have hcomm : Nat.sqrt (cur * cur - N) * cur = cur * Nat.sqrt (cur * cur - N) := Nat.mul_comm _ _
        have hle1 : Nat.sqrt (cur * cur - N) * cur ≤ cur * cur := Nat.mul_le_mul_right cur hle
        have hle2 : Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) ≤ cur * Nat.sqrt (cur * cur - N) :=
          Nat.mul_le_mul_right _ hle
        omega
      refine ⟨by omega, by omega⟩
    · exact ih h

/-- Completeness of `fermatSearch`: if there exists a target `s ≥ cur` within `fuel` steps
    where `s^2 - N` is a perfect square, then `fermatSearch` succeeds (returning `some (a, b)`
    with `cur ≤ (a + b) / 2` and `a * b = N`). -/
theorem fermatSearch_terminates_some {N cur fuel s t : Nat}
    (hle : cur ≤ s) (hfuel : s - cur ≤ fuel) (hsq : s * s = N + t * t) :
    ∃ a b, fermatSearch N cur fuel = some (a, b) ∧ a * b = N ∧ a ≤ b ∧ (a + b) / 2 ≤ s := by
  induction fuel generalizing cur with
  | zero =>
    have hEq : cur = s := by omega
    subst hEq
    have hdiff : cur * cur - N = t * t := by omega
    have hr : Nat.sqrt (cur * cur - N) = t := by
      rw [hdiff]
      -- `Nat.sqrt (t * t) = t`
      have h1 : t * t ≤ t * t := Nat.le_refl _
      have h2 := le_sqrt_of_mul_le h1
      have h3 := Nat.sqrt_le (t * t)
      apply Classical.byContradiction
      intro hne
      have : t + 1 ≤ Nat.sqrt (t * t) := by omega
      have hmul : (t + 1) * (t + 1) ≤ Nat.sqrt (t * t) * Nat.sqrt (t * t) := Nat.mul_le_mul this this
      have hlt : t * t < (t + 1) * (t + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    have hcond : N ≤ cur * cur ∧ Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) = cur * cur - N := by
      rw [hr, hdiff]; exact ⟨by omega, rfl⟩
    have hts : t ≤ cur := by
      apply Classical.byContradiction
      intro hgt
      have : cur + 1 ≤ t := by omega
      have hmul : (cur + 1) * (cur + 1) ≤ t * t := Nat.mul_le_mul this this
      have hlt : cur * cur < (cur + 1) * (cur + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    refine ⟨cur - t, cur + t, ?_, ?_, by omega, by omega⟩
    · unfold fermatSearch; dsimp only; rw [ite_eq_left hcond, hr]
    · have hprod : (cur - t) * (cur + t) + t * t = cur * cur := by
        rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
        have hcomm : t * cur = cur * t := Nat.mul_comm _ _
        have hle1 : t * cur ≤ cur * cur := Nat.mul_le_mul_right cur hts
        have hle2 : t * t ≤ cur * t := Nat.mul_le_mul_right t hts
        omega
      omega
  | succ fuel ih =>
    unfold fermatSearch
    dsimp only
    by_cases hcond : N ≤ cur * cur ∧ Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) = cur * cur - N
    · rw [ite_eq_left hcond]
      have hsound := fermatSearch_sound (N := N) (cur := cur) (fuel := 0) (by
        unfold fermatSearch; dsimp only; rw [ite_eq_left hcond])
      refine ⟨cur - Nat.sqrt (cur * cur - N), cur + Nat.sqrt (cur * cur - N), rfl, hsound.1, hsound.2, ?_⟩
      have hle_cur : Nat.sqrt (cur * cur - N) ≤ cur := by
        apply Classical.byContradiction
        intro hgt
        have : cur + 1 ≤ Nat.sqrt (cur * cur - N) := by omega
        have hmul : (cur + 1) * (cur + 1) ≤ Nat.sqrt (cur * cur - N) * Nat.sqrt (cur * cur - N) :=
          Nat.mul_le_mul this this
        have hlt : cur * cur < (cur + 1) * (cur + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        omega
      omega
    · rw [ite_eq_right hcond]
      have hne : cur ≠ s := by
        intro hEq
        subst hEq
        have hdiff : cur * cur - N = t * t := by omega
        have hr : Nat.sqrt (cur * cur - N) = t := by
          rw [hdiff]
          have h2 := le_sqrt_of_mul_le (Nat.le_refl (t * t))
          have h3 := Nat.sqrt_le (t * t)
          apply Classical.byContradiction
          intro hne'
          have : t + 1 ≤ Nat.sqrt (t * t) := by omega
          have hmul : (t + 1) * (t + 1) ≤ Nat.sqrt (t * t) * Nat.sqrt (t * t) := Nat.mul_le_mul this this
          have hlt : t * t < (t + 1) * (t + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          omega
        exact hcond ⟨by omega, by rw [hr, hdiff]⟩
      exact ih (by omega) (by omega)

/-- **Fermat Close-Prime RSA Break Theorem**:
    For any valid RSA key `(N, p, q, e)` with odd primes `p < q`, running
    `fermatFactor N ((q - p)^2 / (8 * Nat.sqrt N))` deterministically returns `some (p, q)`
    (exact factor recovery, never returning the trivial factorization `(1, N)`!)
    and recovers the full RSA private exponent `d` decrypting every message `m < N`. -/
theorem fermatFactor_breaks_rsa {N p q e : Nat}
    (hKey : ValidRSAKey N p q e)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hpq : p < q) :
    let steps := (q - p) * (q - p) / (8 * Nat.sqrt N)
    fermatFactor N steps = some (p, q) ∧
    (let d := modInv e (rsaPhi p q)
     d < rsaPhi p q ∧ (e * d) % rsaPhi p q = 1 ∧
     ∀ m, m < N → ((m ^ e % N) ^ d) % N = m) := by
  rcases hKey with ⟨⟨hp, hq, hne, rfl⟩, _, he_cop⟩
  have hfb := fermat_steps_exact_bound hp_odd hq_odd hpq rfl
  dsimp only at hfb
  rcases hfb with ⟨hp_eq, hq_eq, hsq_id, hceil_le, hsteps_le⟩
  let steps := (q - p) * (q - p) / (8 * Nat.sqrt (p * q))
  have hterm := fermatSearch_terminates_some hceil_le hsteps_le hsq_id
  rcases hterm with ⟨a, b, hsome, hab_eq, hab_le, havg_le⟩
  -- Because `N = p * q` is a semiprime with `a * b = p * q` and `a ≤ b`,
  -- the ONLY possibilities are `(1, p * q)` or `(p, q)`.
  -- And `(1 + p * q) / 2 > (p + q) / 2` because `p ≥ 3, q ≥ 5`, ruling out `(1, p * q)`!
  have ha_pos : 0 < a := by
    apply Classical.byContradiction
    intro h0
    have : a = 0 := by omega
    subst this; simp at hab_eq
    have := hp.1; have := hq.1
    have : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.1 hq.1
    omega
  have hab_pq : a = p ∧ b = q := by
    have ha_dvd : a ∣ p * q := ⟨b, hab_eq.symm⟩
    have hp_dvd_ab : p ∣ a * b := hab_eq.symm ▸ Nat.dvd_mul_right p q
    have hq_dvd_ab : q ∣ a * b := hab_eq.symm ▸ Nat.dvd_mul_left q p
    rcases hp.dvd_mul hp_dvd_ab with hpa | hpb
    · rcases hq.dvd_mul hq_dvd_ab with hqa | hqb
      · -- Both `p ∣ a` and `q ∣ a` -> `p * q ∣ a`, so `a = p * q, b = 1`, contradicting `a ≤ b`.
        have hpq_a : p * q ∣ a := coprime_mul_dvd (hp.coprime_of_ne hq hne) hpa hqa
        have ha_ge : p * q ≤ a := Nat.le_of_dvd ha_pos hpq_a
        have hpq_ge4 : 4 ≤ p * q := Nat.mul_le_mul hp.1 hq.1
        have ha_le : a ≤ p * q := Nat.le_of_dvd (by omega) ha_dvd
        have ha_eq : a = p * q := by omega
        have hb1 : b = 1 := by
          have : a * b = a * 1 := by rw [Nat.mul_one, hab_eq, ha_eq]
          exact Nat.eq_of_mul_eq_mul_left ha_pos this
        omega
      · -- `p ∣ a` and `q ∣ b` -> since `a * b = p * q`, `a = p` and `b = q`!
        rcases hpa with ⟨k1, rfl⟩
        rcases hqb with ⟨k2, rfl⟩
        have h1 : p * q * (k1 * k2) = p * q * 1 := by
          calc p * q * (k1 * k2) = (p * k1) * (q * k2) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
            _ = p * q * 1 := by rw [hab_eq, Nat.mul_one]
        have hpq_pos : 0 < p * q := Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)
        have hk12 : k1 * k2 = 1 := Nat.eq_of_mul_eq_mul_left hpq_pos h1
        have hk1 : k1 = 1 := Nat.eq_one_of_mul_eq_one_right hk12
        have hk2 : k2 = 1 := Nat.eq_one_of_mul_eq_one_left hk12
        simp [hk1, hk2]
    · rcases hq.dvd_mul hq_dvd_ab with hqa | hqb
      · -- `q ∣ a` and `p ∣ b` -> `a = q` and `b = p`, contradicting `a ≤ b` and `p < q`!
        rcases hqa with ⟨k1, rfl⟩
        rcases hpb with ⟨k2, rfl⟩
        have h1 : p * q * (k1 * k2) = p * q * 1 := by
          calc p * q * (k1 * k2) = (q * k1) * (p * k2) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
            _ = p * q * 1 := by rw [hab_eq, Nat.mul_one]
        have hpq_pos : 0 < p * q := Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)
        have hk12 : k1 * k2 = 1 := Nat.eq_of_mul_eq_mul_left hpq_pos h1
        have hk1 : k1 = 1 := Nat.eq_one_of_mul_eq_one_right hk12
        have hk2 : k2 = 1 := Nat.eq_one_of_mul_eq_one_left hk12
        simp [hk1, hk2] at hab_le
        omega
      · -- Both `p ∣ b` and `q ∣ b` -> `b = p * q` and `a = 1`, contradicting `(a + b) / 2 ≤ (p + q) / 2`!
        have hpq_b : p * q ∣ b := coprime_mul_dvd (hp.coprime_of_ne hq hne) hpb hqb
        have hpq_ge4 : 4 ≤ p * q := Nat.mul_le_mul hp.1 hq.1
        have hb_pos : 0 < b := by
          apply Classical.byContradiction
          intro h0
          have hb0 : b = 0 := by omega
          rw [hb0, Nat.mul_zero] at hab_eq
          omega
        have hb_ge : p * q ≤ b := Nat.le_of_dvd hb_pos hpq_b
        have hb_le : b ≤ p * q := Nat.le_of_dvd (by omega) ⟨a, by rw [Nat.mul_comm b a]; exact hab_eq.symm⟩
        have hb_eq : b = p * q := by omega
        have ha_eq : a = 1 := by
          rw [hb_eq] at hab_eq
          have hpq_pos : 0 < p * q := by omega
          have : a * (p * q) = 1 * (p * q) := by rw [Nat.one_mul]; exact hab_eq
          exact Nat.eq_of_mul_eq_mul_right hpq_pos this
        rw [ha_eq, hb_eq] at havg_le
        have hp3 : 3 ≤ p := by have := hp.1; omega
        have hq5 : 5 ≤ q := by omega
        have hstrict : p + q + 2 ≤ 1 + p * q := by
          have : (p - 1) * (q - 1) ≥ 2 * 4 := Nat.mul_le_mul (by omega) (by omega)
          have hexp : (p - 1) * (q - 1) + p + q = p * q + 1 := by
            have h1 : p * q = ((p - 1) + 1) * ((q - 1) + 1) := by
              rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
            rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            omega
          omega
        omega
  rcases hab_pq with ⟨ha_p, hb_q⟩
  subst a; subst b
  have hphi_ge2 : 2 ≤ rsaPhi p q := by
    unfold rsaPhi
    have hp1 := hp.1; have hq1 := hq.1
    calc 2 = 1 * 2 := by omega
      _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hinv := modInv_spec (by omega : 0 < rsaPhi p q) he_cop
  have hed1 : (e * modInv e (rsaPhi p q)) % rsaPhi p q = 1 := by
    rw [hinv.2, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hsome, hinv.1, hed1, ?_⟩
  intro m hm
  exact rsa_decrypt_correct ⟨hp, hq, hne, rfl⟩ hed1 hm

end NeonLean
