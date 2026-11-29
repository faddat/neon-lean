/-
  NeonLean/WilliamsAttack.lean

  Direction A — Stage 5: Williams' `p + 1` Lucas-Sequence Deterministic RSA Break
  (Zero-Oracle, Unconditional Proof in Pure Lean 4).

  When a prime factor `p` of an RSA modulus `N = p * q` is chosen as a "safe prime"
  (`p - 1 = 2 * r` with `r` large prime), Pollard's `p - 1` attack fails because
  `F_p^×` has large prime order. Williams (1982) observed that arithmetic in the
  norm-1 torus of the quadratic extension `F_{p^2}^×` has order `p + 1` instead of `p - 1`,
  and can be evaluated modulo `N` without knowing `p` via the Lucas sequence `V_k(P)`.

  Contents:
  1. Lucas sequence `lucasV P k` over `Int`, fundamental addition law `lucasV_add`,
     binary doubling formulas, and verified `O(bitLen k)` binary ladder `lucasVMod`.
  2. Euler's Criterion for quadratic non-residues (`euler_criterion_nonresidue`) proved
     from Gauss's Primitive Root Theorem (`exists_primitive_root` in `Pratt.lean`).
  3. Quadratic ring `QuadInt D` (`a + b √D` over `Int`), binomial expansion,
     Frobenius-conjugation theorem (`quadInt_frobenius_nqr`), and Lucas periodicity
     `lucasV_mul_succ_mod_prime`: if `(p + 1) ∣ M` and `P^2 - 4` is a quadratic
     non-residue mod odd prime `p`, then `V_M(P) ≡ 2 (mod p)`.
  4. Williams' `p + 1` factoring and full deterministic RSA key-recovery theorems:
     `williams_pp1_factors_rsa`, `williams_pp1_breaks_rsa`, and
     `williams_pp1_powersmooth_breaks_rsa` (using `lcmUpTo B` when `p + 1` is `B`-powersmooth).
-/

import NeonLean.Encoding
import NeonLean.Div
import NeonLean.Crypto
import NeonLean.Pratt
import NeonLean.WeakKeys

namespace NeonLean

/-!
  ## 1. Integer Modular Helpers
-/

theorem int_emod_emod_of_dvd {a m n : Int} (h : m ∣ n) : (a % n) % m = a % m := by
  rcases h with ⟨k, rfl⟩
  have hdiv : a = m * (k * (a / (m * k))) + a % (m * k) := by
    have h1 := Int.mul_ediv_add_emod a (m * k)
    rw [Int.mul_assoc] at h1
    omega
  conv => rhs; rw [hdiv]
  rw [Int.mul_add_emod_self_left]

theorem int_pow_emod (a : Int) (n : Nat) (m : Int) :
    (a ^ n) % m = ((a % m) ^ n) % m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, Int.mul_emod ((a % m) ^ k) (a % m) m,
        Int.emod_emod]

theorem int_fermat_little_pow {p : Nat} (hp : IsPrime p) (a : Int) :
    (a ^ p) % (p : Int) = a % (p : Int) := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  let r := (a % (p : Int)).toNat
  have hr_nonneg : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hr_lt : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a hp_pos
  have hr_cast : (r : Int) = a % (p : Int) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt_nat : r < p := by omega
  rw [int_pow_emod, ← hr_cast]
  have hnat : ((r : Int) ^ p) % (p : Int) = ((r ^ p % p : Nat) : Int) := by
    rw [← Int.natCast_pow, Int.natCast_emod]
  rw [hnat, fermat_little_pow hp r, Nat.mod_eq_of_lt hr_lt_nat, hr_cast]

theorem int_dvd_of_emod_eq_zero {a m : Int} (h : a % m = 0) : m ∣ a := by
  refine ⟨a / m, ?_⟩
  have h1 := Int.mul_ediv_add_emod a m
  omega

theorem int_emod_eq_zero_of_dvd {a m : Int} (h : m ∣ a) : a % m = 0 := by
  rcases h with ⟨k, rfl⟩
  exact Int.mul_emod_right m k

theorem nat_dvd_of_int_dvd {p n : Nat} (h : (p : Int) ∣ (n : Int)) : p ∣ n := by
  rcases h with ⟨k, hk⟩
  by_cases hp0 : p = 0
  · subst hp0
    simp at hk
    exact ⟨0, by omega⟩
  · have hk_nonneg : 0 ≤ k := by
      apply Classical.byContradiction
      intro hneg
      have hk_le : k ≤ -1 := by omega
      have hmul : (p : Int) * k ≤ (p : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hk_le (by omega)
      omega
    refine ⟨k.toNat, ?_⟩
    have hk_eq : (k.toNat : Int) = k := Int.toNat_of_nonneg hk_nonneg
    have hcast : (n : Int) = ((p * k.toNat : Nat) : Int) := by
      rw [Int.natCast_mul, hk_eq, hk]
    exact Int.ofNat.inj hcast

theorem int_neg_one_pow_odd (t : Nat) : (-1 : Int) ^ (2 * t + 1) = -1 := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, Int.pow_succ, Int.pow_succ, ih]
    omega

/-!
  ## 2. Lucas Sequence `V_k(P)` and Verified Binary Modular Ladder (`lucasVMod`)
-/

/-- Lucas sequence of the second kind `V_k(P, 1)`:
    `V_0 = 2`, `V_1 = P`, `V_{k+2} = P * V_{k+1} - V_k`. -/
def lucasV (P : Int) : Nat → Int
  | 0 => 2
  | 1 => P
  | k + 2 => P * lucasV P (k + 1) - lucasV P k

/-- Fundamental Lucas addition law: for all `n ≤ m`,
    `V_{m + n}(P) + V_{m - n}(P) = V_m(P) * V_n(P)`. -/
theorem lucasV_add (P : Int) :
    ∀ n m : Nat, n ≤ m →
      lucasV P (m + n) + lucasV P (m - n) = lucasV P m * lucasV P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hnm
    cases n with
    | zero =>
      simp [lucasV]
      omega
    | succ n' =>
      cases n' with
      | zero =>
        -- `n = 1`, `m ≥ 1`: `V_{m+1} + V_{m-1} = P * V_m`.
        cases m with
        | zero => omega
        | succ m' =>
          have hstep : lucasV P (m' + 2) = P * lucasV P (m' + 1) - lucasV P m' := rfl
          have h1 : m' + 1 + 1 = m' + 2 := by omega
          have h2 : m' + 1 - 1 = m' := by omega
          rw [h1, h2, hstep, lucasV, Int.mul_comm (lucasV P (m' + 1)) P]
          omega
      | succ k =>
        -- `n = k + 2 ≤ m`.
        have hih1 := ih (k + 1) (by omega) m (by omega)
        have hih0 := ih k (by omega) m (by omega)
        have hm_hi : m + (k + 2) = (m + k) + 2 := by omega
        have hm_lo : m - k = (m - (k + 2)) + 2 := by omega
        have hstep_hi : lucasV P (m + (k + 2)) =
            P * lucasV P (m + (k + 1)) - lucasV P (m + k) := by
          rw [hm_hi]
          rfl
        have hstep_lo : lucasV P (m - k) =
            P * lucasV P (m - (k + 1)) - lucasV P (m - (k + 2)) := by
          have hmid : (m - (k + 2)) + 1 = m - (k + 1) := by omega
          conv => lhs; rw [hm_lo]
          change P * lucasV P ((m - (k + 2)) + 1) - lucasV P (m - (k + 2)) = _
          rw [hmid]
        have hstep_n : lucasV P (k + 2) = P * lucasV P (k + 1) - lucasV P k := rfl
        rw [hstep_hi, hstep_n, Int.mul_sub]
        have hadd_p : P * (lucasV P (m + (k + 1)) + lucasV P (m - (k + 1))) =
            P * (lucasV P m * lucasV P (k + 1)) := by
          rw [hih1]
        rw [Int.mul_add] at hadd_p
        have hcomm : lucasV P m * (P * lucasV P (k + 1)) =
            P * (lucasV P m * lucasV P (k + 1)) := by
          rw [← Int.mul_assoc, Int.mul_comm (lucasV P m) P, Int.mul_assoc]
        have hk2 : k + 1 + 1 = k + 2 := rfl
        rw [hcomm, hk2]
        omega

/-- Lucas doubling identity: `V_{2m}(P) = V_m(P)^2 - 2`. -/
theorem lucasV_two_mul (P : Int) (m : Nat) :
    lucasV P (2 * m) = lucasV P m * lucasV P m - 2 := by
  have h := lucasV_add P m m (Nat.le_refl m)
  have h1 : m + m = 2 * m := by omega
  have h2 : m - m = 0 := by omega
  rw [h1, h2, lucasV] at h
  omega

/-- Lucas odd-step doubling identity: `V_{2m+1}(P) = V_m(P) * V_{m+1}(P) - P`. -/
theorem lucasV_two_mul_add_one (P : Int) (m : Nat) :
    lucasV P (2 * m + 1) = lucasV P m * lucasV P (m + 1) - P := by
  have h := lucasV_add P m (m + 1) (by omega)
  have h1 : (m + 1) + m = 2 * m + 1 := by omega
  have h2 : (m + 1) - m = 1 := by omega
  rw [h1, h2, lucasV, Int.mul_comm (lucasV P (m + 1)) (lucasV P m)] at h
  omega

/-- Montgomery's binary Lucas ladder returning `(V_k(P) mod N, V_{k+1}(P) mod N)`
    using `O(bitLen k)` modular multiplications. -/
def lucasVModPair (P k N : Nat) : Nat × Nat :=
  if _hk : k = 0 then
    (2 % N, P % N)
  else
    let half := lucasVModPair P (k / 2) N
    let v0 := half.1
    let v1 := half.2
    let v2m := ((v0 : Int) * (v0 : Int) - 2) % (N : Int)
    let v2m1 := ((v0 : Int) * (v1 : Int) - (P : Int)) % (N : Int)
    let v2m2 := ((v1 : Int) * (v1 : Int) - 2) % (N : Int)
    if k % 2 = 0 then
      (v2m.toNat, v2m1.toNat)
    else
      (v2m1.toNat, v2m2.toNat)
termination_by k
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _hk) (by decide)

/-- Fast deterministic modular Lucas evaluator `V_k(P) mod N`. -/
def lucasVMod (P k N : Nat) : Nat := (lucasVModPair P k N).1

theorem lucasVModPair_spec (P k N : Nat) (hN : 0 < N) :
    ((lucasVModPair P k N).1 : Int) = lucasV (P : Int) k % (N : Int) ∧
    ((lucasVModPair P k N).2 : Int) = lucasV (P : Int) (k + 1) % (N : Int) := by
  have hN_ne : (N : Int) ≠ 0 := by omega
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold lucasVModPair
    by_cases hk0 : k = 0
    · rw [dite_eq_left hk0, hk0]
      simp [lucasV, Int.natCast_emod]
    · rw [dite_eq_right hk0]
      dsimp only
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      rcases ih (k / 2) hlt with ⟨h0, h1⟩
      have hv2m : (((((lucasVModPair P (k / 2) N).1 : Int) * ((lucasVModPair P (k / 2) N).1 : Int) - 2) %
          (N : Int)).toNat : Int) = lucasV (P : Int) (2 * (k / 2)) % (N : Int) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN_ne), lucasV_two_mul]
        rw [h0, Int.sub_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]
      have hv2m1 : (((((lucasVModPair P (k / 2) N).1 : Int) * ((lucasVModPair P (k / 2) N).2 : Int) - (P : Int)) %
          (N : Int)).toNat : Int) = lucasV (P : Int) (2 * (k / 2) + 1) % (N : Int) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN_ne), lucasV_two_mul_add_one]
        rw [h0, h1, Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]
      have hv2m2 : (((((lucasVModPair P (k / 2) N).2 : Int) * ((lucasVModPair P (k / 2) N).2 : Int) - 2) %
          (N : Int)).toNat : Int) = lucasV (P : Int) (2 * (k / 2 + 1)) % (N : Int) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN_ne), lucasV_two_mul]
        rw [h1, Int.sub_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]
      by_cases heven : k % 2 = 0
      · rw [ite_eq_left heven]
        have hk_eq : 2 * (k / 2) = k := by omega
        rw [hk_eq] at hv2m hv2m1
        exact ⟨hv2m, hv2m1⟩
      · rw [ite_eq_right heven]
        have hk_eq : 2 * (k / 2) + 1 = k := by omega
        have hk1_eq : 2 * (k / 2 + 1) = k + 1 := by omega
        rw [hk_eq] at hv2m1
        rw [hk1_eq] at hv2m2
        exact ⟨hv2m1, hv2m2⟩

/-- Exact correctness of `lucasVMod`: for every `N > 0`, `(lucasVMod P k N : Int) = V_k(P) mod N`. -/
theorem lucasVMod_eq (P k N : Nat) (hN : 0 < N) :
    (lucasVMod P k N : Int) = lucasV (P : Int) k % (N : Int) :=
  (lucasVModPair_spec P k N hN).1

/-!
  ## 3. Euler's Criterion for Quadratic Non-Residues
-/

/-- Every primitive root `g` mod prime `p` generates all nonzero residues `{1, ..., p - 1}`. -/
theorem primitive_root_surjective {p g r : Nat}
    (hp : IsPrime p) (hg1 : 1 ≤ g) (hgp : g < p)
    (hferm : g ^ (p - 1) % p = 1)
    (hmin : ∀ k, 1 ≤ k → k < p - 1 → g ^ k % p ≠ 1)
    (hr1 : 1 ≤ r) (hrp : r < p) :
    ∃ e < p - 1, g ^ e % p = r := by
  have hp2 : 2 ≤ p := hp.1
  have hNoDup : ∀ k ≤ p - 1, NoDup (powModList p g k) := by
    intro k
    induction k with
    | zero => intro _; trivial
    | succ k ihk =>
      intro hk
      refine ⟨?_, ihk (by omega)⟩
      intro hmem
      rcases (mem_powModList_iff p g k _).mp hmem with ⟨i, hik, hEq⟩
      have hpow_diff : g ^ (k - i) % p = 1 := by
        have hshift : (g ^ k * g ^ (p - 1 - i)) % p = (g ^ i * g ^ (p - 1 - i)) % p := by
          rw [Nat.mul_mod, hEq, ← Nat.mul_mod]
        rw [← Nat.pow_add, ← Nat.pow_add] at hshift
        have hsum1 : i + (p - 1 - i) = p - 1 := by omega
        have hsum2 : k + (p - 1 - i) = (p - 1) + (k - i) := by omega
        rw [hsum1, hferm, hsum2, Nat.pow_add, Nat.mul_mod, hferm, Nat.one_mul, Nat.mod_mod] at hshift
        exact hshift
      exact hmin (k - i) (by omega) (by omega) hpow_diff
  have hr_mem : r ∈ powModList p g (p - 1) := by
    apply Classical.byContradiction
    intro hnotmem
    let allPos : List Nat := (List.range (p - 1)).map (· + 1)
    have hr_in_all : r ∈ allPos := by
      simp only [allPos, List.mem_map, List.mem_range]
      exact ⟨r - 1, by omega, by omega⟩
    have hsub : ∀ x ∈ powModList p g (p - 1), x ∈ eraseOne r allPos := by
      intro x hx
      have hne_xr : x ≠ r := fun hEq => hnotmem (hEq ▸ hx)
      rcases (mem_powModList_iff p g (p - 1) x).mp hx with ⟨i, _, rfl⟩
      have hx_pos : 1 ≤ g ^ i % p := by
        apply Classical.byContradiction
        intro h0
        have hz : g ^ i % p = 0 := by omega
        have hdvd : p ∣ g ^ i := Nat.dvd_of_mod_eq_zero hz
        have hgp_dvd : p ∣ g := by
          have : ∀ k, p ∣ g ^ k → p ∣ g := by
            intro k
            induction k with
            | zero =>
              intro h1
              rw [Nat.pow_zero] at h1
              have := Nat.le_of_dvd (by omega) h1; omega
            | succ k ih =>
              intro hpk
              rw [Nat.pow_succ] at hpk
              rcases hp.dvd_mul hpk with h1 | h2
              · exact ih h1
              · exact h2
          exact this i hdvd
        have := Nat.le_of_dvd (by omega) hgp_dvd
        omega
      have hx_lt : g ^ i % p < p := Nat.mod_lt _ (by omega)
      have hx_in_all : g ^ i % p ∈ allPos := by
        simp only [allPos, List.mem_map, List.mem_range]
        exact ⟨g ^ i % p - 1, by omega, by omega⟩
      exact mem_eraseOne_of_ne hx_in_all hne_xr
    have hlen_le := noDup_length_le_of_subset (hNoDup (p - 1) (Nat.le_refl _)) hsub
    have hlen_er := eraseOne_length_of_mem hr_in_all
    have hlen_all : allPos.length = p - 1 := by simp [allPos]
    rw [powModList_length] at hlen_le
    omega
  rcases (mem_powModList_iff p g (p - 1) r).mp hr_mem with ⟨e, he, hEq⟩
  exact ⟨e, he, hEq.symm⟩

/-- **Euler's Criterion for Quadratic Non-Residues**:
    For every odd prime `p` and integer `D` with `D % p ≠ 0` and no modular square root
    `x^2 ≡ D (mod p)`, we have `D^((p - 1) / 2) ≡ p - 1 ≡ -1 (mod p)`. -/
theorem euler_criterion_nonresidue {p : Nat} {D : Int}
    (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hD_ndvd : D % (p : Int) ≠ 0)
    (hD_nqr : ∀ x : Nat, ((x * x : Nat) : Int) % (p : Int) ≠ D % (p : Int)) :
    (D ^ ((p - 1) / 2)) % (p : Int) = (p - 1 : Int) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hp_pos : (0 : Int) < (p : Int) := by omega
  let d := (D % (p : Int)).toNat
  have hd_nonneg : 0 ≤ D % (p : Int) := Int.emod_nonneg D (by omega)
  have hd_lt_int : D % (p : Int) < (p : Int) := Int.emod_lt_of_pos D hp_pos
  have hd_cast : (d : Int) = D % (p : Int) := Int.toNat_of_nonneg hd_nonneg
  have hd1 : 1 ≤ d := by omega
  have hdp : d < p := by omega
  rcases exists_primitive_root hp with ⟨g, hg1, hgp, hferm, hmin⟩
  -- Step 1: `g^((p - 1) / 2) % p = p - 1`.
  have hg_half : g ^ ((p - 1) / 2) % p = p - 1 := by
    let h := g ^ ((p - 1) / 2) % p
    have hh_lt : h < p := Nat.mod_lt _ (by omega)
    have hh_sq : (h * h) % p = 1 := by
      change (g ^ ((p - 1) / 2) % p * (g ^ ((p - 1) / 2) % p)) % p = 1
      rw [← Nat.mul_mod, ← Nat.pow_add]
      have hsum : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
      rw [hsum]
      exact hferm
    have hh_pos : 1 ≤ h := by
      apply Classical.byContradiction
      intro h0
      have hz : h = 0 := by omega
      rw [hz] at hh_sq
      simp at hh_sq
    have hdiff : (h - 1) * (h + 1) = h * h - 1 := by
      have : h = (h - 1) + 1 := by omega
      have h1 : (h - 1) * (h + 1) + 1 = h * h := by
        calc (h - 1) * (h + 1) + 1
            = (h - 1) * h + (h - 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]
          _ = (h - 1) * h + h := by omega
          _ = ((h - 1) + 1) * h := by rw [Nat.add_mul, Nat.one_mul]
          _ = h * h := by rw [← this]
      omega
    have hp_dvd_sq : p ∣ h * h - 1 := by
      have hmod_eq : (h * h) % p = 1 % p := by
        rw [hh_sq, Nat.mod_eq_of_lt (by omega)]
      have h1_le : 1 ≤ h * h := Nat.mul_pos hh_pos hh_pos
      exact Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero h1_le).mp hmod_eq)
    rw [← hdiff] at hp_dvd_sq
    rcases hp.dvd_mul hp_dvd_sq with hdvd1 | hdvd2
    · exfalso
      have hh1 : h = 1 := by
        by_cases hgt : h = 1
        · exact hgt
        · have := Nat.le_of_dvd (by omega : 0 < h - 1) hdvd1
          omega
      exact hmin ((p - 1) / 2) (by omega) (by omega) hh1
    · have hle : p ≤ h + 1 := Nat.le_of_dvd (by omega) hdvd2
      omega
  -- Step 2: Write `d = g^e % p` with `e < p - 1`.
  rcases primitive_root_surjective hp hg1 hgp hferm hmin hd1 hdp with ⟨e, _, he_eq⟩
  -- Step 3: `e` must be odd, otherwise `(g^(e/2))^2 ≡ d (mod p)`.
  have he_odd : e % 2 = 1 := by
    apply Classical.byContradiction
    intro hne
    have he_even : e = 2 * (e / 2) := by omega
    have hsq : ((g ^ (e / 2) * g ^ (e / 2) : Nat) : Int) % (p : Int) = D % (p : Int) := by
      rw [← hd_cast, ← Int.natCast_emod, ← Nat.pow_add]
      have hsum : e / 2 + e / 2 = e := by omega
      rw [hsum, he_eq]
    exact hD_nqr (g ^ (e / 2)) hsq
  -- Step 4: `D^((p-1)/2) ≡ g^(e * (p-1)/2) = (g^((p-1)/2))^e ≡ (-1)^e = -1 ≡ p - 1 (mod p)`.
  have hpow_base : ∀ (a n : Nat), (a % p) ^ n % p = a ^ n % p := by
    intro a n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod,
          Nat.mul_mod (a ^ k) (a % p), Nat.mod_mod, ← Nat.mul_mod]
  have hD_pow : (D ^ ((p - 1) / 2)) % (p : Int) = (((d ^ ((p - 1) / 2)) % p : Nat) : Int) := by
    rw [int_pow_emod, ← hd_cast, ← Int.natCast_pow, Int.natCast_emod]
  rw [hD_pow]
  have hd_to_g : d ^ ((p - 1) / 2) % p = (g ^ ((p - 1) / 2)) ^ e % p := by
    rw [← he_eq, hpow_base, ← Nat.pow_mul, Nat.mul_comm e ((p - 1) / 2), Nat.pow_mul]
  rw [hd_to_g, ← hpow_base, hg_half]
  have hcast_pow : (((p - 1) ^ e % p : Nat) : Int) = ((p - 1 : Int) ^ e) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_pow]
    have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    rw [hp1]
  rw [hcast_pow, int_pow_emod]
  have hneg1 : ((p : Int) - 1) % (p : Int) = (-1 : Int) % (p : Int) := by
    have h1 : (p : Int) - 1 = (-1 : Int) + (p : Int) * 1 := by omega
    rw [h1, Int.add_mul_emod_self_left]
  rw [hneg1, ← int_pow_emod]
  have he_form : e = 2 * (e / 2) + 1 := by omega
  rw [he_form, int_neg_one_pow_odd, ← hneg1]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-!
  ## 4. Quadratic Ring `QuadInt D`, Frobenius Conjugation, and Lucas Periodicity
-/

/-- Addition in the quadratic ring `ℤ[√D]` represented as pairs `(a, b) ↦ a + b √D`. -/
def qAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

/-- Multiplication in `ℤ[√D]`: `(a + b √D)(c + d √D) = (ac + D bd) + (ad + bc) √D`. -/
def qMul (D : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + D * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Scalar multiplication by `c : Int` in `ℤ[√D]`. -/
def qScale (c : Int) (x : Int × Int) : Int × Int := (c * x.1, c * x.2)

/-- Exponentiation in `ℤ[√D]`. -/
def qPow (D : Int) (x : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => qMul D (qPow D x n) x

/-- Conjugation in `ℤ[√D]`: `a + b √D ↦ a - b √D`. -/
def qConj (x : Int × Int) : Int × Int := (x.1, -x.2)

/-- Coordinatewise congruence modulo `p` in `ℤ[√D]`. -/
def qModEq (p : Nat) (x y : Int × Int) : Prop :=
  x.1 % (p : Int) = y.1 % (p : Int) ∧ x.2 % (p : Int) = y.2 % (p : Int)

theorem qAdd_comm (x y : Int × Int) : qAdd x y = qAdd y x := by
  unfold qAdd; apply Prod.ext <;> omega

theorem qAdd_assoc (x y z : Int × Int) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := by
  unfold qAdd; apply Prod.ext <;> omega

theorem qAdd_zero_right (x : Int × Int) : qAdd x (0, 0) = x := by
  unfold qAdd; apply Prod.ext <;> omega

theorem qMul_comm (D : Int) (x y : Int × Int) : qMul D x y = qMul D y x := by
  unfold qMul
  apply Prod.ext
  · dsimp only
    rw [Int.mul_comm x.1 y.1, Int.mul_assoc D x.2 y.2, Int.mul_comm x.2 y.2, ← Int.mul_assoc]
  · dsimp only
    rw [Int.mul_comm x.1 y.2, Int.mul_comm x.2 y.1, Int.add_comm]

theorem qMul_assoc (D : Int) (x y z : Int × Int) :
    qMul D (qMul D x y) z = qMul D x (qMul D y z) := by
  unfold qMul
  apply Prod.ext
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
    omega

theorem qMul_one_left (D : Int) (x : Int × Int) : qMul D (1, 0) x = x := by
  unfold qMul; apply Prod.ext <;> simp

theorem qMul_one_right (D : Int) (x : Int × Int) : qMul D x (1, 0) = x := by
  unfold qMul; apply Prod.ext <;> simp

theorem qMul_add_left (D : Int) (x y z : Int × Int) :
    qMul D x (qAdd y z) = qAdd (qMul D x y) (qMul D x z) := by
  unfold qMul qAdd
  apply Prod.ext
  · simp only [Int.mul_add]; omega
  · simp only [Int.mul_add]; omega

theorem qMul_add_right (D : Int) (x y z : Int × Int) :
    qMul D (qAdd x y) z = qAdd (qMul D x z) (qMul D y z) := by
  rw [qMul_comm, qMul_add_left, qMul_comm D z x, qMul_comm D z y]

theorem qScale_zero (x : Int × Int) : qScale 0 x = (0, 0) := by
  simp [qScale]

theorem qScale_one (x : Int × Int) : qScale 1 x = x := by
  unfold qScale; apply Prod.ext <;> simp

theorem qScale_add (c d : Int) (x : Int × Int) :
    qScale (c + d) x = qAdd (qScale c x) (qScale d x) := by
  unfold qScale qAdd
  apply Prod.ext <;> simp [Int.add_mul]

theorem qMul_qScale_right (D c : Int) (x y : Int × Int) :
    qMul D x (qScale c y) = qScale c (qMul D x y) := by
  unfold qMul qScale
  apply Prod.ext
  · simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
  · simp only [Int.mul_add, Int.mul_left_comm]

theorem qPow_add (D : Int) (x : Int × Int) (m n : Nat) :
    qPow D x (m + n) = qMul D (qPow D x m) (qPow D x n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, qPow, qMul_one_right]
  | succ k ih =>
    rw [Nat.add_succ, qPow, ih, qPow, qMul_assoc]

theorem qPow_mul (D : Int) (x : Int × Int) (m n : Nat) :
    qPow D x (m * n) = qPow D (qPow D x m) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, qPow_add, ih, qPow]

theorem qConj_add (x y : Int × Int) : qConj (qAdd x y) = qAdd (qConj x) (qConj y) := by
  unfold qConj qAdd; apply Prod.ext <;> omega

theorem qConj_mul (D : Int) (x y : Int × Int) :
    qConj (qMul D x y) = qMul D (qConj x) (qConj y) := by
  unfold qConj qMul
  apply Prod.ext
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  · simp only [Int.mul_neg, Int.neg_mul]; omega

theorem qConj_pow (D : Int) (x : Int × Int) (n : Nat) :
    qConj (qPow D x n) = qPow D (qConj x) n := by
  induction n with
  | zero => simp [qConj, qPow]
  | succ k ih => rw [qPow, qPow, qConj_mul, ih]

theorem qModEq_refl (p : Nat) (x : Int × Int) : qModEq p x x := ⟨rfl, rfl⟩

theorem qModEq_trans {p : Nat} {x y z : Int × Int}
    (h1 : qModEq p x y) (h2 : qModEq p y z) : qModEq p x z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem qModEq_add {p : Nat} {x₁ x₂ y₁ y₂ : Int × Int}
    (hx : qModEq p x₁ x₂) (hy : qModEq p y₁ y₂) :
    qModEq p (qAdd x₁ y₁) (qAdd x₂ y₂) := by
  unfold qModEq qAdd at *
  constructor
  · rw [Int.add_emod, hx.1, hy.1, ← Int.add_emod]
  · rw [Int.add_emod, hx.2, hy.2, ← Int.add_emod]

theorem qModEq_mul {p : Nat} {D : Int} {x₁ x₂ y₁ y₂ : Int × Int}
    (hx : qModEq p x₁ x₂) (hy : qModEq p y₁ y₂) :
    qModEq p (qMul D x₁ y₁) (qMul D x₂ y₂) := by
  unfold qModEq qMul at *
  constructor
  · rw [Int.add_emod, Int.mul_emod x₁.1 y₁.1, hx.1, hy.1, ← Int.mul_emod,
        Int.mul_emod (D * x₁.2) y₁.2, Int.mul_emod D x₁.2, hx.2, hy.2,
        ← Int.mul_emod D x₂.2, ← Int.mul_emod (D * x₂.2) y₂.2, ← Int.add_emod]
  · rw [Int.add_emod, Int.mul_emod x₁.1 y₁.2, hx.1, hy.2, ← Int.mul_emod,
        Int.mul_emod x₁.2 y₁.1, hx.2, hy.1, ← Int.mul_emod, ← Int.add_emod]

theorem qModEq_pow {p : Nat} {D : Int} {x y : Int × Int}
    (h : qModEq p x y) (n : Nat) :
    qModEq p (qPow D x n) (qPow D y n) := by
  induction n with
  | zero => exact qModEq_refl p _
  | succ k ih => exact qModEq_mul ih h

theorem qModEq_conj {p : Nat} {x y : Int × Int}
    (h : qModEq p x y) : qModEq p (qConj x) (qConj y) := by
  unfold qModEq qConj at *
  refine ⟨h.1, ?_⟩
  have h1 : (-x.2) % (p : Int) = (0 - x.2) % (p : Int) := by simp
  have h2 : (-y.2) % (p : Int) = (0 - y.2) % (p : Int) := by simp
  rw [h1, h2, Int.sub_emod, h.2, ← Int.sub_emod]

theorem qModEq_scale_zero {p : Nat} {c : Nat} (hdvd : p ∣ c) (x : Int × Int) :
    qModEq p (qScale (c : Int) x) (0, 0) := by
  rcases hdvd with ⟨k, rfl⟩
  unfold qModEq qScale
  dsimp only
  constructor
  · rw [Int.natCast_mul, Int.mul_assoc, Int.mul_emod_right]; simp
  · rw [Int.natCast_mul, Int.mul_assoc, Int.mul_emod_right]; simp

/-- Binomial expansion sum `∑_{k=0}^j choose n k · x^{n - k} · y^k` in `ℤ[√D]`. -/
def qBinomSum (D : Int) (x y : Int × Int) (n : Nat) : Nat → Int × Int
  | 0 => qScale (choose n 0 : Int) (qMul D (qPow D x n) (qPow D y 0))
  | k + 1 =>
    qAdd (qBinomSum D x y n k)
      (qScale (choose n (k + 1) : Int) (qMul D (qPow D x (n - (k + 1))) (qPow D y (k + 1))))

theorem qBinomSum_eq_pow (D : Int) (x y : Int × Int) (n : Nat) :
    qBinomSum D x y n n = qPow D (qAdd x y) n := by
  have hstep : ∀ m k, k ≤ m →
      qAdd (qBinomSum D x y (m + 1) k)
        (qScale (choose m k : Int) (qMul D (qPow D x (m - k)) (qPow D y (k + 1)))) =
      qMul D (qBinomSum D x y m k) (qAdd x y) := by
    intro m k
    induction k with
    | zero =>
      intro _
      simp only [qBinomSum, choose, Int.natCast_one, Nat.sub_zero, qScale_one, qPow, qMul_one_right, qMul_one_left]
      rw [qMul_add_left]
    | succ k ih =>
      intro hkm
      have hih := ih (by omega)
      simp only [qBinomSum, choose, Int.natCast_add]
      rw [qScale_add]
      have hterm1 :
          qScale (choose m k : Int) (qMul D (qPow D x (m + 1 - (k + 1))) (qPow D y (k + 1))) =
          qScale (choose m k : Int) (qMul D (qPow D x (m - k)) (qPow D y (k + 1))) := by
        have : m + 1 - (k + 1) = m - k := by omega
        rw [this]
      have hterm2 :
          qAdd (qScale (choose m (k + 1) : Int) (qMul D (qPow D x (m + 1 - (k + 1))) (qPow D y (k + 1))))
               (qScale (choose m (k + 1) : Int) (qMul D (qPow D x (m - (k + 1))) (qPow D y (k + 2)))) =
          qMul D (qScale (choose m (k + 1) : Int) (qMul D (qPow D x (m - (k + 1))) (qPow D y (k + 1)))) (qAdd x y) := by
        have hsub : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
        rw [qMul_add_left, qMul_comm D (qScale _ _) x, qMul_qScale_right, qMul_comm D x,
            qMul_comm D (qScale _ _) y, qMul_qScale_right, qMul_comm D y]
        have hx_eq : qMul D (qMul D (qPow D x (m - (k + 1))) (qPow D y (k + 1))) x =
            qMul D (qPow D x (m + 1 - (k + 1))) (qPow D y (k + 1)) := by
          rw [hsub]
          calc qMul D (qMul D (qPow D x (m - (k + 1))) (qPow D y (k + 1))) x
              = qMul D (qPow D x (m - (k + 1))) (qMul D (qPow D y (k + 1)) x) := qMul_assoc ..
            _ = qMul D (qPow D x (m - (k + 1))) (qMul D x (qPow D y (k + 1))) := by rw [qMul_comm D (qPow D y (k + 1)) x]
            _ = qMul D (qMul D (qPow D x (m - (k + 1))) x) (qPow D y (k + 1)) := (qMul_assoc ..).symm
            _ = qMul D (qPow D x (m - (k + 1) + 1)) (qPow D y (k + 1)) := rfl
        have hy_eq : qMul D (qMul D (qPow D x (m - (k + 1))) (qPow D y (k + 1))) y =
            qMul D (qPow D x (m - (k + 1))) (qPow D y (k + 2)) := by
          rw [qMul_assoc, ← qPow]
        rw [hx_eq, hy_eq]
      rw [hterm1, qMul_add_right, ← hih, ← hterm2]
      have hk2 : k + 1 + 1 = k + 2 := rfl
      rw [hk2]
      rw [qAdd_assoc, qAdd_assoc, ← qAdd_assoc (qBinomSum D x y (m + 1) k)]
  induction n with
  | zero =>
    simp [qBinomSum, choose, qPow, qScale_one, qMul_one_right]
  | succ m ih =>
    have h := hstep m m (Nat.le_refl m)
    rw [ih, choose_self, Int.natCast_one, Nat.sub_self, qPow, qMul_one_left, qScale_one] at h
    unfold qBinomSum
    rw [choose_self, Int.natCast_one, Nat.sub_self, qPow, qMul_one_left, qScale_one]
    rw [h, qPow]

/-- **Freshman's Dream in `ℤ[√D]`**: for every prime `p`,
    `(x + y)^p ≡ x^p + y^p (mod p)` in both coordinates. -/
theorem qPow_add_prime {p : Nat} (hp : IsPrime p) (D : Int) (x y : Int × Int) :
    qModEq p (qPow D (qAdd x y) p) (qAdd (qPow D x p) (qPow D y p)) := by
  have hp2 : 2 ≤ p := hp.1
  rw [← qBinomSum_eq_pow]
  have hmid : ∀ k, k < p → qModEq p (qBinomSum D x y p k) (qPow D x p) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [qBinomSum, choose, Int.natCast_one, qPow, qMul_one_right, qScale_one]
      exact qModEq_refl p _
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hzero : qModEq p
          (qScale (choose p (k + 1) : Int) (qMul D (qPow D x (p - (k + 1))) (qPow D y (k + 1))))
          (0, 0) :=
        qModEq_scale_zero (hp.dvd_choose (by omega) hk) _
      unfold qBinomSum
      have hcomb := qModEq_add hprev hzero
      rw [qAdd_zero_right] at hcomb
      exact hcomb
  have hp_eq : p = (p - 1) + 1 := by omega
  have hprev := hmid (p - 1) (by omega)
  conv => lhs; rw [hp_eq]
  unfold qBinomSum
  rw [← hp_eq, choose_self, Int.natCast_one, Nat.sub_self, qPow, qMul_one_left, qScale_one]
  exact qModEq_add hprev (qModEq_refl p _)

theorem qPow_real (D a : Int) (n : Nat) : qPow D (a, 0) n = (a ^ n, 0) := by
  induction n with
  | zero => simp [qPow]
  | succ k ih =>
    rw [qPow, ih, qMul]
    apply Prod.ext
    · simp [Int.pow_succ]
    · simp

theorem qPow_imag_even (D b : Int) (m : Nat) :
    qPow D (0, b) (2 * m) = (D ^ m * b ^ (2 * m), 0) := by
  induction m with
  | zero => simp [qPow]
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, qPow, qPow, ih, qMul, qMul]
    apply Prod.ext
    · simp only [Int.mul_zero, Int.zero_add, Int.add_zero]
      have hb : b ^ (2 * k + 2) = b ^ (2 * k) * b * b := by
        rw [Int.pow_succ, Int.pow_succ]
      rw [Int.pow_succ, hb]
      simp only [Int.mul_assoc, Int.mul_left_comm]
    · simp

theorem qPow_imag_odd (D b : Int) (m : Nat) :
    qPow D (0, b) (2 * m + 1) = (0, D ^ m * b ^ (2 * m + 1)) := by
  rw [qPow, qPow_imag_even, qMul]
  apply Prod.ext
  · simp
  · simp only [Int.zero_mul, Int.add_zero, Int.pow_succ, Int.mul_assoc]

/-- **Frobenius Conjugation Theorem in `ℤ[√D] / p`**:
    For odd prime `p` and quadratic non-residue `D` mod `p`,
    `(a + b √D)^p ≡ a - b √D (mod p)`. -/
theorem quadInt_frobenius_nqr {p : Nat} {D : Int}
    (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hD_ndvd : D % (p : Int) ≠ 0)
    (hD_nqr : ∀ x : Nat, ((x * x : Nat) : Int) % (p : Int) ≠ D % (p : Int))
    (a b : Int) :
    qModEq p (qPow D (a, b) p) (a, -b) := by
  have hsplit : (a, b) = qAdd (a, 0) (0, b) := by
    unfold qAdd; apply Prod.ext <;> omega
  rw [hsplit]
  have hf := qPow_add_prime hp D (a, 0) (0, b)
  refine qModEq_trans hf ?_
  rw [qPow_real]
  have hp_odd_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  conv => lhs; arg 2; rw [hp_odd_eq]
  rw [qPow_imag_odd, ← hp_odd_eq]
  have heuler := euler_criterion_nonresidue hp hp_odd hD_ndvd hD_nqr
  unfold qModEq qAdd
  constructor
  · simp only [Int.add_zero]
    exact int_fermat_little_pow hp a
  · simp only [Int.zero_add]
    rw [Int.mul_emod, heuler, int_fermat_little_pow hp b]
    have hneg1 : ((p : Int) - 1) % (p : Int) = (-1 : Int) % (p : Int) := by
      have h1 : (p : Int) - 1 = (-1 : Int) + (p : Int) * 1 := by omega
      rw [h1, Int.add_mul_emod_self_left]
    have h1 : (((p : Int) - 1) * (b % (p : Int))) % (p : Int) = ((-1 : Int) * b) % (p : Int) := by
      rw [Int.mul_emod, hneg1, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    simp

/-- Exact closed-form bridge between `lucasV P n` and powers of `β = (P, 1)` in `ℤ[√(P^2 - 4)]`:
    `β^n + β̄^n = (2^n * V_n(P), 0)`. -/
theorem qPow_beta_add_conj (P : Int) (n : Nat) :
    qAdd (qPow (P * P - 4) (P, 1) n) (qPow (P * P - 4) (P, -1) n) =
    ((2 : Int) ^ n * lucasV P n, 0) := by
  let D := P * P - 4
  -- Quadratic recurrence satisfied by `β = (P, 1)` and `β̄ = (P, -1)`:
  -- `x^2 = 2 P x - 4`, i.e. `x^{k+2} + 4 x^k = 2 P x^{k+1}`.
  have hquad : ∀ s : Int, s * s = 1 →
      ∀ k : Nat,
        qAdd (qPow D (P, s) (k + 2)) (qScale 4 (qPow D (P, s) k)) =
        qScale (2 * P) (qPow D (P, s) (k + 1)) := by
    intro s hs k
    have hbase : qAdd (qPow D (P, s) 2) (4, 0) = qScale (2 * P) (P, s) := by
      simp only [qPow, qMul, qAdd, qScale, D]
      apply Prod.ext
      · have hss : (P * P - 4) * s * s = P * P - 4 := by
          rw [Int.mul_assoc, hs, Int.mul_one]
        simp only [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero]
        rw [hss, Int.mul_assoc 2 P P]
        omega
      · simp only [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero]
        rw [Int.mul_assoc 2 P s, Int.mul_comm s P]
        omega
    have hmul := congrArg (qMul D (qPow D (P, s) k)) hbase
    rw [qMul_add_left, ← qPow_add, qMul_qScale_right] at hmul
    have h4 : qMul D (qPow D (P, s) k) (4, 0) = qScale 4 (qPow D (P, s) k) := by
      unfold qMul qScale
      apply Prod.ext <;> simp [Int.mul_comm]
    rw [h4, ← qPow] at hmul
    exact hmul
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simp [qPow, qAdd, lucasV]
    | succ n' =>
      cases n' with
      | zero =>
        simp [qPow, qMul, qAdd, lucasV]
        omega
      | succ k =>
        have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        have hb1 := hquad 1 (by decide) k
        have hb2 := hquad (-1) (by decide) k
        have hb1_1 := congrArg Prod.fst hb1
        have hb1_2 := congrArg Prod.snd hb1
        have hb2_1 := congrArg Prod.fst hb2
        have hb2_2 := congrArg Prod.snd hb2
        have ih1_1 := congrArg Prod.fst ih1
        have ih1_2 := congrArg Prod.snd ih1
        have ih0_1 := congrArg Prod.fst ih0
        have ih0_2 := congrArg Prod.snd ih0
        unfold qAdd qScale at hb1_1 hb1_2 hb2_1 hb2_2
        unfold qAdd at ih1_1 ih1_2 ih0_1 ih0_2 ⊢
        dsimp only at hb1_1 hb1_2 hb2_1 hb2_2 ih1_1 ih1_2 ih0_1 ih0_2 ⊢
        apply Prod.ext
        · have hsum : (qPow D (P, 1) (k + 2)).1 + (qPow D (P, -1) (k + 2)).1 =
              2 * P * ((2 : Int) ^ (k + 1) * lucasV P (k + 1)) - 4 * ((2 : Int) ^ k * lucasV P k) := by
            have h1 : 2 * P * (qPow D (P, 1) (k + 1)).1 + 2 * P * (qPow D (P, -1) (k + 1)).1 =
                2 * P * ((2 : Int) ^ (k + 1) * lucasV P (k + 1)) := by
              rw [← Int.mul_add, ih1_1]
            have h2 : 4 * (qPow D (P, 1) k).1 + 4 * (qPow D (P, -1) k).1 =
                4 * ((2 : Int) ^ k * lucasV P k) := by
              rw [← Int.mul_add, ih0_1]
            omega
          rw [hsum, lucasV, Int.mul_sub]
          have hpow1 : (2 : Int) ^ (k + 2) * (P * lucasV P (k + 1)) =
              2 * P * ((2 : Int) ^ (k + 1) * lucasV P (k + 1)) := by
            rw [Int.pow_succ (2 : Int) (k + 1)]
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          have hpow0 : (2 : Int) ^ (k + 2) * lucasV P k = 4 * ((2 : Int) ^ k * lucasV P k) := by
            rw [Int.pow_succ, Int.pow_succ]
            have : (2 : Int) ^ k * 2 * 2 = 4 * (2 : Int) ^ k := by omega
            rw [this, Int.mul_assoc]
          rw [hpow1, hpow0]
        · have h1 : 2 * P * (qPow D (P, 1) (k + 1)).2 + 2 * P * (qPow D (P, -1) (k + 1)).2 = 0 := by
            rw [← Int.mul_add, ih1_2, Int.mul_zero]
          have h2 : 4 * (qPow D (P, 1) k).2 + 4 * (qPow D (P, -1) k).2 = 0 := by
            rw [← Int.mul_add, ih0_2, Int.mul_zero]
          change (qPow D (P, 1) (k + 2)).2 + (qPow D (P, -1) (k + 2)).2 = 0
          omega

/-- **Williams' Lucas Periodicity Theorem**:
    If `p` is an odd prime, `P^2 - 4` is a quadratic non-residue modulo `p`, and `(p + 1) ∣ M`,
    then `V_M(P) ≡ 2 (mod p)`. -/
theorem lucasV_mul_succ_mod_prime {p M : Nat} {P : Int}
    (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hD_ndvd : (P * P - 4) % (p : Int) ≠ 0)
    (hD_nqr : ∀ x : Nat, ((x * x : Nat) : Int) % (p : Int) ≠ (P * P - 4) % (p : Int))
    (hDiv : p + 1 ∣ M) :
    lucasV P M % (p : Int) = 2 % (p : Int) := by
  let D := P * P - 4
  have hp3 : 3 ≤ p := by have := hp.1; omega
  -- Step 1: `β^(p + 1) ≡ (4, 0) (mod p)`.
  have hbeta_p1 : qModEq p (qPow D (P, 1) (p + 1)) (4, 0) := by
    have hfrob : qModEq p (qPow D (P, 1) p) (P, -1) :=
      quadInt_frobenius_nqr hp hp_odd hD_ndvd hD_nqr P 1
    have hmul : qModEq p (qMul D (qPow D (P, 1) p) (P, 1)) (qMul D (P, -1) (P, 1)) :=
      qModEq_mul hfrob (qModEq_refl p (P, 1))
    have hnorm : qMul D (P, -1) (P, 1) = (4, 0) := by
      unfold qMul
      apply Prod.ext
      · dsimp only [D]; omega
      · omega
    rw [hnorm] at hmul
    exact hmul
  -- Step 2: For `M = (p + 1) * k`, `β^M ≡ (4^k, 0) (mod p)` and `β̄^M ≡ (4^k, 0) (mod p)`.
  rcases hDiv with ⟨k, rfl⟩
  have hbeta_M : qModEq p (qPow D (P, 1) ((p + 1) * k)) ((4 : Int) ^ k, 0) := by
    rw [qPow_mul]
    have h := @qModEq_pow p D _ _ hbeta_p1 k
    rw [qPow_real] at h
    exact h
  have hconj_M : qModEq p (qPow D (P, -1) ((p + 1) * k)) ((4 : Int) ^ k, 0) := by
    have h1 : (P, -1) = qConj (P, 1) := rfl
    rw [h1, ← qConj_pow]
    have h2 := qModEq_conj hbeta_M
    simpa [qConj] using h2
  -- Step 3: Add `β^M + β̄^M` to get `2^M * V_M(P) ≡ 2 * 4^k (mod p)`.
  have hsum := qModEq_add hbeta_M hconj_M
  rw [qPow_beta_add_conj] at hsum
  have hfst : (((2 : Int) ^ ((p + 1) * k)) * lucasV P ((p + 1) * k)) % (p : Int) =
      ((4 : Int) ^ k + (4 : Int) ^ k) % (p : Int) := hsum.1
  -- Step 4: By Fermat's Little Theorem, `2^(p + 1) ≡ 4 (mod p)`, so `2^((p + 1) * k) ≡ 4^k (mod p)`.
  have h2_p1 : ((2 : Int) ^ (p + 1)) % (p : Int) = (4 : Int) % (p : Int) := by
    have h2_p : ((2 : Int) ^ p) % (p : Int) = (2 : Int) % (p : Int) :=
      int_fermat_little_pow hp 2
    rw [Int.pow_succ, Int.mul_emod, h2_p, ← Int.mul_emod]
    rfl
  have h2_M : ((2 : Int) ^ ((p + 1) * k)) % (p : Int) = ((4 : Int) ^ k) % (p : Int) := by
    rw [Int.pow_mul, int_pow_emod, h2_p1, ← int_pow_emod]
  -- Step 5: Deduce `p ∣ 2^M * (V_M(P) - 2)`, hence `p ∣ V_M(P) - 2` since `p` is odd.
  have hdiff_zero : (((2 : Int) ^ ((p + 1) * k)) * (lucasV P ((p + 1) * k) - 2)) % (p : Int) = 0 := by
    rw [Int.mul_sub, Int.sub_emod, hfst]
    have hrhs : (((2 : Int) ^ ((p + 1) * k)) * 2) % (p : Int) =
        ((4 : Int) ^ k + (4 : Int) ^ k) % (p : Int) := by
      rw [Int.mul_emod, h2_M, ← Int.mul_emod]
      have : (4 : Int) ^ k * 2 = (4 : Int) ^ k + (4 : Int) ^ k := by omega
      rw [this]
    rw [hrhs, Int.sub_self, Int.zero_emod]
  have h2_cop : Nat.gcd (2 ^ ((p + 1) * k)) p = 1 := by
    have hcop2 : Nat.gcd 2 p = 1 := by
      rcases hp.2 (Nat.gcd 2 p) (Nat.gcd_dvd_right 2 p) with h1 | hEq
      · exact h1
      · exfalso
        have hle := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left 2 p)
        omega
    exact coprime_pow_left hcop2
  have hp_dvd_diff : (p : Int) ∣ lucasV P ((p + 1) * k) - 2 := by
    -- Reduce `lucasV P M - 2` to its nonnegative remainder `r ∈ [0, p)`.
    let r := ((lucasV P ((p + 1) * k) - 2) % (p : Int)).toNat
    have hr_cast : (r : Int) = (lucasV P ((p + 1) * k) - 2) % (p : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hprod_zero : (((2 ^ ((p + 1) * k) * r : Nat) : Int)) % (p : Int) = 0 := by
      rw [Int.natCast_mul, Int.natCast_pow, hr_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      exact hdiff_zero
    have hnat_dvd : p ∣ 2 ^ ((p + 1) * k) * r := by
      have : ((2 ^ ((p + 1) * k) * r % p : Nat) : Int) = (0 : Int) := by
        rw [Int.natCast_emod]; exact hprod_zero
      exact Nat.dvd_of_mod_eq_zero (Int.ofNat.inj this)
    have hp_dvd_r : p ∣ r := by
      rcases hp.dvd_mul hnat_dvd with h2d | hrd
      · exfalso
        have hg : p ∣ Nat.gcd (2 ^ ((p + 1) * k)) p := Nat.dvd_gcd h2d (Nat.dvd_refl p)
        rw [h2_cop] at hg
        have := Nat.le_of_dvd (by omega) hg
        omega
      · exact hrd
    have hr_zero : r = 0 := by
      have hr_lt : r < p := by
        have := Int.emod_lt_of_pos (lucasV P ((p + 1) * k) - 2) (by omega : (0 : Int) < (p : Int))
        omega
      rcases hp_dvd_r with ⟨t, ht⟩
      cases t with
      | zero => simpa using ht
      | succ t' =>
        have : p ≤ p * (t' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos t')
        omega
    have hrem0 : (lucasV P ((p + 1) * k) - 2) % (p : Int) = 0 := by
      rw [← hr_cast, hr_zero]; rfl
    exact int_dvd_of_emod_eq_zero hrem0
  rcases hp_dvd_diff with ⟨t, ht⟩
  have hrewrite : lucasV P ((p + 1) * k) = 2 + (p : Int) * t := by omega
  rw [hrewrite, Int.add_mul_emod_self_left]

/-!
  ## 5. Williams' `p + 1` Deterministic RSA Break
-/

/-- Williams `p + 1` factor extractor: `gcd((V_M(P) - 2) mod N, N)`. -/
def williamsPp1Factor (N P M : Nat) : Nat :=
  let v := lucasVMod P M N
  Nat.gcd ((((v : Int) - 2) % (N : Int)).toNat) N

/-- Full RSA key-recovery attack via Williams' `p + 1` Lucas-sequence method. -/
def williamsPp1RecoverKey (N e P M : Nat) : Nat × Nat × Nat :=
  let p := williamsPp1Factor N P M
  let q := N / p
  let d := modInv e (rsaPhi p q)
  (p, q, d)

/-- **Williams' `p + 1` Factoring Theorem**:
    For an RSA modulus `N = p * q` with odd prime `p`, if `(p + 1) ∣ M`,
    `P^2 - 4` is a quadratic non-residue modulo `p`, and `V_M(P) ≢ 2 (mod q)`,
    then `williamsPp1Factor N P M = p`. -/
theorem williams_pp1_factors_rsa {N p q P M : Nat}
    (hMod : IsRSAModulus N p q)
    (hp_odd : p % 2 = 1)
    (hDiv : p + 1 ∣ M)
    (hD_ndvd : ((P : Int) * (P : Int) - 4) % (p : Int) ≠ 0)
    (hD_nqr : ∀ x : Nat, ((x * x : Nat) : Int) % (p : Int) ≠ ((P : Int) * (P : Int) - 4) % (p : Int))
    (hNotQ : lucasV (P : Int) M % (q : Int) ≠ 2 % (q : Int)) :
    williamsPp1Factor N P M = p := by
  rcases hMod with ⟨hp, hq, hne, rfl⟩
  have hN_pos : 0 < p * q := Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)
  unfold williamsPp1Factor
  dsimp only
  let r := (((lucasVMod P M (p * q) : Int) - 2) % ((p * q : Nat) : Int)).toNat
  have hr_cast : (r : Int) = (lucasV (P : Int) M - 2) % ((p * q : Nat) : Int) := by
    have hnonneg := Int.emod_nonneg ((lucasVMod P M (p * q) : Int) - 2) (by omega : ((p * q : Nat) : Int) ≠ 0)
    change ((((lucasVMod P M (p * q) : Int) - 2) % ((p * q : Nat) : Int)).toNat : Int) = _
    rw [Int.toNat_of_nonneg hnonneg, lucasVMod_eq P M (p * q) hN_pos]
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  -- `p ∣ r`, since `V_M(P) ≡ 2 (mod p)`.
  have hp_dvd_r : p ∣ r := by
    have hmod_p : (r : Int) % (p : Int) = 0 := by
      rw [hr_cast, int_emod_emod_of_dvd (⟨(q : Int), by rw [Int.natCast_mul]⟩ : (p : Int) ∣ ((p * q : Nat) : Int))]
      rw [Int.sub_emod, lucasV_mul_succ_mod_prime hp hp_odd hD_ndvd hD_nqr hDiv,
          Int.sub_self, Int.zero_emod]
    exact nat_dvd_of_int_dvd (int_dvd_of_emod_eq_zero hmod_p)
  -- `¬ (q ∣ r)`, since `V_M(P) ≢ 2 (mod q)`.
  have hq_not_dvd_r : ¬ (q ∣ r) := by
    intro hqr
    have hmod_q : (r : Int) % (q : Int) = 0 := by
      rcases hqr with ⟨k, hk⟩
      rw [hk, Int.natCast_mul, Int.mul_emod_right]
    rw [hr_cast, int_emod_emod_of_dvd (⟨(p : Int), by rw [Int.natCast_mul, Int.mul_comm]⟩ : (q : Int) ∣ ((p * q : Nat) : Int))] at hmod_q
    have hq_dvd_diff := int_dvd_of_emod_eq_zero hmod_q
    rcases hq_dvd_diff with ⟨t, ht⟩
    have hEq : lucasV (P : Int) M = 2 + (q : Int) * t := by omega
    rw [hEq, Int.add_mul_emod_self_left] at hNotQ
    exact hNotQ rfl
  -- Hence `gcd(r, p * q) = p`.
  change Nat.gcd r (p * q) = p
  have hp_dvd_g : p ∣ Nat.gcd r (p * q) := Nat.dvd_gcd hp_dvd_r (Nat.dvd_mul_right p q)
  have hg_dvd_pq : Nat.gcd r (p * q) ∣ p * q := Nat.gcd_dvd_right r (p * q)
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
    have hq_dvd_g : q ∣ Nat.gcd r (p * q) := ⟨p, by rw [hk, Nat.mul_comm]⟩
    exact hq_not_dvd_r (Nat.dvd_trans hq_dvd_g (Nat.gcd_dvd_left r (p * q)))

/-- **Williams' `p + 1` Full RSA Key-Break Theorem**:
    Deterministically factors `N = p * q`, recovers the private exponent `d = e⁻¹ mod φ(N)`,
    and decrypts every RSA message `m < N` with zero oracles. -/
theorem williams_pp1_breaks_rsa {N p q e P M : Nat}
    (hKey : ValidRSAKey N p q e)
    (hp_odd : p % 2 = 1)
    (hDiv : p + 1 ∣ M)
    (hD_ndvd : ((P : Int) * (P : Int) - 4) % (p : Int) ≠ 0)
    (hD_nqr : ∀ x : Nat, ((x * x : Nat) : Int) % (p : Int) ≠ ((P : Int) * (P : Int) - 4) % (p : Int))
    (hNotQ : lucasV (P : Int) M % (q : Int) ≠ 2 % (q : Int)) :
    let res := williamsPp1RecoverKey N e P M
    res.1 = p ∧ res.2.1 = q ∧
    res.2.2 < rsaPhi p q ∧
    (e * res.2.2) % rsaPhi p q = 1 ∧
    (∀ m, m < N → ((m ^ e % N) ^ res.2.2) % N = m) := by
  rcases hKey with ⟨hMod, _, he_cop⟩
  have hp_eq : williamsPp1Factor N P M = p :=
    williams_pp1_factors_rsa hMod hp_odd hDiv hD_ndvd hD_nqr hNotQ
  rcases hMod with ⟨hp, hq, hne, rfl⟩
  unfold williamsPp1RecoverKey
  dsimp only
  rw [hp_eq]
  have hq_eq : (p * q) / p = q := Nat.mul_div_cancel_left q (by have := hp.1; omega)
  rw [hq_eq]
  have hphi_gt1 : 1 < rsaPhi p q := by
    unfold rsaPhi
    have hp2 : 2 ≤ p := hp.1
    have hq2 : 2 ≤ q := hq.1
    have hge3 : 3 ≤ p := by omega
    have : 2 * 1 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hinv := modInv_spec (by omega : 0 < rsaPhi p q) he_cop
  have hed : (e * modInv e (rsaPhi p q)) % rsaPhi p q = 1 := by
    rw [hinv.2, Nat.mod_eq_of_lt hphi_gt1]
  refine ⟨rfl, rfl, hinv.1, hed, ?_⟩
  intro m hm
  exact rsa_decrypt_correct ⟨hp, hq, hne, rfl⟩ hed hm

/-- **Williams' `p + 1` Powersmooth RSA Break**:
    Whenever `p + 1` is `B`-powersmooth (even if `p` is a safe prime where `p - 1` is hard
    for Pollard's `p - 1` attack), evaluating `V_{lcm(1..B)}(P) mod N` deterministically
    breaks the RSA key and decrypts every message `m < N`. -/
theorem williams_pp1_powersmooth_breaks_rsa {N p q e P B : Nat}
    (hKey : ValidRSAKey N p q e)
    (hp_odd : p % 2 = 1)
    (hSmooth : IsPowersmooth B (p + 1))
    (hD_ndvd : ((P : Int) * (P : Int) - 4) % (p : Int) ≠ 0)
    (hD_nqr : ∀ x : Nat, ((x * x : Nat) : Int) % (p : Int) ≠ ((P : Int) * (P : Int) - 4) % (p : Int))
    (hNotQ : lucasV (P : Int) (lcmUpTo B) % (q : Int) ≠ 2 % (q : Int)) :
    let res := williamsPp1RecoverKey N e P (lcmUpTo B)
    res.1 = p ∧ res.2.1 = q ∧
    res.2.2 < rsaPhi p q ∧
    (e * res.2.2) % rsaPhi p q = 1 ∧
    (∀ m, m < N → ((m ^ e % N) ^ res.2.2) % N = m) :=
  williams_pp1_breaks_rsa hKey hp_odd hSmooth.dvd_lcmUpTo hD_ndvd hD_nqr hNotQ

end NeonLean
