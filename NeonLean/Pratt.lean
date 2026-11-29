/-
  NeonLean/Pratt.lean

  Formalization of Pratt Primality Certificates, the Primitive Root Theorem
  for `(ℤ/pℤ)ˣ`, and Polynomial-Size `NP ∩ coNP` Certificates for `DIV`:
  1. Multiplicative order modulo `n` (`modOrder`) and its divisibility / coprime-product laws.
  2. Polynomials over `ℤ/pℤ` and Lagrange's root bound (`≤ d` roots for `X^d - 1 mod p`).
  3. Gauss's Primitive Root Theorem: every prime `p` has a generator `g` of order `p - 1`.
  4. Inductive Pratt witness trees (`PrattCert`), with:
     - **Soundness**: `PrattCert.Valid c p → IsPrime p`
     - **Tight Logarithmic Node Bound**: `2 * 2^(c.nodeCount) ≤ p * p`, hence `c.nodeCount < 2 * bitLen p`
     - **Completeness**: `IsPrime p → ∃ c, PrattCert.Valid c p ∧ c.nodeCount < 2 * bitLen p`
  5. Complete polynomial-size `NP` and `coNP` certificate characterizations of `DIV`:
     - `DIV_yes_cert_iff` (divisor `d` with `bitLen d ≤ bitLen k`)
     - `DIV_no_cert_iff` (prime factorization + Pratt trees of total node count `≤ 2 * bitLen n`)
-/

import NeonLean.Encoding
import NeonLean.Div
import NeonLean.Crypto
import NeonLean.Relativization

namespace NeonLean

/-!
  ## 1. Prime Divisibility of List Products, Modular Power Helper & `NoDup` Bound
-/

theorem pow_mod_eq_one_of_pow_eq_one {a k s p : Nat} (hp : 2 ≤ p)
    (h : a ^ k % p = 1) : (a ^ k) ^ s % p = 1 := by
  have h1 : (a ^ k) ^ s % p = 1 ^ s % p :=
    pow_mod_eq_of_mod_eq (by rw [h, Nat.mod_eq_of_lt (by omega)])
  rw [h1, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]

theorem IsPrime.dvd_listProd {p : Nat} (hp : IsPrime p) :
    ∀ {l : List Nat}, p ∣ listProd l → ∃ q ∈ l, p ∣ q := by
  intro l
  induction l with
  | nil =>
    intro hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    have := hp.1
    omega
  | cons x xs ih =>
    intro hdvd
    unfold listProd at hdvd
    rcases hp.dvd_mul hdvd with hpx | hpxs
    · exact ⟨x, List.mem_cons_self .., hpx⟩
    · rcases ih hpxs with ⟨q, hqmem, hpq⟩
      exact ⟨q, List.mem_cons_of_mem x hqmem, hpq⟩

theorem mem_dvd_listProd {x : Nat} {l : List Nat} (h : x ∈ l) : x ∣ listProd l := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    unfold listProd
    rcases h with rfl | hmem
    · exact Nat.dvd_mul_right x _
    · exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left _ a)

/-- Every `n ≥ 1` admits a list of prime factors whose product equals `n`. -/
theorem exists_prime_factorization (n : Nat) (hn : 1 ≤ n) :
    ∃ fs : List Nat, (∀ q ∈ fs, IsPrime q) ∧ listProd fs = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn2 : 2 ≤ n
    · rcases exists_prime_dvd hn2 with ⟨p, hp, hpn⟩
      have hp_gt1 : 1 < p := by have := hp.1; omega
      have hsub_lt : n / p < n := Nat.div_lt_self (by omega) hp_gt1
      have hsub_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) (by omega)
      rcases ih (n / p) hsub_lt hsub_pos with ⟨fs, hfs_prime, hfs_prod⟩
      refine ⟨p :: fs, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hp
        · exact hfs_prime q hq'
      · simp only [listProd, hfs_prod]
        exact Nat.mul_div_cancel' hpn
    · have : n = 1 := by omega
      subst this
      exact ⟨[], (fun _ hq => by cases hq), rfl⟩

/-- `NoDup` subset cardinality bound: if `A` has no duplicates and every element of `A`
    belongs to `B`, then `A.length ≤ B.length`. -/
theorem noDup_length_le_of_subset {α : Type} [DecidableEq α] {A B : List α}
    (hND : NoDup A) (hSub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  apply Classical.byContradiction
  intro hnot
  have hlt : B.length < A.length := by omega
  rcases exists_mem_not_mem hND hlt with ⟨x, hxA, hxNotB⟩
  exact hxNotB (hSub x hxA)

theorem getLast?_append_singleton {α : Type} (xs : List α) (a : α) :
    (xs ++ [a]).getLast? = some a := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      simpa [List.cons_append, List.getLast?_cons_cons] using ih

/-!
  ## 2. Multiplicative Order Modulo `n`
-/

/-- Search for the smallest `k ∈ [cur, bound]` with `g^k % n = 1` (returns `0` if none). -/
def findOrderAux (n g cur bound : Nat) : Nat :=
  if _h : cur ≤ bound then
    if g ^ cur % n = 1 then cur
    else findOrderAux n g (cur + 1) bound
  else 0
termination_by bound + 1 - cur
decreasing_by omega

/-- Multiplicative order of `g` modulo `n` (smallest `1 ≤ k ≤ n` with `g^k % n = 1`, or `0`). -/
def modOrder (n g : Nat) : Nat := findOrderAux n g 1 n

theorem findOrderAux_spec (n g cur bound : Nat) (hcur : 1 ≤ cur)
    (hex : ∃ k, cur ≤ k ∧ k ≤ bound ∧ g ^ k % n = 1) :
    let m := findOrderAux n g cur bound
    cur ≤ m ∧ m ≤ bound ∧ g ^ m % n = 1 ∧ (∀ j, cur ≤ j → j < m → g ^ j % n ≠ 1) := by
  induction hdiff : bound + 1 - cur using Nat.strongRecOn generalizing cur with
  | ind d ih =>
    rcases hex with ⟨k₀, hk₀_lo, hk₀_hi, hk₀_eq⟩
    have hle : cur ≤ bound := by omega
    unfold findOrderAux
    rw [dite_eq_left hle]
    by_cases h1 : g ^ cur % n = 1
    · dsimp only
      rw [ite_eq_left h1]
      exact ⟨Nat.le_refl cur, hle, h1, fun j hj1 hj2 => by omega⟩
    · dsimp only
      rw [ite_eq_right h1]
      have hk₀_gt : cur + 1 ≤ k₀ := by
        by_cases hEq : cur = k₀
        · subst hEq; exact absurd hk₀_eq h1
        · omega
      have hih := ih (bound + 1 - (cur + 1)) (by omega) (cur + 1) (by omega)
        ⟨k₀, hk₀_gt, hk₀_hi, hk₀_eq⟩ rfl
      dsimp only at hih
      refine ⟨by omega, hih.2.1, hih.2.2.1, ?_⟩
      intro j hj1 hj2
      by_cases hjc : j = cur
      · subst hjc; exact h1
      · exact hih.2.2.2 j (by omega) hj2

/-- If `g^e % n = 1` for some `1 ≤ e ≤ n`, then `m := modOrder n g` is the exact
    smallest positive exponent with `g^m % n = 1`. -/
theorem modOrder_spec {n g e : Nat} (he1 : 1 ≤ e) (hen : e ≤ n) (heq : g ^ e % n = 1) :
    let m := modOrder n g
    1 ≤ m ∧ m ≤ n ∧ g ^ m % n = 1 ∧ (∀ j, 1 ≤ j → j < m → g ^ j % n ≠ 1) :=
  findOrderAux_spec n g 1 n (Nat.le_refl 1) ⟨e, he1, hen, heq⟩

/-- Fundamental divisibility law of multiplicative order:
    if `g^e % n = 1` and `m` is the exact multiplicative order of `g` mod `n`, then `m ∣ e`. -/
theorem modOrder_dvd_of_pow_eq_one {n g e m : Nat} (hn : 2 ≤ n)
    (hm_pos : 1 ≤ m) (hm_eq : g ^ m % n = 1)
    (hm_min : ∀ j, 1 ≤ j → j < m → g ^ j % n ≠ 1)
    (heq : g ^ e % n = 1) : m ∣ e := by
  have hdiv : e = m * (e / m) + e % m := (Nat.div_add_mod e m).symm
  have hrem_eq : g ^ (e % m) % n = 1 := by
    have hpow_q : g ^ (m * (e / m)) % n = 1 := by
      rw [Nat.pow_mul]
      exact pow_mod_eq_one_of_pow_eq_one hn hm_eq
    have hsplit : g ^ e % n = (g ^ (m * (e / m)) % n * (g ^ (e % m) % n)) % n := by
      rw [← Nat.mul_mod, ← Nat.pow_add, ← hdiv]
    rw [heq, hpow_q, Nat.one_mul, Nat.mod_mod] at hsplit
    exact hsplit.symm
  have hrem_lt : e % m < m := Nat.mod_lt e (by omega)
  have hrem0 : e % m = 0 := by
    apply Classical.byContradiction
    intro hne
    exact hm_min (e % m) (by omega) hrem_lt hrem_eq
  exact Nat.dvd_of_mod_eq_zero hrem0

/-- If `g^e % n = 1` with `e ≥ 1`, then `gcd(g, n) = 1`. -/
theorem coprime_of_pow_mod_eq_one {n g e : Nat} (he : 1 ≤ e) (heq : g ^ e % n = 1) :
    Nat.gcd g n = 1 := by
  have hdvd_g : Nat.gcd g n ∣ g := Nat.gcd_dvd_left g n
  have hdvd_n : Nat.gcd g n ∣ n := Nat.gcd_dvd_right g n
  have hge_pow : Nat.gcd g n ∣ g ^ e := by
    have he1 : e = (e - 1) + 1 := by omega
    rw [he1, Nat.pow_succ]
    exact Nat.dvd_trans hdvd_g (Nat.dvd_mul_left g (g ^ (e - 1)))
  have hdiv_mod : g ^ e = n * (g ^ e / n) + 1 := by
    have := (Nat.div_add_mod (g ^ e) n).symm
    rw [heq] at this
    exact this
  have hdvd_one : Nat.gcd g n ∣ 1 := by
    have hdvd_mul : Nat.gcd g n ∣ n * (g ^ e / n) := Nat.dvd_trans hdvd_n (Nat.dvd_mul_right n _)
    have hsub : 1 = g ^ e - n * (g ^ e / n) := by omega
    rw [hsub]
    exact Nat.dvd_sub hge_pow hdvd_mul
  exact Nat.eq_one_of_dvd_one hdvd_one

theorem coprime_pow_left {n g k : Nat} (hcop : Nat.gcd g n = 1) :
    Nat.gcd (g ^ k) n = 1 := by
  induction k with
  | zero => simp [Nat.gcd_one_left]
  | succ k ih =>
    rw [Nat.pow_succ]
    have hmul_cop : ∀ a b, Nat.gcd a n = 1 → Nat.gcd b n = 1 → Nat.gcd (a * b) n = 1 := by
      intro a b ha hb
      apply Classical.byContradiction
      intro hne
      have hg_pos : 0 < Nat.gcd (a * b) n := by
        cases h0 : n with
        | zero =>
          rw [h0, Nat.gcd_zero_right] at ha hb
          rw [ha, hb]; decide
        | succ m => exact Nat.gcd_pos_of_pos_right (a * b) (Nat.succ_pos m)
      have hg2 : 2 ≤ Nat.gcd (a * b) n := by omega
      rcases exists_prime_dvd hg2 with ⟨q, hq, hqg⟩
      have hq_ab : q ∣ a * b := Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hq_n : q ∣ n := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
      rcases hq.dvd_mul hq_ab with hqa | hqb
      · have hq1 : q ∣ 1 := ha ▸ Nat.dvd_gcd hqa hq_n
        have := hq.1; have := Nat.le_of_dvd (by omega) hq1; omega
      · have hq1 : q ∣ 1 := hb ▸ Nat.dvd_gcd hqb hq_n
        have := hq.1; have := Nat.le_of_dvd (by omega) hq1; omega
    exact hmul_cop (g ^ k) g ih hcop

/-- Product of elements with coprime orders `r, s` has exact order `r * s`. -/
theorem modOrder_mul_of_coprime {p x y r s : Nat} (hp : 2 ≤ p)
    (hr_pos : 1 ≤ r) (hs_pos : 1 ≤ s) (hrs_le : r * s ≤ p)
    (hcop : Nat.gcd r s = 1)
    (hr_eq : x ^ r % p = 1) (hr_min : ∀ j, 1 ≤ j → j < r → x ^ j % p ≠ 1)
    (hs_eq : y ^ s % p = 1) (hs_min : ∀ j, 1 ≤ j → j < s → y ^ j % p ≠ 1) :
    modOrder p (x * y) = r * s := by
  have hxy_rs : (x * y) ^ (r * s) % p = 1 := by
    rw [Nat.mul_pow, Nat.mul_mod]
    have hx : x ^ (r * s) % p = 1 := by
      rw [Nat.pow_mul]; exact pow_mod_eq_one_of_pow_eq_one hp hr_eq
    have hy : y ^ (r * s) % p = 1 := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact pow_mod_eq_one_of_pow_eq_one hp hs_eq
    rw [hx, hy, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
  have hm := modOrder_spec (Nat.mul_pos hr_pos hs_pos) hrs_le hxy_rs
  dsimp only at hm
  rcases hm with ⟨hm_pos, _, hm_eq, hm_min⟩
  have hm_dvd_rs : modOrder p (x * y) ∣ r * s :=
    modOrder_dvd_of_pow_eq_one hp hm_pos hm_eq hm_min hxy_rs
  have hx_ms : x ^ (modOrder p (x * y) * s) % p = 1 := by
    have h1 : ((x * y) ^ modOrder p (x * y)) ^ s % p = 1 :=
      pow_mod_eq_one_of_pow_eq_one hp hm_eq
    rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_mod] at h1
    have hy_ms : y ^ (modOrder p (x * y) * s) % p = 1 := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact pow_mod_eq_one_of_pow_eq_one hp hs_eq
    rw [hy_ms, Nat.mul_one, Nat.mod_mod] at h1
    exact h1
  have hr_dvd_ms : r ∣ modOrder p (x * y) * s :=
    modOrder_dvd_of_pow_eq_one hp hr_pos hr_eq hr_min hx_ms
  have hr_dvd_m : r ∣ modOrder p (x * y) := by
    have h1 : r ∣ modOrder p (x * y) * r := Nat.dvd_mul_left r _
    have hgcd : r ∣ Nat.gcd (modOrder p (x * y) * r) (modOrder p (x * y) * s) :=
      Nat.dvd_gcd h1 hr_dvd_ms
    rw [Nat.gcd_mul_left, hcop, Nat.mul_one] at hgcd
    exact hgcd
  have hy_mr : y ^ (modOrder p (x * y) * r) % p = 1 := by
    have h1 : ((x * y) ^ modOrder p (x * y)) ^ r % p = 1 :=
      pow_mod_eq_one_of_pow_eq_one hp hm_eq
    rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_mod] at h1
    have hx_mr : x ^ (modOrder p (x * y) * r) % p = 1 := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact pow_mod_eq_one_of_pow_eq_one hp hr_eq
    rw [hx_mr, Nat.one_mul, Nat.mod_mod] at h1
    exact h1
  have hs_dvd_mr : s ∣ modOrder p (x * y) * r :=
    modOrder_dvd_of_pow_eq_one hp hs_pos hs_eq hs_min hy_mr
  have hs_dvd_m : s ∣ modOrder p (x * y) := by
    have h1 : s ∣ modOrder p (x * y) * s := Nat.dvd_mul_left s _
    have hgcd : s ∣ Nat.gcd (modOrder p (x * y) * r) (modOrder p (x * y) * s) :=
      Nat.dvd_gcd hs_dvd_mr h1
    rw [Nat.gcd_mul_left, hcop, Nat.mul_one] at hgcd
    exact hgcd
  have hrs_dvd_m : r * s ∣ modOrder p (x * y) := coprime_mul_dvd hcop hr_dvd_m hs_dvd_m
  exact Nat.dvd_antisymm hm_dvd_rs hrs_dvd_m

/-!
  ## 3. Pratt Primality Certificates: Soundness and Tight Size Bound
-/

mutual
  /-- Inductive Pratt primality certificate tree:
      - `.two` certifies `p = 2`.
      - `.witness p g factors` certifies odd prime `p` via primitive root `g` and
        recursive Pratt certificates for a complete prime factorization of `p - 1`. -/
  inductive PrattCert where
    | two : PrattCert
    | witness (p g : Nat) (factors : PrattFactors) : PrattCert

  /-- List of `(primeFactor, PrattCert)` children for a Pratt witness node. -/
  inductive PrattFactors where
    | nil : PrattFactors
    | cons (q : Nat) (cert : PrattCert) (rest : PrattFactors) : PrattFactors
end

/-- Extract the list of factor values from `PrattFactors`. -/
def PrattFactors.primes : PrattFactors → List Nat
  | .nil => []
  | .cons q _ rest => q :: rest.primes

/-- Number of factors in `PrattFactors`. -/
def PrattFactors.length : PrattFactors → Nat
  | .nil => 0
  | .cons _ _ rest => rest.length + 1

mutual
  /-- Total number of certificate nodes in a Pratt tree. -/
  def PrattCert.nodeCount : PrattCert → Nat
    | .two => 1
    | .witness _ _ factors => 1 + factors.nodeCountSum

  /-- Sum of `nodeCount` across a `PrattFactors` list. -/
  def PrattFactors.nodeCountSum : PrattFactors → Nat
    | .nil => 0
    | .cons _ c rest => c.nodeCount + rest.nodeCountSum
end

mutual
  /-- Validity predicate for a Pratt certificate certifying `n`. -/
  def PrattCert.Valid : PrattCert → Nat → Prop
    | .two, n => n = 2
    | .witness p g factors, n =>
        n = p ∧ 2 < p ∧ 1 ≤ g ∧ g < p ∧
        g ^ (p - 1) % p = 1 ∧
        listProd factors.primes = p - 1 ∧
        factors.AllValidAndOrder p g

  /-- Every `(q, c)` in `factors` validly certifies `q` and satisfies `g^((p-1)/q) % p ≠ 1`. -/
  def PrattFactors.AllValidAndOrder (p g : Nat) : PrattFactors → Prop
    | .nil => True
    | .cons q c rest =>
        c.Valid q ∧ g ^ ((p - 1) / q) % p ≠ 1 ∧ rest.AllValidAndOrder p g
end

/-- Membership predicate for `(q, c)` in `PrattFactors`. -/
def PrattFactors.Mem (q : Nat) (c : PrattCert) : PrattFactors → Prop
  | .nil => False
  | .cons q' c' rest => (q = q' ∧ c = c') ∨ rest.Mem q c

theorem PrattFactors.mem_primes_iff (q : Nat) :
    ∀ fs : PrattFactors, q ∈ fs.primes ↔ ∃ c, fs.Mem q c
  | .nil => by simp [PrattFactors.primes, PrattFactors.Mem]
  | .cons q' c' rest => by
    have ih := PrattFactors.mem_primes_iff q rest
    simp only [PrattFactors.primes, List.mem_cons, PrattFactors.Mem, ih]
    constructor
    · rintro (rfl | ⟨c, hmem⟩)
      · exact ⟨c', Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨c, Or.inr hmem⟩
    · rintro ⟨c, ⟨rfl, _⟩ | hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, hmem⟩

theorem PrattFactors.allValid_mem {p g q : Nat} {c : PrattCert} :
    ∀ {fs : PrattFactors}, fs.AllValidAndOrder p g → fs.Mem q c →
      c.Valid q ∧ g ^ ((p - 1) / q) % p ≠ 1
  | .nil, _, hmem => by cases hmem
  | .cons q' c' rest, hall, hmem => by
    rcases hall with ⟨hc', hne', hrest⟩
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · exact ⟨hc', hne'⟩
    · exact PrattFactors.allValid_mem hrest hmem'

theorem PrattFactors.two_mul_pow_list_le :
    ∀ (fs : PrattFactors),
      (∀ q cq, fs.Mem q cq → 2 * 2 ^ cq.nodeCount ≤ q * q) →
      2 ^ fs.length * 2 ^ fs.nodeCountSum ≤
      listProd fs.primes * listProd fs.primes
  | .nil, _ => by
    simp [PrattFactors.length, PrattFactors.nodeCountSum, PrattFactors.primes, listProd]
  | .cons q cq rest, hall => by
    have hhead := hall q cq (Or.inl ⟨rfl, rfl⟩)
    have htail := PrattFactors.two_mul_pow_list_le rest (fun q' cq' hmem => hall q' cq' (Or.inr hmem))
    simp only [PrattFactors.length, PrattFactors.nodeCountSum, PrattFactors.primes,
               listProd, Nat.pow_succ, Nat.pow_add]
    calc
      2 ^ rest.length * 2 * (2 ^ cq.nodeCount * 2 ^ rest.nodeCountSum)
          = (2 * 2 ^ cq.nodeCount) * (2 ^ rest.length * 2 ^ rest.nodeCountSum) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (q * q) * (listProd rest.primes * listProd rest.primes) :=
            Nat.mul_le_mul hhead htail
      _ = q * listProd rest.primes * (q * listProd rest.primes) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm]

/-- Helper list of powers `[g^0 % p, g^1 % p, ..., g^(k-1) % p]`. -/
def powModList (p g : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (g ^ k % p) :: powModList p g k

theorem powModList_length (p g k : Nat) : (powModList p g k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powModList, ih]

theorem mem_powModList_iff (p g k x : Nat) :
    x ∈ powModList p g k ↔ ∃ i < k, x = g ^ i % p := by
  induction k with
  | zero => simp [powModList]
  | succ k ih =>
    simp only [powModList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hEq : i = k
      · subst hEq; exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

/-- **Pratt Soundness Theorem**: Every valid Pratt certificate proves `IsPrime n`. -/
theorem PrattCert.sound (c : PrattCert) (n : Nat) (h : c.Valid n) : IsPrime n := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    cases c with
    | two =>
      unfold PrattCert.Valid at h
      subst h
      exact isPrime_two
    | witness p g factors =>
      unfold PrattCert.Valid at h
      rcases h with ⟨hnp, hp2, hg1, hgp, hferm, hprod, hfacs⟩
      subst n
      -- 1. Every `(q, cq)` in `factors` has `q ≤ p - 1 < p`, so `IsPrime q` by strong IH on `p`.
      have hq_prime : ∀ q c, factors.Mem q c → IsPrime q := by
        intro q cq hmem
        have hq_in : q ∈ factors.primes := (factors.mem_primes_iff q).mpr ⟨cq, hmem⟩
        have hq_dvd : q ∣ p - 1 := hprod ▸ mem_dvd_listProd hq_in
        have hq_lt : q < p := by
          have := Nat.le_of_dvd (by omega) hq_dvd
          omega
        exact ih q hq_lt cq (factors.allValid_mem hfacs hmem).1
      -- 2. Compute `m := modOrder p g` and prove `m = p - 1`.
      have hm := modOrder_spec (by omega : 1 ≤ p - 1) (by omega : p - 1 ≤ p) hferm
      dsimp only at hm
      rcases hm with ⟨hm_pos, _, hm_eq, hm_min⟩
      have hm_dvd : modOrder p g ∣ p - 1 :=
        modOrder_dvd_of_pow_eq_one (by omega) hm_pos hm_eq hm_min hferm
      have hm_eq_pred : modOrder p g = p - 1 := by
        rcases hm_dvd with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by
          apply Classical.byContradiction
          intro h0
          have : k = 0 := by omega
          subst this; simp at hk; omega
        have hk1 : k = 1 := by
          apply Classical.byContradiction
          intro hne
          have hk2 : 2 ≤ k := by omega
          rcases exists_prime_dvd hk2 with ⟨q₀, hq₀, hq₀k⟩
          have hq₀_pred : q₀ ∣ listProd factors.primes := by
            rw [hprod, hk]
            exact Nat.dvd_trans hq₀k (Nat.dvd_mul_left k (modOrder p g))
          rcases hq₀.dvd_listProd hq₀_pred with ⟨q, hqmem, hq₀q⟩
          rcases (factors.mem_primes_iff q).mp hqmem with ⟨cq, hcq_mem⟩
          have hq_p : IsPrime q := hq_prime q cq hcq_mem
          have hq_eq : q₀ = q := by
            rcases hq_p.2 q₀ hq₀q with h1 | hEq
            · have := hq₀.1; omega
            · exact hEq
          subst hq_eq
          rcases hq₀k with ⟨r, hr⟩
          have hdiv_eq : (p - 1) / q₀ = modOrder p g * r := by
            have h1 : p - 1 = q₀ * (modOrder p g * r) := by
              rw [hk, hr]; simp [Nat.mul_left_comm]
            rw [h1]
            exact Nat.mul_div_cancel_left _ (by have := hq₀.1; omega)
          have hpow1 : g ^ ((p - 1) / q₀) % p = 1 := by
            rw [hdiv_eq, Nat.pow_mul]
            exact pow_mod_eq_one_of_pow_eq_one (by omega) hm_eq
          exact (factors.allValid_mem hfacs hcq_mem).2 hpow1
        rw [hk, hk1, Nat.mul_one]
      -- 3. `powModList p g (p - 1)` is duplicate-free and all elements are coprime to `p`.
      have hcop_g : Nat.gcd g p = 1 := coprime_of_pow_mod_eq_one (by omega) hferm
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
          exact hm_min (k - i) (by omega) (by rw [hm_eq_pred]; omega) hpow_diff
      -- 4. Pigeonhole rules out any proper divisor `1 < d < p`.
      refine ⟨by omega, fun d hdp => ?_⟩
      apply Classical.byContradiction
      intro hne
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdp (by omega)
      have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdp
      have hd_gt1 : 1 < d := by
        have : d ≠ 1 := fun h1 => hne (Or.inl h1)
        omega
      have hd_ltp : d < p := by
        have : d ≠ p := fun hp' => hne (Or.inr hp')
        omega
      let allPos : List Nat := (List.range (p - 1)).map (· + 1)
      have hd_mem : d ∈ allPos := by
        simp only [allPos, List.mem_map, List.mem_range]
        exact ⟨d - 1, by omega, by omega⟩
      have hsub : ∀ x ∈ powModList p g (p - 1), x ∈ eraseOne d allPos := by
        intro x hx
        rcases (mem_powModList_iff p g (p - 1) x).mp hx with ⟨i, _, rfl⟩
        have hcop_x : Nat.gcd (g ^ i % p) p = 1 := by
          rw [← Nat.gcd_rec p (g ^ i), Nat.gcd_comm]
          exact coprime_pow_left hcop_g
        have hx_pos : 1 ≤ g ^ i % p := by
          apply Classical.byContradiction
          intro h0
          have hzero : g ^ i % p = 0 := by omega
          rw [hzero, Nat.gcd_zero_left] at hcop_x
          omega
        have hx_lt : g ^ i % p < p := Nat.mod_lt _ (by omega)
        have hx_mem : g ^ i % p ∈ allPos := by
          simp only [allPos, List.mem_map, List.mem_range]
          exact ⟨g ^ i % p - 1, by omega, by omega⟩
        have hx_ned : g ^ i % p ≠ d := by
          intro hEq
          have hd_gcd : d ∣ Nat.gcd (g ^ i % p) p := by
            rw [hEq]; exact Nat.dvd_gcd (Nat.dvd_refl d) hdp
          rw [hcop_x] at hd_gcd
          have := Nat.le_of_dvd (by omega) hd_gcd
          omega
        exact mem_eraseOne_of_ne hx_mem hx_ned
      have hlen_le := noDup_length_le_of_subset (hNoDup (p - 1) (Nat.le_refl _)) hsub
      have hlen_er := eraseOne_length_of_mem hd_mem
      have hlen_all : allPos.length = p - 1 := by simp [allPos]
      rw [powModList_length] at hlen_le
      omega

/-- **Tight Pratt Certificate Size Bound**: For EVERY valid Pratt certificate `c` of `p`,
    `2 * 2^(c.nodeCount) ≤ p * p`. -/
theorem PrattCert.two_mul_pow_nodeCount_le (c : PrattCert) (n : Nat) (h : c.Valid n) :
    2 * 2 ^ c.nodeCount ≤ n * n := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    cases c with
    | two =>
      unfold PrattCert.Valid at h
      subst h
      decide
    | witness p g factors =>
      have hp_prime : IsPrime n := PrattCert.sound (.witness p g factors) n h
      unfold PrattCert.Valid at h
      rcases h with ⟨hnp, hp2, _, _, _, hprod, hfacs⟩
      subst n
      have hchild : ∀ q cq, factors.Mem q cq → 2 * 2 ^ cq.nodeCount ≤ q * q := by
        intro q cq hmem
        have hq_in : q ∈ factors.primes := (factors.mem_primes_iff q).mpr ⟨cq, hmem⟩
        have hq_dvd : q ∣ p - 1 := hprod ▸ mem_dvd_listProd hq_in
        have hq_lt : q < p := by have := Nat.le_of_dvd (by omega) hq_dvd; omega
        exact ih q hq_lt cq (factors.allValid_mem hfacs hmem).1
      have hprod_bound := PrattFactors.two_mul_pow_list_le factors hchild
      rw [hprod] at hprod_bound
      unfold PrattCert.nodeCount
      rw [Nat.pow_add, Nat.pow_one]
      by_cases hlen2 : 2 ≤ factors.length
      · have h4 : 4 ≤ 2 ^ factors.length := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ factors.length := Nat.pow_le_pow_right (by omega) hlen2
        have h1 : 2 * (2 * 2 ^ factors.nodeCountSum) ≤
                  2 ^ factors.length * 2 ^ factors.nodeCountSum := by
          have : 2 * (2 * 2 ^ factors.nodeCountSum) = 4 * 2 ^ factors.nodeCountSum := by omega
          rw [this]
          exact Nat.mul_le_mul_right _ h4
        have hsq : (p - 1) * (p - 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
        omega
      · cases factors with
        | nil =>
          simp [PrattFactors.primes, listProd] at hprod
          omega
        | cons q cq rest =>
          cases rest with
          | cons _ _ _ => simp [PrattFactors.length] at hlen2
          | nil =>
            simp only [PrattFactors.primes, PrattFactors.nodeCountSum, listProd,
                       Nat.mul_one, Nat.add_zero] at hprod ⊢
            have hq_prime : IsPrime q := PrattCert.sound cq q (hfacs.1)
            have h2_not_dvd_p : ¬ (2 ∣ p) := by
              intro h2p
              rcases hp_prime.2 2 h2p with h1 | h2eq <;> omega
            have h2_dvd_q : 2 ∣ q := by rw [hprod]; omega
            have hq_eq2 : q = 2 := by
              rcases hq_prime.2 2 h2_dvd_q with h1 | h2eq
              · omega
              · exact h2eq.symm
            have hp_eq3 : p = 3 := by omega
            have hqc_bound := hchild q cq (Or.inl ⟨rfl, rfl⟩)
            rw [hq_eq2] at hqc_bound
            rw [hp_eq3]
            omega

/-- Corollary: every valid Pratt certificate for `p` has strictly fewer than `2 * bitLen p` nodes. -/
theorem PrattCert.nodeCount_lt_two_bitLen {c : PrattCert} {p : Nat} (h : c.Valid p) :
    c.nodeCount < 2 * bitLen p := by
  have h1 := c.two_mul_pow_nodeCount_le p h
  have h2 : p < 2 ^ bitLen p := lt_two_pow_bitLen p
  have h3 : p * p < 2 ^ bitLen p * 2 ^ bitLen p := Nat.mul_lt_mul'' h2 h2
  rw [← Nat.pow_add] at h3
  have h4 : 2 ^ (c.nodeCount + 1) < 2 ^ (bitLen p + bitLen p) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    omega
  apply Classical.byContradiction
  intro hge
  have hpow : 2 ^ (bitLen p + bitLen p) ≤ 2 ^ (c.nodeCount + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-!
  ## 4. Polynomials over `ℤ/pℤ`, Lagrange's Root Bound, and Gauss's Primitive Root Theorem
-/

/-- Evaluate a polynomial `cs` (LSB-first coefficient list `c₀ + c₁ x + ...`) at `x` modulo `p`. -/
def polyEvalMod (p : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => (c + x * polyEvalMod p cs x) % p

/-- Synthetic division (Horner quotient) of `f(X)` by `(X - r)` modulo `p`,
    returning `(quotient, remainder = f(r) % p)` with quotient length `cs.length - 1`. -/
def polyDivLinearMod (p r : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | [c] => ([], c % p)
  | c :: d :: ds =>
    let res := polyDivLinearMod p r (d :: ds)
    (res.2 :: res.1, (c + r * res.2) % p)

theorem polyDivLinearMod_length (p r : Nat) (cs : List Nat) :
    (polyDivLinearMod p r cs).1.length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons d ds =>
      simp only [polyDivLinearMod, List.length_cons, ih]
      omega

theorem polyDivLinearMod_rem (p r : Nat) (cs : List Nat) :
    (polyDivLinearMod p r cs).2 = polyEvalMod p cs r := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => simp [polyDivLinearMod, polyEvalMod]
    | cons d ds =>
      simp only [polyDivLinearMod, polyEvalMod, ih]

theorem polyDivLinearMod_getLast (p r : Nat) (hp : 2 ≤ p) (cs : List Nat)
    (hlen : 2 ≤ cs.length) (hlast : cs.getLast? = some 1) :
    (polyDivLinearMod p r cs).1.getLast? = some 1 := by
  induction cs with
  | nil => simp at hlen
  | cons c rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons d ds =>
      cases ds with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        simp [polyDivLinearMod, Nat.mod_eq_of_lt (by omega : 1 < p)]
      | cons e es =>
        have hlen' : 2 ≤ (d :: e :: es).length := by simp
        have hlast' : (d :: e :: es).getLast? = some 1 := by
          simpa [List.getLast?_cons_cons] using hlast
        have hih := ih hlen' hlast'
        unfold polyDivLinearMod
        dsimp only
        cases hq : (polyDivLinearMod p r (d :: e :: es)).1 with
        | nil =>
          have hqlen := polyDivLinearMod_length p r (d :: e :: es)
          rw [hq] at hqlen
          simp at hqlen
        | cons q0 qs =>
          rw [hq] at hih
          simpa [List.getLast?_cons_cons] using hih

/-- Remainder theorem modulo `p`:
    `f(x) ≡ (x - r) * q(x) + f(r) (mod p)`, written without subtraction as
    `(f(x) + r * q(x)) % p = (x * q(x) + f(r)) % p`. -/
theorem polyDivLinearMod_identity (p r x : Nat) (cs : List Nat) :
    let qr := polyDivLinearMod p r cs
    (polyEvalMod p cs x + r * polyEvalMod p qr.1 x) % p =
    (x * polyEvalMod p qr.1 x + qr.2) % p := by
  induction cs with
  | nil =>
    simp [polyDivLinearMod, polyEvalMod]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp [polyDivLinearMod, polyEvalMod]
    | cons d ds =>
      unfold polyDivLinearMod polyEvalMod
      dsimp only at ih ⊢
      let q := polyEvalMod p (polyDivLinearMod p r (d :: ds)).1 x
      let rem := (polyDivLinearMod p r (d :: ds)).2
      let ev := polyEvalMod p (d :: ds) x
      have hL : ((c + x * ev) % p + r * ((rem + x * q) % p)) % p =
                (c + r * rem + x * (ev + r * q)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod r, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have harith : c + x * ev + r * (rem + x * q) = c + r * rem + x * (ev + r * q) := by
          rw [Nat.mul_add, Nat.mul_add]
          have : r * (x * q) = x * (r * q) := by simp [Nat.mul_left_comm]
          omega
        rw [harith]
      have hR : (x * ((rem + x * q) % p) + (c + r * rem) % p) % p =
                (c + r * rem + x * (x * q + rem)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have harith : x * (rem + x * q) + (c + r * rem) = c + r * rem + x * (x * q + rem) := by
          rw [Nat.add_comm rem (x * q), Nat.add_comm]
        rw [harith]
      rw [hL, hR]
      rw [Nat.add_mod (c + r * rem), Nat.mul_mod x (ev + r * q), ih, ← Nat.mul_mod, ← Nat.add_mod]

/-- **Lagrange's Root Bound**: Any monic polynomial of degree `d` over `ℤ/pℤ` (`p` prime)
    has at most `d` distinct roots in `{0, ..., p - 1}`. -/
theorem monic_roots_le_deg {p : Nat} (hp : IsPrime p) :
    ∀ (d : Nat) (cs : List Nat) (roots : List Nat),
      cs.length = d + 1 → cs.getLast? = some 1 →
      NoDup roots → (∀ x ∈ roots, x < p ∧ polyEvalMod p cs x = 0) →
      roots.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro cs roots hlen hlast _ hroots
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        cases roots with
        | nil => simp
        | cons r rs =>
          have ⟨_, hr0⟩ := hroots r (List.mem_cons_self ..)
          simp [polyEvalMod, Nat.mod_eq_of_lt (by have := hp.1; omega : 1 < p)] at hr0
  | succ d ih =>
    intro cs roots hlen hlast hND hroots
    cases roots with
    | nil => simp
    | cons r rest =>
      rcases hND with ⟨hr_not, hrest_ND⟩
      have ⟨hr_lt, hr_root⟩ := hroots r (List.mem_cons_self ..)
      let qr := polyDivLinearMod p r cs
      have hq_len : qr.1.length = d + 1 := by
        dsimp only [qr]
        rw [polyDivLinearMod_length, hlen]
        omega
      have hq_last : qr.1.getLast? = some 1 :=
        polyDivLinearMod_getLast p r hp.1 cs (by omega) hlast
      have hq_rem : qr.2 = 0 := by
        dsimp only [qr]
        rw [polyDivLinearMod_rem]
        exact hr_root
      have hrest_roots : ∀ x ∈ rest, x < p ∧ polyEvalMod p qr.1 x = 0 := by
        intro x hx
        have ⟨hx_lt, hx_root⟩ := hroots x (List.mem_cons_of_mem r hx)
        refine ⟨hx_lt, ?_⟩
        have hx_ne : x ≠ r := fun hEq => hr_not (hEq ▸ hx)
        have hid := polyDivLinearMod_identity p r x cs
        dsimp only at hid
        rw [hx_root, hq_rem, Nat.zero_add, Nat.add_zero] at hid
        have hqx_lt : polyEvalMod p qr.1 x < p := by
          cases hq_eq : qr.1 with
          | nil => rw [hq_eq] at hq_len; simp at hq_len
          | cons q0 qs => exact Nat.mod_lt _ (by have := hp.1; omega)
        have hdvd_prod : p ∣ natDist x r * polyEvalMod p qr.1 x := by
          unfold natDist
          split
          · rename_i hrx
            have hle : r * polyEvalMod p qr.1 x ≤ x * polyEvalMod p qr.1 x :=
              Nat.mul_le_mul_right _ hrx
            rw [Nat.sub_mul]
            exact Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hle).mp hid.symm)
          · rename_i hnot
            have hxr : x ≤ r := by omega
            have hle : x * polyEvalMod p qr.1 x ≤ r * polyEvalMod p qr.1 x :=
              Nat.mul_le_mul_right _ hxr
            rw [Nat.sub_mul]
            exact Nat.dvd_of_mod_eq_zero ((mod_eq_mod_iff_sub_mod_eq_zero hle).mp hid)
        have hdist_pos : 0 < natDist x r := by unfold natDist; split <;> omega
        have hdist_lt : natDist x r < p := by unfold natDist; split <;> omega
        have hnot_dvd_dist : ¬ (p ∣ natDist x r) := by
          intro hdvd
          have := Nat.le_of_dvd hdist_pos hdvd
          omega
        rcases hp.dvd_mul hdvd_prod with h1 | h2
        · exact absurd h1 hnot_dvd_dist
        · have := Nat.mod_eq_zero_of_dvd h2
          rwa [Nat.mod_eq_of_lt hqx_lt] at this
      have hrest_le := ih qr.1 rest hq_len hq_last hrest_ND hrest_roots
      simp only [List.length_cons]
      omega

/-- Evaluate `(p - 1) + 0*X + ... + 0*X^(d-1) + 1*X^d` modulo `p`. -/
def xPowMinusOne (p d : Nat) : List Nat :=
  (p - 1) :: List.replicate (d - 1) 0 ++ [1]

theorem polyEvalMod_zeros_one (p k x : Nat) :
    polyEvalMod p (List.replicate k 0 ++ [1]) x = x ^ k % p := by
  induction k with
  | zero => simp [polyEvalMod, Nat.pow_zero]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, polyEvalMod, Nat.zero_add, ih]
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem xPowMinusOne_root_of_pow_eq_one {p d x : Nat} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (heq : x ^ d % p = 1) : polyEvalMod p (xPowMinusOne p d) x = 0 := by
  unfold xPowMinusOne
  simp only [List.cons_append, polyEvalMod, polyEvalMod_zeros_one]
  have h1 : (p - 1 + x * (x ^ (d - 1) % p)) % p = (p - 1 + x ^ d) % p := by
    have hmul_mod : (x * (x ^ (d - 1) % p)) % p = (x * x ^ (d - 1)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, hmul_mod, ← Nat.add_mod]
    have hpow : x * x ^ (d - 1) = x ^ d := by
      have hd1 : d = (d - 1) + 1 := by omega
      have hstep : x ^ ((d - 1) + 1) = x ^ (d - 1) * x := Nat.pow_succ x (d - 1)
      rw [← hd1, Nat.mul_comm] at hstep
      exact hstep.symm
    rw [hpow]
  rw [h1, Nat.add_mod, heq, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  have : p - 1 + 1 = p := by omega
  rw [this, Nat.mod_self]

theorem xPowMinusOne_length {p d : Nat} (hd : 1 ≤ d) :
    (xPowMinusOne p d).length = d + 1 := by
  unfold xPowMinusOne
  simp
  omega

theorem xPowMinusOne_getLast (p d : Nat) :
    (xPowMinusOne p d).getLast? = some 1 := by
  unfold xPowMinusOne
  exact getLast?_append_singleton ((p - 1) :: List.replicate (d - 1) 0) 1

/-- For prime `p` and `1 ≤ d < p - 1`, there exists `a ∈ {1, ..., p - 1}` with `a^d % p ≠ 1`. -/
theorem exists_pow_mod_ne_one {p d : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) (hd_lt : d < p - 1) :
    ∃ a : Nat, 1 ≤ a ∧ a < p ∧ a ^ d % p ≠ 1 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ (List.range (p - 1)).map (· + 1), x < p ∧ polyEvalMod p (xPowMinusOne p d) x = 0 := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    refine ⟨by omega, ?_⟩
    apply xPowMinusOne_root_of_pow_eq_one hp.1 hd1
    apply Classical.byContradiction
    intro hne
    exact hno ⟨i + 1, by omega, by omega, hne⟩
  have hND : NoDup ((List.range (p - 1)).map (· + 1)) := by
    have hrange_nd : ∀ m, NoDup (List.range m) := by
      intro m
      induction m with
      | zero => trivial
      | succ m ihm =>
        rw [List.range_succ]
        have hsing : NoDup [m] := ⟨by simp, trivial⟩
        apply noDup_append ihm hsing
        intro x hx hmem
        simp only [List.mem_range] at hx
        simp only [List.mem_singleton] at hmem
        omega
    exact noDup_map_inj (fun _ _ h => by omega) (hrange_nd (p - 1))
  have hle := monic_roots_le_deg hp d (xPowMinusOne p d) ((List.range (p - 1)).map (· + 1))
    (xPowMinusOne_length hd1) (xPowMinusOne_getLast p d) hND hall
  simp at hle
  omega

/-- Prime-power order element: for prime `p`, prime `q`, and `e ≥ 1` with `q^e ∣ p - 1`,
    there exists `b` with `1 ≤ b < p` and exact multiplicative order `q^e` modulo `p`. -/
theorem exists_elem_of_prime_pow_order {p q e : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (he : 1 ≤ e) (hdvd : q ^ e ∣ p - 1) :
    ∃ b : Nat, 1 ≤ b ∧ b < p ∧
      b ^ (q ^ e) % p = 1 ∧ (∀ j, 1 ≤ j → j < q ^ e → b ^ j % p ≠ 1) := by
  have hq_pos : 0 < q := by have := hq.1; omega
  have hqe_pos : 0 < q ^ e := Nat.pow_pos hq_pos
  have hqe_le : q ^ e ≤ p - 1 := Nat.le_of_dvd (by have := hp.1; omega) hdvd
  have hq_dvd_pred : q ∣ p - 1 := by
    have hq_dvd_qe : q ∣ q ^ e := by
      have he1 : e = (e - 1) + 1 := by omega
      rw [he1, Nat.pow_succ]
      exact Nat.dvd_mul_left q _
    exact Nat.dvd_trans hq_dvd_qe hdvd
  have hd_pos : 1 ≤ (p - 1) / q := Nat.div_pos (Nat.le_of_dvd (by have := hp.1; omega) hq_dvd_pred) hq_pos
  have hd_lt : (p - 1) / q < p - 1 := Nat.div_lt_self (by have := hp.1; omega) (by have := hq.1; omega)
  rcases exists_pow_mod_ne_one hp hd_pos hd_lt with ⟨a, ha1, hap, ha_ne⟩
  let b := a ^ ((p - 1) / q ^ e) % p
  have ha_ndvd : ¬ (p ∣ a) := by
    intro hpa
    have := Nat.le_of_dvd (by omega) hpa
    omega
  have hb_qe : b ^ (q ^ e) % p = 1 := by
    dsimp only [b]
    rw [pow_mod_eq_of_mod_eq (Nat.mod_mod _ p), ← Nat.pow_mul, Nat.div_mul_cancel hdvd]
    exact fermat_little hp ha_ndvd
  have hb_prev_ne : b ^ (q ^ (e - 1)) % p ≠ 1 := by
    dsimp only [b]
    rw [pow_mod_eq_of_mod_eq (Nat.mod_mod _ p), ← Nat.pow_mul]
    have hexp : (p - 1) / q ^ e * q ^ (e - 1) = (p - 1) / q := by
      rcases hdvd with ⟨k, hk⟩
      have h1 : (p - 1) / q ^ e = k := by
        rw [hk]; exact Nat.mul_div_cancel_left k hqe_pos
      have h2 : (p - 1) / q = k * q ^ (e - 1) := by
        have hqe_split : q ^ e = q * q ^ (e - 1) := by
          have he1 : e = (e - 1) + 1 := by omega
          have hstep : q ^ ((e - 1) + 1) = q ^ (e - 1) * q := Nat.pow_succ q (e - 1)
          rw [← he1, Nat.mul_comm] at hstep
          exact hstep
        rw [hk, hqe_split, Nat.mul_assoc, Nat.mul_comm (q ^ (e - 1)) k]
        exact Nat.mul_div_cancel_left _ hq_pos
      rw [h1, h2]
    rw [hexp]
    exact ha_ne
  have hm := modOrder_spec hqe_pos (by omega : q ^ e ≤ p) hb_qe
  dsimp only at hm
  rcases hm with ⟨hm_pos, _, hm_eq, hm_min⟩
  have hm_dvd : modOrder p b ∣ q ^ e :=
    modOrder_dvd_of_pow_eq_one hp.1 hm_pos hm_eq hm_min hb_qe
  have hdvd_prime_pow : ∀ (r m : Nat), m ∣ q ^ r → ∃ t ≤ r, m = q ^ t := by
    intro r
    induction r with
    | zero =>
      intro m hm0
      exact ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one hm0⟩
    | succ r ihr =>
      intro m hmr
      by_cases hqm : q ∣ m
      · rcases hqm with ⟨k, rfl⟩
        rw [Nat.pow_succ, Nat.mul_comm (q ^ r) q] at hmr
        have hk_dvd : k ∣ q ^ r := by
          rcases hmr with ⟨s, hs⟩
          rw [Nat.mul_assoc] at hs
          exact ⟨s, Nat.eq_of_mul_eq_mul_left hq_pos hs⟩
        rcases ihr k hk_dvd with ⟨t, htr, rfl⟩
        exact ⟨t + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      · have hm1 : m = 1 := by
          apply Classical.byContradiction
          intro hne
          have hqr_pos : 0 < q ^ (r + 1) := Nat.pow_pos hq_pos
          have hm_pos' : 0 < m := Nat.pos_of_dvd_of_pos hmr hqr_pos
          rcases exists_prime_dvd (by omega : 2 ≤ m) with ⟨s, hs, hsm⟩
          have hs_q : s ∣ q ^ (r + 1) := Nat.dvd_trans hsm hmr
          have hs_dvd_q : ∀ k, s ∣ q ^ k → s ∣ q := by
            intro k
            induction k with
            | zero =>
              intro h1
              simp only [Nat.pow_zero] at h1
              have := Nat.le_of_dvd (by omega) h1
              have := hs.1
              omega
            | succ k ihk =>
              intro hk
              rw [Nat.pow_succ] at hk
              rcases hs.dvd_mul hk with h1 | h2
              · exact ihk h1
              · exact h2
          rcases hq.2 s (hs_dvd_q (r + 1) hs_q) with h1 | hEq
          · have := hs.1; omega
          · subst hEq; exact hqm hsm
        exact ⟨0, Nat.zero_le _, hm1⟩
  rcases hdvd_prime_pow e (modOrder p b) hm_dvd with ⟨t, hte, ht_eq⟩
  have hte_eq : t = e := by
    apply Classical.byContradiction
    intro hne
    have ht_le : t ≤ e - 1 := by omega
    have hqt_dvd : q ^ t ∣ q ^ (e - 1) := by
      have ⟨d', hd'⟩ := Nat.exists_eq_add_of_le ht_le
      rw [hd', Nat.pow_add]
      exact Nat.dvd_mul_right _ _
    rcases hqt_dvd with ⟨s, hs⟩
    have h1 : b ^ (q ^ (e - 1)) % p = 1 := by
      rw [hs, Nat.pow_mul]
      exact pow_mod_eq_one_of_pow_eq_one hp.1 (ht_eq ▸ hm_eq)
    exact hb_prev_ne h1
  subst hte_eq
  have hb_pos : 1 ≤ b := by
    apply Classical.byContradiction
    intro h0
    have hb0 : b = 0 := by omega
    rw [hb0, Nat.zero_pow hqe_pos, Nat.zero_mod] at hb_qe
    omega
  have hb_lt : b < p := Nat.mod_lt _ (by have := hp.1; omega)
  refine ⟨b, hb_pos, hb_lt, hb_qe, ?_⟩
  intro j hj1 hjlt
  rw [← ht_eq] at hjlt
  exact hm_min j hj1 hjlt

/-- Helper: extract the maximum power `q^e` of a prime `q` dividing `m ≥ 1`, returning `(e, m / q^e)`. -/
def splitPrimePow (q m : Nat) : Nat × Nat :=
  if h : 2 ≤ q ∧ 0 < m ∧ q ∣ m then
    let res := splitPrimePow q (m / q)
    (res.1 + 1, res.2)
  else
    (0, m)
termination_by m
decreasing_by
  exact Nat.div_lt_self h.2.1 (by omega)

theorem splitPrimePow_spec {q m : Nat} (hq : IsPrime q) (hm : 1 ≤ m) :
    let res := splitPrimePow q m
    m = q ^ res.1 * res.2 ∧ ¬ (q ∣ res.2) ∧ 1 ≤ res.2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    unfold splitPrimePow
    by_cases hcond : 2 ≤ q ∧ 0 < m ∧ q ∣ m
    · rw [dite_eq_left hcond]
      dsimp only
      have hlt : m / q < m := Nat.div_lt_self (by omega) (by have := hq.1; omega)
      have hpos : 1 ≤ m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hcond.2.2) (by have := hq.1; omega)
      have hih := ih (m / q) hlt hpos
      dsimp only at hih
      rcases hih with ⟨heq, hndvd, hge1⟩
      refine ⟨?_, hndvd, hge1⟩
      calc
        m = q * (m / q) := (Nat.mul_div_cancel' hcond.2.2).symm
        _ = q * (q ^ (splitPrimePow q (m / q)).1 * (splitPrimePow q (m / q)).2) := congrArg (q * ·) heq
        _ = (q ^ (splitPrimePow q (m / q)).1 * q) * (splitPrimePow q (m / q)).2 := by
          rw [← Nat.mul_assoc, Nat.mul_comm q (q ^ _)]
        _ = q ^ ((splitPrimePow q (m / q)).1 + 1) * (splitPrimePow q (m / q)).2 := by
          rw [Nat.pow_succ]
    · rw [dite_eq_right hcond]
      dsimp only
      refine ⟨by simp, ?_, hm⟩
      intro hqm
      exact hcond ⟨hq.1, by omega, hqm⟩

/-- **Gauss's Primitive Root Theorem**: For every prime `p`, every divisor `m ∣ p - 1`
    has an element of exact multiplicative order `m` modulo `p` (in particular, `m = p - 1`). -/
theorem exists_elem_of_order_dvd {p : Nat} (hp : IsPrime p) :
    ∀ m : Nat, 1 ≤ m → m ∣ p - 1 →
      ∃ g : Nat, 1 ≤ g ∧ g < p ∧
        g ^ m % p = 1 ∧ (∀ j, 1 ≤ j → j < m → g ^ j % p ≠ 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hmdvd
    have hm_le_p : m ≤ p := by
      have := Nat.le_of_dvd (by have := hp.1; omega) hmdvd
      omega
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
      have hqe_dvd : q ^ e ∣ p - 1 := Nat.dvd_trans ⟨r, hm_eq⟩ hmdvd
      have hr_dvd : r ∣ p - 1 := Nat.dvd_trans ⟨q ^ e, by rw [Nat.mul_comm]; exact hm_eq⟩ hmdvd
      have hqe_ge2 : 2 ≤ q ^ e := by
        have : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right (by have := hq.1; omega) he1
        rw [Nat.pow_one] at this
        have := hq.1; omega
      have hr_lt : r < m := by
        calc r = 1 * r := (Nat.one_mul r).symm
          _ < q ^ e * r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = m := hm_eq.symm
      rcases exists_elem_of_prime_pow_order hp hq he1 hqe_dvd with ⟨x, _, _, hx_eq, hx_min⟩
      rcases ih r hr_lt hr1 hr_dvd with ⟨y, _, _, hy_eq, hy_min⟩
      have hcop : Nat.gcd (q ^ e) r = 1 := by
        have hq_cop : Nat.gcd q r = 1 := by
          rcases hq.2 (Nat.gcd q r) (Nat.gcd_dvd_left q r) with h1 | hEq
          · exact h1
          · exfalso
            have := Nat.gcd_dvd_right q r
            rw [hEq] at this
            exact hq_not_r this
        exact coprime_pow_left hq_cop
      have hqe_r_le : q ^ e * r ≤ p := by rw [← hm_eq]; exact hm_le_p
      have hord := modOrder_mul_of_coprime hp.1 (by omega) hr1 hqe_r_le hcop hx_eq hx_min hy_eq hy_min
      rw [← hm_eq] at hord
      have hxy_m : (x * y) ^ m % p = 1 := by
        rw [hm_eq, Nat.mul_pow, Nat.mul_mod]
        have hx1 : x ^ (q ^ e * r) % p = 1 := by
          rw [Nat.pow_mul]; exact pow_mod_eq_one_of_pow_eq_one hp.1 hx_eq
        have hy1 : y ^ (q ^ e * r) % p = 1 := by
          rw [Nat.mul_comm, Nat.pow_mul]; exact pow_mod_eq_one_of_pow_eq_one hp.1 hy_eq
        rw [hx1, hy1, Nat.mul_one, Nat.mod_eq_of_lt (by have := hp.1; omega)]
      have hmspec := modOrder_spec hm1 hm_le_p hxy_m
      dsimp only at hmspec
      rw [hord] at hmspec
      let g := (x * y) % p
      have hg_m : g ^ m % p = 1 := by
        dsimp only [g]
        rw [pow_mod_eq_of_mod_eq (Nat.mod_mod _ p)]
        exact hxy_m
      have hg_pos : 1 ≤ g := by
        apply Classical.byContradiction
        intro h0
        have hg0 : g = 0 := by omega
        rw [hg0, Nat.zero_pow (by omega), Nat.zero_mod] at hg_m
        omega
      refine ⟨g, hg_pos, Nat.mod_lt _ (by have := hp.1; omega), hg_m, ?_⟩
      intro j hj1 hjm
      dsimp only [g]
      rw [pow_mod_eq_of_mod_eq (Nat.mod_mod _ p)]
      exact hmspec.2.2.2 j hj1 hjm
    · have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      refine ⟨1, Nat.le_refl 1, by have := hp.1; omega, ?_, fun j hj1 hj2 => by omega⟩
      simp [Nat.mod_eq_of_lt (by have := hp.1; omega : 1 < p)]

/-- **Primitive Root Theorem**: Every prime `p` has a primitive root `g ∈ [1, p - 1]`. -/
theorem exists_primitive_root {p : Nat} (hp : IsPrime p) :
    ∃ g : Nat, 1 ≤ g ∧ g < p ∧
      g ^ (p - 1) % p = 1 ∧ (∀ j, 1 ≤ j → j < p - 1 → g ^ j % p ≠ 1) :=
  exists_elem_of_order_dvd hp (p - 1) (by have := hp.1; omega) (Nat.dvd_refl (p - 1))

/-!
  ## 5. Pratt Completeness Theorem
-/

/-- **Pratt Completeness Theorem**: Every prime `p` admits a valid Pratt primality certificate
    with strictly fewer than `2 * bitLen p` nodes. -/
theorem PrattCert.complete (p : Nat) (hp : IsPrime p) :
    ∃ c : PrattCert, c.Valid p ∧ c.nodeCount < 2 * bitLen p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hp2 : p = 2
    · subst hp2
      have hval : PrattCert.two.Valid 2 := by unfold PrattCert.Valid; rfl
      exact ⟨.two, hval, PrattCert.nodeCount_lt_two_bitLen hval⟩
    · have hp_gt2 : 2 < p := by have := hp.1; omega
      rcases exists_primitive_root hp with ⟨g, hg1, hgp, hferm, hmin⟩
      rcases exists_prime_factorization (p - 1) (by omega) with ⟨fs, hfs_prime, hfs_prod⟩
      have hbuild : ∀ (l : List Nat), (∀ q ∈ l, IsPrime q ∧ q < p ∧ q ∣ p - 1) →
          ∃ pf : PrattFactors,
            pf.primes = l ∧ pf.AllValidAndOrder p g := by
        intro l
        induction l with
        | nil =>
          intro _
          exact ⟨.nil, rfl, trivial⟩
        | cons q qs ihl =>
          intro hall
          have ⟨hq_prime, hq_lt, hq_dvd⟩ := hall q (List.mem_cons_self ..)
          rcases ih q hq_lt hq_prime with ⟨cq, hcq_val, _⟩
          rcases ihl (fun x hx => hall x (List.mem_cons_of_mem q hx)) with ⟨rest, hpr, hrest⟩
          refine ⟨.cons q cq rest, by simp [PrattFactors.primes, hpr], ?_⟩
          refine ⟨hcq_val, ?_, hrest⟩
          have hdiv_pos : 1 ≤ (p - 1) / q :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) (by have := hq_prime.1; omega)
          have hdiv_lt : (p - 1) / q < p - 1 :=
            Nat.div_lt_self (by omega) (by have := hq_prime.1; omega)
          exact hmin ((p - 1) / q) hdiv_pos hdiv_lt
      have hfs_cond : ∀ q ∈ fs, IsPrime q ∧ q < p ∧ q ∣ p - 1 := by
        intro q hq
        have hqp : IsPrime q := hfs_prime q hq
        have hqdvd : q ∣ p - 1 := hfs_prod ▸ mem_dvd_listProd hq
        have hqle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqdvd
        exact ⟨hqp, by omega, hqdvd⟩
      rcases hbuild fs hfs_cond with ⟨pf, hpf_primes, hpf_valid⟩
      have hvalid : (PrattCert.witness p g pf).Valid p := by
        unfold PrattCert.Valid
        exact ⟨rfl, hp_gt2, hg1, hgp, hferm, by rw [hpf_primes]; exact hfs_prod, hpf_valid⟩
      exact ⟨.witness p g pf, hvalid, PrattCert.nodeCount_lt_two_bitLen hvalid⟩

/-!
  ## 6. Polynomial-Size `NP ∩ coNP` Certificate Characterization of `DIV`
-/

/-- Positive (`NP`) certificate for `HasBoundedDivisor n k`: a divisor `d` with `1 < d ≤ k ∧ d ∣ n`. -/
def DivYesValid (n k d : Nat) : Prop :=
  1 < d ∧ d ≤ k ∧ d ∣ n

/-- **DIV ∈ NP (Certificate Form)**: `HasBoundedDivisor n k` holds iff there exists a valid
    divisor certificate `d` with linear bit-length `bitLen d ≤ bitLen k`. -/
theorem DIV_yes_cert_iff (n k : Nat) :
    HasBoundedDivisor n k ↔ ∃ d : Nat, DivYesValid n k d ∧ bitLen d ≤ bitLen k := by
  constructor
  · rintro ⟨d, hd1, hdk, hdn⟩
    exact ⟨d, ⟨hd1, hdk, hdn⟩, bitLen_mono hdk⟩
  · rintro ⟨d, ⟨hd1, hdk, hdn⟩, _⟩
    exact ⟨d, hd1, hdk, hdn⟩

/-- Negative (`coNP`) certificate for `¬ HasBoundedDivisor n k`:
    - `.trivialBound` when `k ≤ 1`,
    - `.unitInput` when `n = 1`,
    - `.primeFact factors` giving a complete prime factorization of `n ≥ 2` with Pratt
      primality certificates for every factor, all strictly exceeding `k`. -/
inductive DivNoCert where
  | trivialBound : DivNoCert
  | unitInput : DivNoCert
  | primeFact (factors : PrattFactors) : DivNoCert

def DivNoCert.totalNodes : DivNoCert → Nat
  | .trivialBound => 0
  | .unitInput => 0
  | .primeFact factors => factors.nodeCountSum

def PrattFactors.AllValidGt (k : Nat) : PrattFactors → Prop
  | .nil => True
  | .cons q c rest => c.Valid q ∧ k < q ∧ rest.AllValidGt k

theorem PrattFactors.allValidGt_mem {k q : Nat} {c : PrattCert} :
    ∀ {fs : PrattFactors}, fs.AllValidGt k → fs.Mem q c → c.Valid q ∧ k < q
  | .nil, _, hmem => by cases hmem
  | .cons q' c' rest, hall, hmem => by
    rcases hall with ⟨hc', hgt', hrest⟩
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · exact ⟨hc', hgt'⟩
    · exact PrattFactors.allValidGt_mem hrest hmem'

theorem PrattFactors.pow_nodeCountSum_le_of_allValidGt {k : Nat} :
    ∀ (fs : PrattFactors), fs.AllValidGt k →
      2 ^ fs.nodeCountSum ≤ listProd fs.primes * listProd fs.primes
  | .nil, _ => by
    simp [PrattFactors.nodeCountSum, PrattFactors.primes, listProd]
  | .cons q cq rest, ⟨hval, _, hrest⟩ => by
    have hhead := PrattCert.two_mul_pow_nodeCount_le cq q hval
    have hhead' : 2 ^ cq.nodeCount ≤ q * q := by omega
    have htail := PrattFactors.pow_nodeCountSum_le_of_allValidGt rest hrest
    simp only [PrattFactors.nodeCountSum, PrattFactors.primes, listProd, Nat.pow_add]
    calc
      2 ^ cq.nodeCount * 2 ^ rest.nodeCountSum
          ≤ (q * q) * (listProd rest.primes * listProd rest.primes) :=
            Nat.mul_le_mul hhead' htail
      _ = q * listProd rest.primes * (q * listProd rest.primes) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm]

def DivNoValid (n k : Nat) : DivNoCert → Prop
  | .trivialBound => k ≤ 1
  | .unitInput => n = 1
  | .primeFact factors =>
      2 ≤ n ∧ listProd factors.primes = n ∧ factors.AllValidGt k

/-- Tight logarithmic node bound for any valid `DivNoCert`: `cert.totalNodes ≤ 2 * bitLen n`. -/
theorem DivNoValid.totalNodes_le {n k : Nat} {cert : DivNoCert} (h : DivNoValid n k cert) :
    cert.totalNodes ≤ 2 * bitLen n := by
  cases cert with
  | trivialBound => simp [DivNoCert.totalNodes]
  | unitInput => simp [DivNoCert.totalNodes]
  | primeFact factors =>
    rcases h with ⟨hn2, hprod, hfacs⟩
    have hbound := PrattFactors.pow_nodeCountSum_le_of_allValidGt factors hfacs
    rw [hprod] at hbound
    have hlt_pow : n < 2 ^ bitLen n := lt_two_pow_bitLen n
    have hsq_lt : n * n < 2 ^ (bitLen n + bitLen n) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' hlt_pow hlt_pow
    dsimp only [DivNoCert.totalNodes]
    apply Classical.byContradiction
    intro hgt
    have hpow : 2 ^ (bitLen n + bitLen n) ≤ 2 ^ factors.nodeCountSum :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **DIV ∈ coNP (Pratt Certificate Soundness & Completeness)**:
    `¬ HasBoundedDivisor n k` holds iff there exists a valid Pratt-certified negative witness
    `cert : DivNoCert` whose total Pratt tree node count is at most `2 * bitLen n`
    (so its total bit encoding is `O((bitLen n)²)`). -/
theorem DIV_no_cert_iff (n k : Nat) :
    ¬ HasBoundedDivisor n k ↔
    ∃ cert : DivNoCert, DivNoValid n k cert ∧ cert.totalNodes ≤ 2 * bitLen n := by
  constructor
  · intro hnot
    by_cases hk1 : k ≤ 1
    · exact ⟨.trivialBound, hk1, by simp [DivNoCert.totalNodes]⟩
    · by_cases hn0 : n = 0
      · subst hn0
        exfalso
        exact hnot ⟨2, by omega, by omega, Nat.dvd_zero 2⟩
      · by_cases hn1 : n = 1
        · exact ⟨.unitInput, hn1, by simp [DivNoCert.totalNodes]⟩
        · have hn2 : 2 ≤ n := by omega
          rcases exists_prime_factorization n (by omega) with ⟨fs, hfs_prime, hfs_prod⟩
          have hbuild : ∀ (l : List Nat), (∀ q ∈ l, IsPrime q ∧ k < q) →
              ∃ pf : PrattFactors, pf.primes = l ∧ pf.AllValidGt k := by
            intro l
            induction l with
            | nil =>
              intro _
              exact ⟨.nil, rfl, trivial⟩
            | cons q qs ihl =>
              intro hall
              have ⟨hq_prime, hqk⟩ := hall q (List.mem_cons_self ..)
              rcases PrattCert.complete q hq_prime with ⟨cq, hcq_val, _⟩
              rcases ihl (fun x hx => hall x (List.mem_cons_of_mem q hx)) with ⟨rest, hpr, hrest⟩
              exact ⟨.cons q cq rest, by simp [PrattFactors.primes, hpr], ⟨hcq_val, hqk, hrest⟩⟩
          have hfs_gt : ∀ q ∈ fs, IsPrime q ∧ k < q := by
            intro q hq
            have hqp := hfs_prime q hq
            refine ⟨hqp, ?_⟩
            apply Classical.byContradiction
            intro hle
            have hqdvd : q ∣ n := hfs_prod ▸ mem_dvd_listProd hq
            exact hnot ⟨q, by have := hqp.1; omega, by omega, hqdvd⟩
          rcases hbuild fs hfs_gt with ⟨pf, hpf_primes, hpf_val⟩
          have hval : DivNoValid n k (.primeFact pf) :=
            ⟨hn2, by rw [hpf_primes]; exact hfs_prod, hpf_val⟩
          exact ⟨.primeFact pf, hval, hval.totalNodes_le⟩
  · rintro ⟨cert, hval, _⟩ hDiv
    cases cert with
    | trivialBound =>
      exact not_hasBoundedDivisor_le_one n hval hDiv
    | unitInput =>
      subst hval
      rcases hDiv with ⟨d, hd1, _, hdvd⟩
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    | primeFact factors =>
      rcases hval with ⟨_, hprod, hfacs⟩
      rcases (hasBoundedDivisor_iff_exists_prime n k).mp hDiv with ⟨p, hp, hpk, hpn⟩
      rw [← hprod] at hpn
      rcases hp.dvd_listProd hpn with ⟨q, hqmem, hpq⟩
      rcases (factors.mem_primes_iff q).mp hqmem with ⟨cq, hcq_mem⟩
      have ⟨hqc_val, hk_lt_q⟩ := factors.allValidGt_mem hfacs hcq_mem
      have hq_prime : IsPrime q := PrattCert.sound cq q hqc_val
      rcases hq_prime.2 p hpq with h1 | hEq
      · have := hp.1; omega
      · omega

end NeonLean
