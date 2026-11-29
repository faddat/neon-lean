/-
  NeonLean/WienerAttack.lean

  Formalization of Wiener's Small-Private-Exponent RSA Attack (1990):
  1. Pure Euclidean continued fractions (`cfQuotients`, `convergents`) and
     exact convergent evaluation (`evalCFPair`, `evalCFWithTail`).
  2. Exact determinant parity identity (`evalCFPair_det`), monotonicity (`evalCFPair_le`),
     and parity-adjustable continued fraction representation of any reduced fraction `k / d`.
  3. **Legendre's Theorem** (`legendre_convergent`):
     For all `a, b, k, d : ℕ` with `b > 0`, `d > 0`, `gcd(k, d) = 1`, and
       `2 * d * |a * d - b * k| < b`   (i.e. `|a/b - k/d| < 1 / (2 d²)`),
     the pair `(k, d)` appears in `convergents a b`.
  4. **Wiener's Small-Exponent RSA Break** (`wienerAttack_breaks_rsa`):
     For any balanced RSA key `(N, p, q, e)` with `q < p < 2 * q`, `e < φ(N)`,
     and private exponent `d` satisfying `81 * d^4 < N` (i.e. `d < (1/3) N^(1/4)`),
     `wienerAttack N e` deterministically recovers `(p, q, d)` and decrypts every
     message `m < N` by scanning the convergents of `e / N`.
-/

import NeonLean.Encoding
import NeonLean.Div
import NeonLean.Crypto
import NeonLean.WeakKeys

namespace NeonLean

/-!
  ## 1. Euclidean Continued Fractions & Convergents
-/

/-- Partial quotients `[c₀, c₁, ..., cₘ]` of the rational `a / b` (`b > 0`)
    computed by the Euclidean algorithm. -/
def cfQuotients (a b : Nat) : List Nat :=
  if _hb : b = 0 then []
  else (a / b) :: cfQuotients b (a % b)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

/-- All convergents `(pᵢ, qᵢ)` of the rational `a / b` (`b > 0`). -/
def convergents (a b : Nat) : List (Nat × Nat) :=
  if _hb : b = 0 then []
  else
    let q := a / b
    let r := a % b
    (q, 1) :: (convergents b r).map (fun pq => (q * pq.1 + pq.2, pq.1))
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

/-- Evaluate a continued-fraction quotient list `[c₀, c₁, ..., cₘ]` into its final
    convergent `(pₘ, qₘ)` and penultimate convergent `(p_{m-1}, q_{m-1})`, returned as
    `((pₘ, qₘ), (p_{m-1}, q_{m-1}))`. -/
def evalCFPair : List Nat → (Nat × Nat) × (Nat × Nat)
  | [] => ((1, 0), (0, 1))
  | c :: cs =>
    let res := evalCFPair cs
    ((c * res.1.1 + res.1.2, res.1.1), (c * res.2.1 + res.2.2, res.2.1))

/-- Evaluate a continued-fraction quotient list `[c₀, ..., cₘ]` with a tail `(u, v)`
    plugged into the bottom: computes `(u * pₘ + v * p_{m-1}, u * qₘ + v * q_{m-1})`. -/
def evalCFWithTail : List Nat → Nat → Nat → Nat × Nat
  | [], u, v => (u, v)
  | c :: cs, u, v =>
    let ab := evalCFWithTail cs u v
    (c * ab.1 + ab.2, ab.1)

theorem evalCFWithTail_eq_linear (cs : List Nat) (u v : Nat) :
    evalCFWithTail cs u v =
      (u * (evalCFPair cs).1.1 + v * (evalCFPair cs).2.1,
       u * (evalCFPair cs).1.2 + v * (evalCFPair cs).2.2) := by
  induction cs with
  | nil =>
    simp [evalCFPair, evalCFWithTail]
  | cons c cs ih =>
    unfold evalCFPair evalCFWithTail
    dsimp only at ih ⊢
    rw [ih]
    dsimp only
    apply Prod.ext
    · rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h1 : c * (u * (evalCFPair cs).1.1) = u * (c * (evalCFPair cs).1.1) := by
        rw [Nat.mul_left_comm]
      have h2 : c * (v * (evalCFPair cs).2.1) = v * (c * (evalCFPair cs).2.1) := by
        rw [Nat.mul_left_comm]
      rw [h1, h2]
      omega
    · rfl

/-- Exact determinant parity law for `evalCFPair cs`:
    - If `cs.length % 2 = 0`: `p * q' = p' * q + 1`.
    - If `cs.length % 2 = 1`: `p' * q = p * q' + 1`. -/
theorem evalCFPair_det (cs : List Nat) :
    let p := (evalCFPair cs).1.1
    let q := (evalCFPair cs).1.2
    let p' := (evalCFPair cs).2.1
    let q' := (evalCFPair cs).2.2
    (cs.length % 2 = 0 → p * q' = p' * q + 1) ∧
    (cs.length % 2 = 1 → p' * q = p * q' + 1) := by
  induction cs with
  | nil =>
    simp [evalCFPair]
  | cons c cs ih =>
    rcases ih with ⟨heven, hodd⟩
    unfold evalCFPair
    simp only [List.length_cons]
    generalize hp_eq : (evalCFPair cs).1.1 = p at heven hodd ⊢
    generalize hq_eq : (evalCFPair cs).1.2 = q at heven hodd ⊢
    generalize hp'_eq : (evalCFPair cs).2.1 = p' at heven hodd ⊢
    generalize hq'_eq : (evalCFPair cs).2.2 = q' at heven hodd ⊢
    have hmul1 : (c * p + q) * p' = c * (p * p') + q * p' := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hmul2 : (c * p' + q') * p = c * (p * p') + p * q' := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm p' p, Nat.mul_comm q' p]
    constructor
    · intro h0
      have h1 : cs.length % 2 = 1 := by omega
      have hdet := hodd h1
      rw [hmul1, hmul2, Nat.mul_comm q p']
      omega
    · intro h1
      have h0 : cs.length % 2 = 0 := by omega
      have hdet := heven h0
      rw [hmul1, hmul2, Nat.mul_comm q p']
      omega

/-- Monotonicity of convergent denominators: for every nonempty `cs` with `∀ c ∈ cs.tail, 1 ≤ c`,
    the penultimate denominator `q'` satisfies `q' ≤ q`. -/
theorem evalCFPair_den_le :
    ∀ (cs : List Nat), cs ≠ [] → (∀ c ∈ cs.tail, 1 ≤ c) →
      (evalCFPair cs).2.2 ≤ (evalCFPair cs).1.2 := by
  have hall : ∀ (l : List Nat), l ≠ [] → (∀ c ∈ l, 1 ≤ c) →
      (evalCFPair l).2.1 ≤ (evalCFPair l).1.1 ∧ (evalCFPair l).2.2 ≤ (evalCFPair l).1.2 := by
    intro l
    induction l with
    | nil =>
      intro hne _
      exact absurd rfl hne
    | cons c rest ih =>
      intro _ hpos
      have hc1 : 1 ≤ c := hpos c (List.mem_cons_self ..)
      cases rest with
      | nil =>
        simp [evalCFPair]
        omega
      | cons d ds =>
        have ⟨hp, hq⟩ := ih (by simp) (fun x hx => hpos x (List.mem_cons_of_mem c hx))
        unfold evalCFPair
        dsimp only
        refine ⟨?_, hp⟩
        have hmul : c * (evalCFPair (d :: ds)).2.1 ≤ c * (evalCFPair (d :: ds)).1.1 :=
          Nat.mul_le_mul_left c hp
        omega
  intro cs hne htail
  cases cs with
  | nil => exact absurd rfl hne
  | cons c rest =>
    cases rest with
    | nil => simp [evalCFPair]
    | cons d ds =>
      unfold evalCFPair
      dsimp only
      exact (hall (d :: ds) (by simp) htail).1

/-- Strict prefix-embedding theorem: if `cs ≠ []`, `∀ c ∈ cs.tail, 1 ≤ c`, and `0 < v < u`,
    then `(evalCFPair cs).1` belongs to `convergents a b` where `(a, b) = evalCFWithTail cs u v`. -/
theorem evalCFPair_mem_convergents_of_lt :
    ∀ (cs : List Nat) (u v : Nat),
      cs ≠ [] →
      (∀ c ∈ cs.tail, 1 ≤ c) →
      0 < v → v < u →
      let ab := evalCFWithTail cs u v
      (evalCFPair cs).1 ∈ convergents ab.1 ab.2 := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ hne _ _ _
    exact absurd rfl hne
  | cons c rest ih =>
    intro u v _ htail hv_pos hv_lt
    cases rest with
    | nil =>
      simp only [evalCFWithTail, evalCFPair, Nat.mul_one, Nat.add_zero]
      unfold convergents
      rw [dite_eq_right (by omega : ¬ u = 0)]
      dsimp only
      have hdiv : (c * u + v) / u = c := by
        rw [Nat.mul_comm c u, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv_lt, Nat.add_zero]
      rw [hdiv]
      exact List.mem_cons_self ..
    | cons c' rest' =>
      have htail' : ∀ x ∈ rest', 1 ≤ x := fun x hx =>
        htail x (List.mem_cons_of_mem c' hx)
      have hih := ih u v (by simp) htail' hv_pos hv_lt
      -- Prove `0 < b' < a'` for `(a', b') = evalCFWithTail (c' :: rest') u v`.
      have hab_lt : ∀ (l : List Nat), l ≠ [] → (∀ x ∈ l, 1 ≤ x) →
          0 < (evalCFWithTail l u v).2 ∧ (evalCFWithTail l u v).2 < (evalCFWithTail l u v).1 := by
        intro l
        induction l with
        | nil => intro hne; exact absurd rfl hne
        | cons d ds ihl =>
          intro _ hall
          have hd1 : 1 ≤ d := hall d (List.mem_cons_self ..)
          cases ds with
          | nil =>
            simp only [evalCFWithTail]
            have hdu : u ≤ d * u := Nat.le_mul_of_pos_left u hd1
            omega
          | cons d' ds' =>
            have ⟨hy_pos, hy_lt⟩ := ihl (by simp) (fun z hz => hall z (List.mem_cons_of_mem d hz))
            have hstep : evalCFWithTail (d :: d' :: ds') u v =
                (d * (evalCFWithTail (d' :: ds') u v).1 + (evalCFWithTail (d' :: ds') u v).2,
                 (evalCFWithTail (d' :: ds') u v).1) := rfl
            rw [hstep]
            dsimp only
            have hdx : (evalCFWithTail (d' :: ds') u v).1 ≤ d * (evalCFWithTail (d' :: ds') u v).1 :=
              Nat.le_mul_of_pos_left _ hd1
            omega
      have ⟨hb'_pos, hb'_lt⟩ := hab_lt (c' :: rest') (by simp) htail
      dsimp only at hih ⊢
      unfold evalCFWithTail evalCFPair
      dsimp only
      let a' := (evalCFWithTail (c' :: rest') u v).1
      let b' := (evalCFWithTail (c' :: rest') u v).2
      unfold convergents
      rw [dite_eq_right (by omega : ¬ a' = 0)]
      dsimp only
      have hdiv : (c * a' + b') / a' = c := by
        rw [Nat.mul_comm c a', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb'_lt, Nat.add_zero]
      have hmod : (c * a' + b') % a' = b' := by
        rw [Nat.mul_comm c a', Nat.mul_add_mod, Nat.mod_eq_of_lt hb'_lt]
      rw [hdiv, hmod]
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨(evalCFPair (c' :: rest')).1, hih, rfl⟩

/-- The reduced fraction `(a / gcd(a, b), b / gcd(a, b))` always appears in `convergents a b`. -/
theorem reduced_mem_convergents (a b : Nat) (hb : 0 < b) :
    (a / Nat.gcd a b, b / Nat.gcd a b) ∈ convergents a b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold convergents
    rw [dite_eq_right (by omega : ¬ b = 0)]
    dsimp only
    by_cases hr : a % b = 0
    · have hba : b ∣ a := Nat.dvd_of_mod_eq_zero hr
      have hg : Nat.gcd a b = b := by
        rw [Nat.gcd_comm]
        exact Nat.gcd_eq_left hba
      rw [hg, Nat.div_self hb]
      exact List.mem_cons_self ..
    · have hr_pos : 0 < a % b := Nat.pos_of_ne_zero hr
      have hr_lt : a % b < b := Nat.mod_lt a hb
      have hih := ih (a % b) hr_lt b hr_pos
      have hg_eq : Nat.gcd b (a % b) = Nat.gcd a b := by
        rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm]
      rw [hg_eq] at hih
      apply List.mem_cons_of_mem
      rw [List.mem_map]
      refine ⟨(b / Nat.gcd a b, (a % b) / Nat.gcd a b), hih, ?_⟩
      apply Prod.ext
      · have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
        have hg_a : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
        have hg_b : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
        have hg_r : Nat.gcd a b ∣ a % b := by
          have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
          have hsub : a % b = a - b * (a / b) := by omega
          rw [hsub]
          exact Nat.dvd_sub hg_a (Nat.dvd_trans hg_b (Nat.dvd_mul_right b _))
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        rw [Nat.mul_add, Nat.mul_div_cancel' hg_r, Nat.mul_div_cancel' hg_a,
            ← Nat.mul_assoc, Nat.mul_comm (Nat.gcd a b) (a / b),
            Nat.mul_assoc, Nat.mul_div_cancel' hg_b, Nat.mul_comm (a / b) b]
        exact Nat.div_add_mod a b
      · rfl

/-!
  ## 2. Parity-Adjustable Continued Fraction Representation & Legendre's Theorem
-/

/-- Evaluation of `cfQuotients k d` recovers `(k, d)` whenever `d > 0` and `gcd(k, d) = 1`,
    with all tail quotients `≥ 1` and last quotient `≥ 2` whenever length `≥ 2`. -/
theorem cfQuotients_spec (k d : Nat) (hd : 0 < d) (hcop : Nat.gcd k d = 1) :
    let cs := cfQuotients k d
    cs ≠ [] ∧
    (evalCFPair cs).1 = (k, d) ∧
    (∀ c ∈ cs.tail, 1 ≤ c) ∧
    (2 ≤ cs.length → ∃ init last, cs = init ++ [last] ∧ 2 ≤ last) := by
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    unfold cfQuotients
    rw [dite_eq_right (by omega : ¬ d = 0)]
    dsimp only
    by_cases hr : k % d = 0
    · have hdk : d ∣ k := Nat.dvd_of_mod_eq_zero hr
      have hd1 : d = 1 := by
        have hg : Nat.gcd k d = d := by rw [Nat.gcd_comm]; exact Nat.gcd_eq_left hdk
        omega
      subst hd1
      have hr0 : k % 1 = 0 := Nat.mod_one k
      have hcf0 : cfQuotients 1 0 = [] := by unfold cfQuotients; simp
      rw [hr0, hcf0, Nat.div_one]
      refine ⟨by simp, by simp [evalCFPair], (fun _ h => by cases h), (fun h => by simp at h)⟩
    · have hr_pos : 0 < k % d := Nat.pos_of_ne_zero hr
      have hr_lt : k % d < d := Nat.mod_lt k hd
      have hcop' : Nat.gcd d (k % d) = 1 := by
        rw [Nat.gcd_comm d (k % d), ← Nat.gcd_rec d k, Nat.gcd_comm]; exact hcop
      have hih := ih (k % d) hr_lt d hr_pos hcop'
      dsimp only at hih
      rcases hih with ⟨hne', heval', htail', hlast'⟩
      have hd_div_r : 1 ≤ d / (k % d) := Nat.div_pos (by omega) hr_pos
      refine ⟨by simp, ?_, ?_, ?_⟩
      · unfold evalCFPair
        dsimp only
        rw [heval']
        dsimp only
        apply Prod.ext
        · rw [Nat.mul_comm (k / d) d]
          exact Nat.div_add_mod k d
        · rfl
      · intro c hc
        cases hcf : cfQuotients d (k % d) with
        | nil => exact absurd hcf hne'
        | cons q1 qs =>
          rw [hcf] at hc htail'
          simp only [List.tail_cons, List.mem_cons] at hc
          rcases hc with rfl | hmem
          · have hc_eq : c = d / (k % d) := by
              unfold cfQuotients at hcf
              rw [dite_eq_right (by omega : ¬ k % d = 0)] at hcf
              injection hcf with hhead _
              exact hhead.symm
            omega
          · exact htail' c hmem
      · intro _
        cases hcf : cfQuotients d (k % d) with
        | nil => exact absurd hcf hne'
        | cons q1 qs =>
          cases qs with
          | nil =>
            -- `cfQuotients d (k % d) = [q1]`, so `d % (k % d) = 0` and `k % d < d`, hence `q1 = d / (k % d) ≥ 2`!
            have hq1 : q1 = d / (k % d) := by
              unfold cfQuotients at hcf
              rw [dite_eq_right (by omega : ¬ k % d = 0)] at hcf
              injection hcf with hhead _
              exact hhead.symm
            have hq1_ge2 : 2 ≤ q1 := by
              rw [hq1]
              have hr_dvd_d : k % d ∣ d := by
                unfold cfQuotients at hcf
                rw [dite_eq_right (by omega : ¬ k % d = 0)] at hcf
                injection hcf with _ htail_nil
                by_cases hrem0 : d % (k % d) = 0
                · exact Nat.dvd_of_mod_eq_zero hrem0
                · unfold cfQuotients at htail_nil
                  rw [dite_eq_right hrem0] at htail_nil
                  cases htail_nil
              rcases hr_dvd_d with ⟨m, hm⟩
              have hm2 : 2 ≤ m := by
                apply Classical.byContradiction
                intro hlt
                have : m = 0 ∨ m = 1 := by omega
                rcases this with rfl | rfl <;> simp at hm <;> omega
              have hdiv_eq : d / (k % d) = m := by
                rw [← Nat.mul_div_cancel_left m hr_pos]
                exact congrArg (· / (k % d)) hm
              rw [hdiv_eq]
              exact hm2
            exact ⟨[k / d], q1, rfl, hq1_ge2⟩
          | cons q2 qs2 =>
            rw [hcf] at hlast'
            rcases hlast' (by simp) with ⟨init, last, hEq, hge2⟩
            exact ⟨(k / d) :: init, last, by simp [hEq], hge2⟩

/-- Replacing a trailing element `last ≥ 2` by `[last - 1, 1]` preserves `(evalCFPair cs).1`. -/
theorem evalCFPair_split_last (init : List Nat) (last : Nat) (hlast : 1 ≤ last) :
    (evalCFPair (init ++ [last - 1, 1])).1 = (evalCFPair (init ++ [last])).1 := by
  induction init with
  | nil =>
    simp [evalCFPair]
    omega
  | cons c rest ih =>
    simp only [List.cons_append, evalCFPair, ih]

/-- Parity-adjustable continued fraction representation:
    for any `k, d` with `d > 0`, `gcd(k, d) = 1`, and target parity `par ∈ {0, 1}`
    (except `(k, d) = (0, 1)` with `par = 0`, which is never needed), there exists a
    quotient list `cs` evaluating to `(k, d)` with `cs.length % 2 = par`. -/
theorem exists_cf_with_parity (k d par : Nat) (hd : 0 < d) (hcop : Nat.gcd k d = 1)
    (hpar : par = 0 ∨ par = 1) (hNotZero : ¬ (k = 0 ∧ d = 1 ∧ par = 0)) :
    ∃ cs : List Nat,
      cs ≠ [] ∧ (evalCFPair cs).1 = (k, d) ∧
      (∀ c ∈ cs.tail, 1 ≤ c) ∧ cs.length % 2 = par := by
  have hspec := cfQuotients_spec k d hd hcop
  dsimp only at hspec
  rcases hspec with ⟨hne, heval, htail, hlast⟩
  generalize hcs_def : cfQuotients k d = cs at hne heval htail hlast
  by_cases hmatch : cs.length % 2 = par
  · exact ⟨cs, hne, heval, htail, hmatch⟩
  · by_cases hlen2 : 2 ≤ cs.length
    · rcases hlast hlen2 with ⟨init, last, hEq, hlast2⟩
      refine ⟨init ++ [last - 1, 1], by simp, ?_, ?_, ?_⟩
      · rw [evalCFPair_split_last init last (by omega), ← hEq]
        exact heval
      · intro c hc
        cases init with
        | nil =>
          rw [hEq] at hlen2; simp at hlen2
        | cons x xs =>
          rw [hEq] at htail
          simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons,
                     List.not_mem_nil, or_false] at hc htail
          rcases hc with hxs | rfl | rfl
          · exact htail c (Or.inl hxs)
          · omega
          · omega
      · rw [hEq] at hmatch
        simp only [List.length_append, List.length_cons, List.length_nil] at hmatch ⊢
        omega
    · -- `cs.length = 1`: `cs = [c₀]`, so `(k, d) = (c₀, 1)` and `par = 0`, hence `c₀ ≥ 1`!
      cases hcs : cs with
      | nil => exact absurd hcs hne
      | cons c0 rest =>
        cases rest with
        | cons _ _ => rw [hcs] at hlen2; simp at hlen2
        | nil =>
          rw [hcs] at heval hmatch
          simp only [evalCFPair, Nat.mul_one, Nat.add_zero, Prod.mk.injEq] at heval
          rcases heval with ⟨hk_eq, hd_eq⟩
          have hpar0 : par = 0 := by simp at hmatch; omega
          have hc0_pos : 1 ≤ c0 := by
            apply Classical.byContradiction
            intro h0
            have hc0_zero : c0 = 0 := by omega
            exact hNotZero ⟨by omega, hd_eq.symm, hpar0⟩
          refine ⟨[c0 - 1, 1], by simp, ?_, ?_, by simp [hpar0]⟩
          · simp [evalCFPair]; constructor <;> omega
          · intro c hc; simp at hc; omega

/-- **Legendre's Theorem on Continued Fractions**:
    For all `a, b, k, d : ℕ` with `b > 0`, `d > 0`, `gcd(k, d) = 1`, and
      `2 * d * |a * d - b * k| < b`   (i.e. `|a/b - k/d| < 1 / (2 d²)`),
    `(k, d)` appears in `convergents a b`. -/
theorem legendre_convergent {a b k d : Nat}
    (hb : 0 < b) (hd : 0 < d) (hcop : Nat.gcd k d = 1)
    (hApprox : 2 * d * natDist (a * d) (b * k) < b) :
    (k, d) ∈ convergents a b := by
  by_cases hEq : a * d = b * k
  · -- Exact equality `a / b = k / d`: since `gcd(k, d) = 1`, `(k, d) = (a / g, b / g)`.
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
    have hmem := reduced_mem_convergents a b hb
    have ha' : a = Nat.gcd a b * (a / Nat.gcd a b) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    have hb' : b = Nat.gcd a b * (b / Nat.gcd a b) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    have hmul_eq : (a / Nat.gcd a b) * d = (b / Nat.gcd a b) * k := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc Nat.gcd a b * (a / Nat.gcd a b * d)
          = a * d := by rw [← Nat.mul_assoc, ← ha']
        _ = b * k := hEq
        _ = Nat.gcd a b * (b / Nat.gcd a b * k) := by rw [← Nat.mul_assoc, ← hb']
    have hcop_ab : Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      rw [← Nat.gcd_mul_left, ← ha', ← hb', Nat.mul_one]
    have hd_dvd : d ∣ b / Nat.gcd a b := by
      have h1 : d ∣ (b / Nat.gcd a b) * d := Nat.dvd_mul_left d _
      have h2 : d ∣ (b / Nat.gcd a b) * k :=
        ⟨a / Nat.gcd a b, by rw [Nat.mul_comm d (a / Nat.gcd a b)]; exact hmul_eq.symm⟩
      have hgcd : d ∣ Nat.gcd ((b / Nat.gcd a b) * k) ((b / Nat.gcd a b) * d) := Nat.dvd_gcd h2 h1
      rw [Nat.gcd_mul_left, hcop, Nat.mul_one] at hgcd
      exact hgcd
    have hb_dvd : b / Nat.gcd a b ∣ d := by
      have h1 : b / Nat.gcd a b ∣ (b / Nat.gcd a b) * d := Nat.dvd_mul_right _ d
      have h2 : b / Nat.gcd a b ∣ (a / Nat.gcd a b) * d := ⟨k, hmul_eq⟩
      have hgcd : b / Nat.gcd a b ∣ Nat.gcd ((a / Nat.gcd a b) * d) ((b / Nat.gcd a b) * d) :=
        Nat.dvd_gcd h2 h1
      rw [Nat.gcd_mul_right, hcop_ab, Nat.one_mul] at hgcd
      exact hgcd
    have hd_eq : b / Nat.gcd a b = d := Nat.dvd_antisymm hb_dvd hd_dvd
    have hk_eq : a / Nat.gcd a b = k := by
      rw [hd_eq] at hmul_eq
      exact Nat.eq_of_mul_eq_mul_right hd (by rw [Nat.mul_comm d k] at hmul_eq; exact hmul_eq)
    rw [← hk_eq, ← hd_eq]
    exact hmem
  · -- Strict inequality: split on whether `b * k < a * d` or `a * d < b * k`.
    by_cases hgt : b * k < a * d
    · -- `a * d > b * k`: pick odd-length CF `cs` for `(k, d)` so `p' * q = p * q' + 1`.
      rcases exists_cf_with_parity k d 1 hd hcop (Or.inr rfl) (by omega) with
        ⟨cs, hne, heval, htail, hpar⟩
      have hdet := (evalCFPair_det cs).2 hpar
      have hden_le := evalCFPair_den_le cs hne htail
      have hp_eq : (evalCFPair cs).1.1 = k := congrArg Prod.fst heval
      have hq_eq : (evalCFPair cs).1.2 = d := congrArg Prod.snd heval
      rw [hp_eq, hq_eq] at hdet
      rw [hq_eq] at hden_le
      let p' := (evalCFPair cs).2.1
      let q' := (evalCFPair cs).2.2
      let v := a * d - b * k
      have hv_pos : 0 < v := by omega
      -- Check `a * q' ≤ b * p'` (since `b * (p' * d) = b * (k * q' + 1) = (b * k) * q' + b`,
      -- while `a * d * q' = (b * k + v) * q' = (b * k) * q' + v * q'`, and `v * q' ≤ v * d < b`!).
      have hv_bound : 2 * d * v < b := by
        unfold natDist at hApprox
        rw [ite_eq_left (by omega : b * k ≤ a * d)] at hApprox
        exact hApprox
      have hvq_lt_b : v * q' < b := by
        have h1 : v * q' ≤ v * d := Nat.mul_le_mul_left v hden_le
        have h2 : v * d ≤ 2 * d * v := by
          rw [Nat.mul_assoc, Nat.mul_comm d v]; omega
        omega
      have haq_lt_bp : a * q' < b * p' := by
        have hmul_lt : a * q' * d < b * p' * d := by
          have hL : a * q' * d = (a * d) * q' := by rw [Nat.mul_right_comm]
          have hR : b * p' * d = b * (p' * d) := by rw [Nat.mul_assoc]
          have hL2 : (a * d) * q' = (b * k) * q' + v * q' := by
            have : a * d = b * k + v := by omega
            rw [this, Nat.add_mul]
          have hR2 : b * (p' * d) = (b * k) * q' + b := by
            rw [hdet, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
          rw [hL, hL2, hR, hR2]
          omega
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      let u := b * p' - a * q'
      -- Cramer's rule: `u * k + v * p' = a` and `u * d + v * q' = b`!
      have hb_lin : u * d + v * q' = b := by
        have h1 : u * d + a * q' * d = b * p' * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : a * q' ≤ b * p')]
        have h2 : a * q' * d = (b * k) * q' + v * q' := by
          have : a * d = b * k + v := by omega
          rw [Nat.mul_right_comm, this, Nat.add_mul]
        have h3 : b * p' * d = (b * k) * q' + b := by
          rw [Nat.mul_assoc, hdet, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        omega
      have ha_lin : u * k + v * p' = a := by
        apply Nat.eq_of_mul_eq_mul_right hd
        rw [Nat.add_mul]
        have h1 : u * k * d = (b - v * q') * k := by
          have : u * d = b - v * q' := by omega
          rw [Nat.mul_right_comm, this]
        have h2 : v * p' * d = v * (k * q') + v := by
          rw [Nat.mul_assoc, hdet, Nat.mul_add, Nat.mul_one]
        have h3 : (b - v * q') * k + v * (k * q') = b * k := by
          rw [Nat.sub_mul]
          have hvqk : v * q' * k = v * (k * q') := by
            rw [Nat.mul_assoc, Nat.mul_comm q' k]
          have hle : v * q' * k ≤ b * k := Nat.mul_le_mul_right k (by omega)
          omega
        omega
      -- From `2 * d * v < b = u * d + v * q' ≤ u * d + v * d`, we get `v < u`!
      have hv_lt_u : v < u := by
        have hle : v * q' ≤ v * d := Nat.mul_le_mul_left v hden_le
        have h2dv : 2 * d * v = 2 * (v * d) := by rw [Nat.mul_assoc, Nat.mul_comm d v]
        have hmul : d * v < d * u := by
          rw [Nat.mul_comm d v, Nat.mul_comm d u]
          omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmem := evalCFPair_mem_convergents_of_lt cs u v hne htail hv_pos hv_lt_u
      dsimp only at hmem
      rw [evalCFWithTail_eq_linear, hp_eq, hq_eq] at hmem
      have hlin : (u * k + v * p', u * d + v * q') = (a, b) := Prod.ext ha_lin hb_lin
      rw [hlin, heval] at hmem
      exact hmem
    · -- `a * d < b * k`: pick even-length CF `cs` for `(k, d)` so `p * q' = p' * q + 1`.
      have hlt : a * d < b * k := by omega
      have hk_pos : 1 ≤ k := by
        apply Classical.byContradiction
        intro h0
        have : k = 0 := by omega
        subst this; simp at hlt
      rcases exists_cf_with_parity k d 0 hd hcop (Or.inl rfl) (by omega) with
        ⟨cs, hne, heval, htail, hpar⟩
      have hdet := (evalCFPair_det cs).1 hpar
      have hden_le := evalCFPair_den_le cs hne htail
      have hp_eq : (evalCFPair cs).1.1 = k := congrArg Prod.fst heval
      have hq_eq : (evalCFPair cs).1.2 = d := congrArg Prod.snd heval
      rw [hp_eq, hq_eq] at hdet
      rw [hq_eq] at hden_le
      let p' := (evalCFPair cs).2.1
      let q' := (evalCFPair cs).2.2
      let v := b * k - a * d
      have hv_pos : 0 < v := by omega
      have hv_bound : 2 * d * v < b := by
        unfold natDist at hApprox
        rw [ite_eq_right (by omega : ¬ b * k ≤ a * d)] at hApprox
        exact hApprox
      have hvq_lt_b : v * q' < b := by
        have h1 : v * q' ≤ v * d := Nat.mul_le_mul_left v hden_le
        have h2 : v * d ≤ 2 * d * v := by
          rw [Nat.mul_assoc, Nat.mul_comm d v]; omega
        omega
      have hbp_lt_aq : b * p' < a * q' := by
        have hmul_lt : b * p' * d < a * q' * d := by
          have hL : b * p' * d = b * (p' * d) := by rw [Nat.mul_assoc]
          have hR : a * q' * d = (a * d) * q' := by rw [Nat.mul_right_comm]
          have hL2 : b * (p' * d) + b = (b * k) * q' := by
            rw [← Nat.mul_add_one, ← hdet, Nat.mul_assoc]
          have hR2 : (a * d) * q' + v * q' = (b * k) * q' := by
            rw [← Nat.add_mul]
            have : a * d + v = b * k := by omega
            rw [this]
          omega
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      let u := a * q' - b * p'
      have hb_lin : u * d + v * q' = b := by
        have h1 : u * d + b * p' * d = a * q' * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : b * p' ≤ a * q')]
        have h2 : b * p' * d + b = (b * k) * q' := by
          rw [Nat.mul_assoc, ← Nat.mul_add_one, ← hdet, Nat.mul_assoc]
        have h3 : a * q' * d + v * q' = (b * k) * q' := by
          rw [Nat.mul_right_comm, ← Nat.add_mul]
          have : a * d + v = b * k := by omega
          rw [this]
        omega
      have ha_lin : u * k + v * p' = a := by
        apply Nat.eq_of_mul_eq_mul_right hd
        rw [Nat.add_mul]
        have h1 : u * k * d = (b - v * q') * k := by
          have : u * d = b - v * q' := by omega
          rw [Nat.mul_right_comm, this]
        have h2 : v * p' * d + v = v * (k * q') := by
          rw [Nat.mul_assoc, ← Nat.mul_add_one, ← hdet]
        have h3 : (b - v * q') * k + v * (k * q') = b * k := by
          rw [Nat.sub_mul]
          have hvqk : v * q' * k = v * (k * q') := by
            rw [Nat.mul_assoc, Nat.mul_comm q' k]
          have hle : v * q' * k ≤ b * k := Nat.mul_le_mul_right k (by omega)
          omega
        omega
      have hv_lt_u : v < u := by
        have hle : v * q' ≤ v * d := Nat.mul_le_mul_left v hden_le
        have h2dv : 2 * d * v = 2 * (v * d) := by rw [Nat.mul_assoc, Nat.mul_comm d v]
        have hmul : d * v < d * u := by
          rw [Nat.mul_comm d v, Nat.mul_comm d u]
          omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmem := evalCFPair_mem_convergents_of_lt cs u v hne htail hv_pos hv_lt_u
      dsimp only at hmem
      rw [evalCFWithTail_eq_linear, hp_eq, hq_eq] at hmem
      have hlin : (u * k + v * p', u * d + v * q') = (a, b) := Prod.ext ha_lin hb_lin
      rw [hlin, heval] at hmem
      exact hmem

/-!
  ## 3. Wiener's Small-Private-Exponent RSA Attack
-/

/-- Test a single convergent `(k, d)` of `e / N` for RSA factor recovery.
    If `k > 0`, `k ∣ e * d - 1`, and `x² - (N + 1 - φ) x + N = 0` has integer roots
    `(q, p)` with `q * p = N` and `1 < q < N`, return `some (p, q, d)`. -/
def testWienerConvergent (N e : Nat) (kd : Nat × Nat) : Option (Nat × Nat × Nat) :=
  let k := kd.1
  let d := kd.2
  if k = 0 ∨ d = 0 ∨ e * d ≤ 1 then none
  else if (e * d - 1) % k ≠ 0 then none
  else
    let phi := (e * d - 1) / k
    if N + 1 ≤ phi then none
    else
      let s := N + 1 - phi
      if s * s < 4 * N then none
      else
        let disc := s * s - 4 * N
        let r := Nat.sqrt disc
        if r * r ≠ disc ∨ (s + r) % 2 ≠ 0 ∨ s < r then none
        else
          let p := (s + r) / 2
          let q := (s - r) / 2
          if p * q = N ∧ 1 < p ∧ p < N ∧ 1 < q ∧ q < N ∧ (e * d) % rsaPhi p q = 1 then
            some (p, q, d)
          else none

/-- Scan a list of convergents with `testWienerConvergent`. -/
def scanWiener (N e : Nat) : List (Nat × Nat) → Option (Nat × Nat × Nat)
  | [] => none
  | kd :: rest =>
    match testWienerConvergent N e kd with
    | some res => some res
    | none => scanWiener N e rest

/-- Deterministic Wiener attack on an RSA public key `(N, e)`:
    computes the `O(bitLen N)` convergents of `e / N` and tests each one. -/
def wienerAttack (N e : Nat) : Option (Nat × Nat × Nat) :=
  scanWiener N e (convergents e N)

theorem testWienerConvergent_sound {N p q e : Nat} (hMod : IsRSAModulus N p q)
    (hqp : q < p) {kd : Nat × Nat} {p' q' d' : Nat}
    (h : testWienerConvergent N e kd = some (p', q', d')) :
    p' = p ∧ q' = q ∧ (e * d') % rsaPhi p q = 1 := by
  rcases hMod with ⟨hp, hq, hne, rfl⟩
  unfold testWienerConvergent at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · rename_i hok
              injection h with hEq
              injection hEq with hp'_eq hrest
              injection hrest with hq'_eq hd'_eq
              subst hp'_eq; subst hq'_eq; subst hd'_eq
              rcases hok with ⟨hmul, hp'1, hp'lt, hq'1, hq'lt, hed1⟩
              -- Since `p' * q' = p * q`, `1 < p' < p * q`, `1 < q' < p * q`, and `q' ≤ p'`:
              -- we must have `p' = p` and `q' = q`!
              have hq'_le_p' : (p * q + 1 - (e * kd.2 - 1) / kd.1 -
                  Nat.sqrt ((p * q + 1 - (e * kd.2 - 1) / kd.1) *
                            (p * q + 1 - (e * kd.2 - 1) / kd.1) - 4 * (p * q))) / 2 ≤
                  (p * q + 1 - (e * kd.2 - 1) / kd.1 +
                  Nat.sqrt ((p * q + 1 - (e * kd.2 - 1) / kd.1) *
                            (p * q + 1 - (e * kd.2 - 1) / kd.1) - 4 * (p * q))) / 2 := by
                omega
              generalize hp'_def : (p * q + 1 - (e * kd.2 - 1) / kd.1 +
                  Nat.sqrt ((p * q + 1 - (e * kd.2 - 1) / kd.1) *
                            (p * q + 1 - (e * kd.2 - 1) / kd.1) - 4 * (p * q))) / 2 = A at *
              generalize hq'_def : (p * q + 1 - (e * kd.2 - 1) / kd.1 -
                  Nat.sqrt ((p * q + 1 - (e * kd.2 - 1) / kd.1) *
                            (p * q + 1 - (e * kd.2 - 1) / kd.1) - 4 * (p * q))) / 2 = B at *
              have hp_dvd : p ∣ A * B := hmul.symm ▸ Nat.dvd_mul_right p q
              have hq_dvd : q ∣ A * B := hmul.symm ▸ Nat.dvd_mul_left q p
              have hAB : A = p ∧ B = q := by
                rcases hp.dvd_mul hp_dvd with hpA | hpB
                · rcases hq.dvd_mul hq_dvd with hqA | hqB
                  · have := Nat.le_of_dvd (by omega) (coprime_mul_dvd (hp.coprime_of_ne hq hne) hpA hqA)
                    omega
                  · rcases hpA with ⟨k1, rfl⟩
                    rcases hqB with ⟨k2, rfl⟩
                    have h1 : p * q * (k1 * k2) = p * q * 1 := by
                      calc p * q * (k1 * k2) = (p * k1) * (q * k2) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
                        _ = p * q * 1 := by rw [hmul, Nat.mul_one]
                    have hpq_pos : 0 < p * q := Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)
                    have hk12 : k1 * k2 = 1 := Nat.eq_of_mul_eq_mul_left hpq_pos h1
                    have hk1 : k1 = 1 := Nat.eq_one_of_mul_eq_one_right hk12
                    have hk2 : k2 = 1 := Nat.eq_one_of_mul_eq_one_left hk12
                    simp [hk1, hk2]
                · rcases hq.dvd_mul hq_dvd with hqA | hqB
                  · rcases hqA with ⟨k1, rfl⟩
                    rcases hpB with ⟨k2, rfl⟩
                    have h1 : p * q * (k1 * k2) = p * q * 1 := by
                      calc p * q * (k1 * k2) = (q * k1) * (p * k2) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
                        _ = p * q * 1 := by rw [hmul, Nat.mul_one]
                    have hpq_pos : 0 < p * q := Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)
                    have hk12 : k1 * k2 = 1 := Nat.eq_of_mul_eq_mul_left hpq_pos h1
                    have hk1 : k1 = 1 := Nat.eq_one_of_mul_eq_one_right hk12
                    have hk2 : k2 = 1 := Nat.eq_one_of_mul_eq_one_left hk12
                    simp [hk1, hk2] at hq'_le_p'
                    omega
                  · have := Nat.le_of_dvd (by omega) (coprime_mul_dvd (hp.coprime_of_ne hq hne) hpB hqB)
                    omega
              rcases hAB with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, hed1⟩
            · cases h

theorem scanWiener_some_of_mem {N p q e : Nat} (hMod : IsRSAModulus N p q) (hqp : q < p)
    (l : List (Nat × Nat)) (kd : Nat × Nat) (hmem : kd ∈ l)
    (hgood : ∃ res, testWienerConvergent N e kd = some res) :
    ∃ p' q' d', scanWiener N e l = some (p', q', d') ∧
      p' = p ∧ q' = q ∧ (e * d') % rsaPhi p q = 1 := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    unfold scanWiener
    cases htest : testWienerConvergent N e x with
    | some res =>
      rcases res with ⟨p', q', d'⟩
      have hs := testWienerConvergent_sound hMod hqp htest
      exact ⟨p', q', d', rfl, hs⟩
    | none =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hxs
      · rcases hgood with ⟨res, hres⟩
        rw [htest] at hres
        cases hres
      · exact ih hxs

/-- Balanced prime bound: if `q < p < 2 * q`, then `p + q ≤ 3 * Nat.sqrt (p * q)`. -/
theorem balanced_primes_sum_le {p q : Nat} (hqp : q < p) (hp2q : p < 2 * q) :
    p + q ≤ 3 * Nat.sqrt (p * q) := by
  have hqq : q * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
  have hq_le_sqrt : q ≤ Nat.sqrt (p * q) := le_sqrt_of_mul_le hqq
  omega

/-- **Wiener's Small-Private-Exponent RSA Break Theorem**:
    For any valid balanced RSA key `(N, p, q, e)` with `q < p < 2 * q`, `e < φ(N)`,
    and private exponent `d` satisfying `(e * d) % φ(N) = 1` and Wiener's bound
      `81 * d ^ 4 < N`   (i.e. `d < (1/3) N^(1/4)`),
    `wienerAttack N e` deterministically returns `some (p, q, d')` recovering the exact
    prime factors `(p, q)` and a valid private exponent `d'` decrypting EVERY message `m < N`! -/
theorem wienerAttack_breaks_rsa {N p q e d : Nat}
    (hKey : ValidRSAKey N p q e)
    (hqp : q < p) (hp2q : p < 2 * q)
    (he_lt : e < rsaPhi p q)
    (hd_pos : 0 < d)
    (hed : (e * d) % rsaPhi p q = 1)
    (hWiener : 81 * d ^ 4 < N) :
    ∃ d', wienerAttack N e = some (p, q, d') ∧
      (e * d') % rsaPhi p q = 1 ∧
      (∀ m, m < N → ((m ^ e % N) ^ d') % N = m) := by
  rcases hKey with ⟨⟨hp, hq, hne, rfl⟩, he1, he_cop⟩
  have hphi_pos : 0 < rsaPhi p q :=
    Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)
  have hN_pos : 0 < p * q := Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)
  let k := (e * d) / rsaPhi p q
  have hed_eq : e * d = k * rsaPhi p q + 1 := by
    have hdiv := (Nat.div_add_mod (e * d) (rsaPhi p q)).symm
    rw [hed, Nat.mul_comm (rsaPhi p q) ((e * d) / rsaPhi p q)] at hdiv
    exact hdiv
  have hk_pos : 0 < k := by
    apply Classical.byContradiction
    intro h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, Nat.zero_mul, Nat.zero_add] at hed_eq
    have : 2 ≤ e * d := by
      calc 2 = 2 * 1 := by omega
        _ ≤ e * d := Nat.mul_le_mul (by omega) hd_pos
    omega
  have hk_lt_d : k < d := by
    have hmul : k * rsaPhi p q < d * rsaPhi p q := by
      have : e * d < rsaPhi p q * d := Nat.mul_lt_mul_of_pos_right he_lt hd_pos
      rw [Nat.mul_comm (rsaPhi p q) d] at this
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hcop_kd : Nat.gcd k d = 1 := by
    have hd1 : Nat.gcd k d ∣ k := Nat.gcd_dvd_left k d
    have hd2 : Nat.gcd k d ∣ d := Nat.gcd_dvd_right k d
    have h1 : Nat.gcd k d ∣ e * d := Nat.dvd_trans hd2 (Nat.dvd_mul_left d e)
    have h2 : Nat.gcd k d ∣ k * rsaPhi p q := Nat.dvd_trans hd1 (Nat.dvd_mul_right k _)
    have hsub : 1 = e * d - k * rsaPhi p q := by omega
    have hdiv1 : Nat.gcd k d ∣ 1 := hsub ▸ Nat.dvd_sub h1 h2
    exact Nat.eq_one_of_dvd_one hdiv1
  -- Key identity: `p * q + 1 = rsaPhi p q + (p + q)`.
  have hphi_id : rsaPhi p q + (p + q) = p * q + 1 := by
    unfold rsaPhi
    have hp1 : 1 ≤ p := by have := hp.1; omega
    have hq1 : 1 ≤ q := by have := hq.1; omega
    have h1 : p * q = ((p - 1) + 1) * ((q - 1) + 1) := by
      rw [Nat.sub_add_cancel hp1, Nat.sub_add_cancel hq1]
    rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  -- Hence `p * q * k - e * d = k * (p + q - 1) - 1 < d * (p + q) ≤ 3 * d * Nat.sqrt (p * q)`.
  have hdist_le : natDist (e * d) (p * q * k) ≤ 3 * d * Nat.sqrt (p * q) := by
    have hpqk : p * q * k = k * rsaPhi p q + k * (p + q - 1) := by
      have h1 : p * q = rsaPhi p q + (p + q - 1) := by omega
      rw [h1, Nat.mul_comm, Nat.mul_add]
    have hge : e * d ≤ p * q * k := by
      have hkpq : 1 ≤ k * (p + q - 1) := by
        have : 1 ≤ p + q - 1 := by have := hp.1; have := hq.1; omega
        exact Nat.mul_pos hk_pos this
      omega
    have hdist_eq : natDist (e * d) (p * q * k) = k * (p + q - 1) - 1 := by
      unfold natDist
      by_cases hEq : p * q * k ≤ e * d
      · rw [ite_eq_left hEq]; omega
      · rw [ite_eq_right hEq]; omega
    rw [hdist_eq]
    have hsum := balanced_primes_sum_le hqp hp2q
    have h1 : k * (p + q - 1) ≤ d * (3 * Nat.sqrt (p * q)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : d * (3 * Nat.sqrt (p * q)) = 3 * d * Nat.sqrt (p * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d 3]
    omega
  -- From `81 * d^4 < p * q`, deduce `6 * d * d < Nat.sqrt (p * q)` (actually `2 * d * (3 * d * √N) < N`)!
  have hApprox : 2 * d * natDist (e * d) (p * q * k) < p * q := by
    have h1 : 2 * d * natDist (e * d) (p * q * k) ≤ 6 * (d * d) * Nat.sqrt (p * q) := by
      calc 2 * d * natDist (e * d) (p * q * k)
          ≤ 2 * d * (3 * d * Nat.sqrt (p * q)) := Nat.mul_le_mul_left _ hdist_le
        _ = 6 * (d * d) * Nat.sqrt (p * q) := by
            have h3 : 2 * d * (3 * d) = 6 * (d * d) := by
              rw [Nat.mul_assoc 2 d (3 * d), Nat.mul_left_comm d 3 d, ← Nat.mul_assoc 2 3 (d * d)]
            rw [← Nat.mul_assoc (2 * d), h3]
    -- Show `(6 * (d * d) * √N)^2 < N^2` using `36 * d^4 * N < 81 * d^4 * N < N * N`!
    have hsq_lt : (6 * (d * d) * Nat.sqrt (p * q)) * (6 * (d * d) * Nat.sqrt (p * q)) < (p * q) * (p * q) := by
      have hd4 : d ^ 4 = (d * d) * (d * d) := by
        simp [Nat.pow_succ, Nat.mul_assoc]
      have hsqrt_sq : Nat.sqrt (p * q) * Nat.sqrt (p * q) ≤ p * q := Nat.sqrt_le (p * q)
      have hLHS : (6 * (d * d) * Nat.sqrt (p * q)) * (6 * (d * d) * Nat.sqrt (p * q)) =
                  36 * ((d * d) * (d * d)) * (Nat.sqrt (p * q) * Nat.sqrt (p * q)) := by
        have h36 : (6 * (d * d)) * (6 * (d * d)) = 36 * ((d * d) * (d * d)) := by
          rw [Nat.mul_assoc 6 (d * d), Nat.mul_left_comm (d * d) 6 (d * d), ← Nat.mul_assoc 6 6]
        calc (6 * (d * d) * Nat.sqrt (p * q)) * (6 * (d * d) * Nat.sqrt (p * q))
            = ((6 * (d * d)) * (6 * (d * d))) * (Nat.sqrt (p * q) * Nat.sqrt (p * q)) := by
              rw [Nat.mul_assoc (6 * (d * d)), Nat.mul_left_comm (Nat.sqrt (p * q)) (6 * (d * d)),
                  ← Nat.mul_assoc (6 * (d * d))]
          _ = 36 * ((d * d) * (d * d)) * (Nat.sqrt (p * q) * Nat.sqrt (p * q)) := by rw [h36]
      rw [hLHS, ← hd4]
      have h36_lt : 36 * d ^ 4 < p * q := by omega
      calc 36 * d ^ 4 * (Nat.sqrt (p * q) * Nat.sqrt (p * q))
          ≤ 36 * d ^ 4 * (p * q) := Nat.mul_le_mul_left _ hsqrt_sq
        _ < (p * q) * (p * q) := Nat.mul_lt_mul_of_pos_right h36_lt hN_pos
    have h6_lt : 6 * (d * d) * Nat.sqrt (p * q) < p * q := by
      apply Classical.byContradiction
      intro hge
      have hle' : p * q ≤ 6 * (d * d) * Nat.sqrt (p * q) := by omega
      have hmul := Nat.mul_le_mul hle' hle'
      omega
    omega
  -- By Legendre's Theorem, `(k, d) ∈ convergents e (p * q)`!
  have hmem : (k, d) ∈ convergents e (p * q) :=
    legendre_convergent hN_pos hd_pos hcop_kd hApprox
  -- Show `testWienerConvergent (p * q) e (k, d) = some (p, q, d)`.
  have htest_good : testWienerConvergent (p * q) e (k, d) = some (p, q, d) := by
    unfold testWienerConvergent
    dsimp only
    have hed_gt1 : 1 < e * d := by
      calc 1 < 2 * 1 := by omega
        _ ≤ e * d := Nat.mul_le_mul (by omega) hd_pos
    have hnot1 : ¬ (k = 0 ∨ d = 0 ∨ e * d ≤ 1) := by omega
    rw [ite_eq_right hnot1]
    have hsub1 : e * d - 1 = k * rsaPhi p q := by omega
    have hmod0 : (e * d - 1) % k = 0 := by rw [hsub1, Nat.mul_mod_right]
    have hnot2 : ¬ ((e * d - 1) % k ≠ 0) := by omega
    rw [ite_eq_right hnot2]
    have hdiv_phi : (e * d - 1) / k = rsaPhi p q := by
      rw [hsub1]; exact Nat.mul_div_cancel_left _ hk_pos
    rw [hdiv_phi]
    have hnot3 : ¬ (p * q + 1 ≤ rsaPhi p q) := by omega
    rw [ite_eq_right hnot3]
    have hs_eq : p * q + 1 - rsaPhi p q = p + q := by omega
    rw [hs_eq]
    have hdisc_id : (p + q) * (p + q) = 4 * (p * q) + (p - q) * (p - q) := by
      have hp_eq : p = q + (p - q) := (Nat.add_sub_cancel' (by omega : q ≤ p)).symm
      generalize hd : p - q = diff at hp_eq ⊢
      rw [hp_eq]
      have hL : (q + diff + q) * (q + diff + q) = 4 * (q * q) + 4 * (q * diff) + diff * diff := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm diff q]
        omega
      have hR : 4 * ((q + diff) * q) + diff * diff = 4 * (q * q) + 4 * (q * diff) + diff * diff := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm diff q]
      rw [hL, hR]
    have hnot4 : ¬ ((p + q) * (p + q) < 4 * (p * q)) := by omega
    rw [ite_eq_right hnot4]
    have hdisc_eq : (p + q) * (p + q) - 4 * (p * q) = (p - q) * (p - q) := by omega
    rw [hdisc_eq]
    have hsqrt_eq : Nat.sqrt ((p - q) * (p - q)) = p - q := by
      have h1 := le_sqrt_of_mul_le (Nat.le_refl ((p - q) * (p - q)))
      have h2 := Nat.sqrt_le ((p - q) * (p - q))
      apply Classical.byContradiction
      intro hne'
      have hge : (p - q) + 1 ≤ Nat.sqrt ((p - q) * (p - q)) := by omega
      have hmul := Nat.mul_le_mul hge hge
      have hlt : (p - q) * (p - q) < ((p - q) + 1) * ((p - q) + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    rw [hsqrt_eq]
    have hnot5 : ¬ ((p - q) * (p - q) ≠ (p - q) * (p - q) ∨ (p + q + (p - q)) % 2 ≠ 0 ∨ p + q < p - q) := by
      have : p + q + (p - q) = 2 * p := by omega
      rw [this]
      omega
    rw [ite_eq_right hnot5]
    have hp_rec : (p + q + (p - q)) / 2 = p := by omega
    have hq_rec : (p + q - (p - q)) / 2 = q := by omega
    rw [hp_rec, hq_rec]
    have hp_lt_N : p < p * q := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ < p * q := Nat.mul_lt_mul_of_pos_left (by have := hq.1; omega) (by have := hp.1; omega)
    have hq_lt_N : q < p * q := by
      calc q = 1 * q := (Nat.one_mul q).symm
        _ < p * q := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) (by have := hq.1; omega)
    have hok : p * q = p * q ∧ 1 < p ∧ p < p * q ∧ 1 < q ∧ q < p * q ∧ (e * d) % rsaPhi p q = 1 :=
      ⟨rfl, by have := hp.1; omega, hp_lt_N, by have := hq.1; omega, hq_lt_N, hed⟩
    rw [ite_eq_left hok]
  rcases scanWiener_some_of_mem ⟨hp, hq, hne, rfl⟩ hqp (convergents e (p * q)) (k, d) hmem ⟨(p, q, d), htest_good⟩ with
    ⟨p', q', d', hscan, rfl, rfl, hed'⟩
  refine ⟨d', hscan, hed', ?_⟩
  intro m hm
  exact rsa_decrypt_correct ⟨hp, hq, hne, rfl⟩ hed' hm

end NeonLean
