/-
  NeonLean/Encoding.lean

  Canonical binary encoding of natural numbers and pairs of natural numbers
  over the binary alphabet `Bool`, together with exact length bounds and
  injectivity proofs.
-/

namespace NeonLean

/-- Canonical LSB-first binary representation of a natural number without
    trailing zeros (`toBits 0 = []`, and for `n > 0` the last bit is `true`). -/
def toBits : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let m := n + 1
    (m % 2 == 1) :: toBits (m / 2)
termination_by n => n

/-- Bit-length of a natural number under `toBits`. -/
def bitLen (n : Nat) : Nat := (toBits n).length

/-- Inverse decoding of an LSB-first bit list back to `Nat`. -/
def fromBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * fromBits bs

theorem toBits_zero : toBits 0 = [] := by
  rw [toBits]

theorem toBits_pos {n : Nat} (hn : 0 < n) :
    toBits n = (n % 2 == 1) :: toBits (n / 2) := by
  cases n with
  | zero => contradiction
  | succ k => rw [toBits]

theorem fromBits_toBits (n : Nat) : fromBits (toBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [toBits_zero]
      rfl
    | succ k =>
      have hpos : 0 < k + 1 := Nat.succ_pos k
      rw [toBits_pos hpos, fromBits]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self hpos (by decide)
      rw [ih ((k + 1) / 2) hlt]
      have hmod : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
      cases hmod with
      | inl h0 =>
        simp [h0]
        omega
      | inr h1 =>
        simp [h1]
        omega

theorem toBits_injective {m n : Nat} (h : toBits m = toBits n) : m = n := by
  have := congrArg fromBits h
  simpa [fromBits_toBits] using this

theorem bitLen_le_add_one (n : Nat) : bitLen n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [bitLen, toBits]
    | succ k =>
      have hpos : 0 < k + 1 := Nat.succ_pos k
      unfold bitLen
      rw [toBits_pos hpos, List.length_cons]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self hpos (by decide)
      have hih := ih ((k + 1) / 2) hlt
      unfold bitLen at hih
      omega

theorem lt_two_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [bitLen, toBits]
    | succ k =>
      have hpos : 0 < k + 1 := Nat.succ_pos k
      unfold bitLen
      rw [toBits_pos hpos, List.length_cons, Nat.pow_succ]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self hpos (by decide)
      have hih := ih ((k + 1) / 2) hlt
      unfold bitLen at hih
      omega

theorem bitLen_mono {m n : Nat} (h : m ≤ n) : bitLen m ≤ bitLen n := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    cases m with
    | zero => simp [bitLen, toBits]
    | succ k =>
      have hpos_m : 0 < k + 1 := Nat.succ_pos k
      have hpos_n : 0 < n := by omega
      unfold bitLen
      rw [toBits_pos hpos_m, toBits_pos hpos_n, List.length_cons, List.length_cons]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self hpos_m (by decide)
      have hdiv : (k + 1) / 2 ≤ n / 2 := Nat.div_le_div_right h
      have hih := ih ((k + 1) / 2) hlt hdiv
      unfold bitLen at hih
      omega

theorem bitLen_two_mul_add {n : Nat} (hn : 0 < n) (b : Nat) (hb : b < 2) :
    bitLen (2 * n + b) = bitLen n + 1 := by
  have hpos : 0 < 2 * n + b := by omega
  unfold bitLen
  rw [toBits_pos hpos, List.length_cons]
  have hdiv : (2 * n + b) / 2 = n := by omega
  rw [hdiv]

/-- Bit-doubling encoder used for prefix-free pairing over `{0, 1}`. -/
def doubleBits : List Bool → List Bool
  | [] => []
  | b :: bs => b :: b :: doubleBits bs

theorem doubleBits_length (bs : List Bool) : (doubleBits bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [doubleBits, ih]
    omega

/-- Standard prefix-free binary pairing encoding of `(n, k) ∈ ℕ × ℕ`:
    `doubleBits (toBits n) ++ [false, true] ++ toBits k`. -/
def encodePair (n k : Nat) : List Bool :=
  doubleBits (toBits n) ++ [false, true] ++ toBits k

theorem encodePair_length (n k : Nat) :
    (encodePair n k).length = 2 * bitLen n + 2 + bitLen k := by
  simp [encodePair, doubleBits_length, bitLen]
  omega

/-- Helper lemma: splitting `doubleBits a ++ [false, true] ++ b` uniquely recovers `a` and `b`. -/
theorem doubleBits_sep_injective {a₁ a₂ b₁ b₂ : List Bool}
    (h : doubleBits a₁ ++ [false, true] ++ b₁ = doubleBits a₂ ++ [false, true] ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil =>
      simp [doubleBits] at h
      exact ⟨rfl, h⟩
    | cons c cs =>
      simp [doubleBits] at h
      cases c <;> simp at h
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp [doubleBits] at h
      cases x <;> simp at h
    | cons y ys =>
      simp [doubleBits] at h
      rcases h with ⟨hxy, htail⟩
      subst hxy
      have htail' : doubleBits xs ++ [false, true] ++ b₁ = doubleBits ys ++ [false, true] ++ b₂ := by
        simpa [List.append_assoc] using htail
      have ⟨hxs, hb⟩ := ih htail'
      exact ⟨congrArg (List.cons x) hxs, hb⟩

theorem encodePair_injective {n₁ k₁ n₂ k₂ : Nat}
    (h : encodePair n₁ k₁ = encodePair n₂ k₂) : n₁ = n₂ ∧ k₁ = k₂ := by
  unfold encodePair at h
  have ⟨h1, h2⟩ := doubleBits_sep_injective h
  exact ⟨toBits_injective h1, toBits_injective h2⟩

end NeonLean
