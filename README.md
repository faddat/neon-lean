# neon-lean

Lean 4 formalization and active proof-search workspace for investigating the computational complexity of the bounded divisor decision language:

$$\mathrm{DIV} = \{ (n, k) \in \mathbb{N} \times \mathbb{N} \mid \exists d,\, 1 < d \le k \land d \mid n \}$$

and its relationship to the deterministic polynomial-time class $\mathsf{P}$ and factoring-based cryptography.

## Toolchain & Verification

- **Lean 4:** `v4.36.0` (zero external dependencies; pure Lean 4 core)
- **Build & Axiom Audit:**
  ```bash
  lake build
  ```
  All 30 exported theorems in `NeonLean/AxiomCheck.lean` are verified via `#print axioms` to contain zero `sorry`, zero `admit`, and no custom axioms.

## Repository Layout

- `NeonLean/Encoding.lean` — Canonical LSB-first binary encoding `toBits`, bit-length `bitLen`, and prefix-free binary pairing `encodePair : ℕ → ℕ → List Bool` with length bounds and injectivity.
- `NeonLean/Complexity.lean` — Multi-tape deterministic Turing machines (`DTM`) with zipper tapes, `PolyBound`, the class `P` (`InP`), closure under complement (`InP_compl`), and oracle DTMs (`OracleDTM`, `InP_Oracle`) with `InP_subset_InP_Oracle` and `InP_Oracle_self`.
- `NeonLean/Div.lean` — Formal definition of `HasBoundedDivisor` and `DIV`, prime-factor and compositeness characterizations (`k = n - 1`, `k = ⌊√n⌋`), the exact factorial–GCD equivalence (`HasBoundedDivisor n k ↔ 1 < gcd(n, k!)`), verified logarithmic-query binary search for the least prime factor (`div_oracle_finds_least_prime_factor`), and an explicit linear-time DTM witnessing `DIV_k2 ∈ P`.
- `NeonLean/Crypto.lean` — Complete prime factorization via `DIV` in `≤ (bitLen n)²` queries (`factorAll_spec`), verified extended Euclidean algorithm & modular inverse (`egcd_spec`, `modInv_spec`), self-contained Fermat's Little Theorem (`fermat_little_pow`, `fermat_little`), full RSA key recovery & decryption break from `DIV` (`rsa_decrypt_correct`, `rsaRecoverKey_breaks_rsa`), and the two-way Rabin cryptosystem equivalence on semiprimes / Blum integers (`rabin_collision_factors_semiprime`, `crtCombine_spec`, `blum_prime_sqrt_correct`, `rabinInvertBlum_inverts`).
- `NeonLean/AxiomCheck.lean` — `#print axioms` audit across all exported theorems.
