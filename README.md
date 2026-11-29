# neon-lean

Lean 4 formalization and active proof-search workspace for investigating the computational complexity of the bounded divisor decision language:

$$\mathrm{DIV} = \{ (n, k) \in \mathbb{N} \times \mathbb{N} \mid \exists d,\, 1 < d \le k \land d \mid n \}$$

and its relationship to the deterministic polynomial-time class $\mathsf{P}$, factoring-based cryptography (RSA & Rabin), Pratt primality certificates ($\mathsf{NP} \cap \mathsf{coNP}$), and the relativization barrier.

## Toolchain & Verification

- **Lean 4:** `v4.36.0` (zero external dependencies; pure Lean 4 core)
- **Build & Axiom Audit:**
  ```bash
  lake build
  ```
  All 44 exported theorems in `NeonLean/AxiomCheck.lean` compile with zero warnings, zero `sorry`, zero `admit`, and are verified via `#print axioms` to use only Lean 4's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Repository Layout

- `NeonLean/Encoding.lean` — Canonical LSB-first binary encoding `toBits`, bit-length `bitLen`, and prefix-free binary pairing `encodePair : ℕ → ℕ → List Bool` with length bounds and injectivity.
- `NeonLean/Complexity.lean` — Multi-tape deterministic Turing machines (`DTM`) with zipper tapes, `PolyBound`, the class `P` (`InP`), closure under complement (`InP_compl`), and oracle DTMs (`OracleDTM`, `InP_Oracle`) with `InP_subset_InP_Oracle` and `InP_Oracle_self`.
- `NeonLean/Div.lean` — Formal definition of `HasBoundedDivisor` and `DIV`, prime-factor and compositeness characterizations (`k = n - 1`, `k = ⌊√n⌋`), the exact factorial–GCD equivalence (`HasBoundedDivisor n k ↔ 1 < gcd(n, k!)`), verified logarithmic-query binary search for the least prime factor (`div_oracle_finds_least_prime_factor`), and an explicit linear-time DTM witnessing `DIV_k2 ∈ P`.
- `NeonLean/Crypto.lean` — **Milestone 1 (Cryptographic Reductions):** Complete prime factorization via `DIV` in `≤ (bitLen n)²` queries (`factorAll_spec`), extended Euclidean algorithm & modular inverse (`egcd_spec`, `modInv_spec`), self-contained Fermat's Little Theorem (`fermat_little_pow`, `fermat_little`), full RSA key recovery & decryption break (`rsa_decrypt_correct`, `rsaRecoverKey_breaks_rsa`), and two-way Rabin cryptosystem equivalence on semiprimes / Blum integers (`rabin_collision_factors_semiprime`, `crtCombine_spec`, `blum_prime_sqrt_correct`, `rabinInvertBlum_inverts`).
- `NeonLean/Relativization.lean` — **Milestone 2 (Relativization Barrier):** Relativized `NP^O` and `coNP^O` (`InNP_Oracle`, `InCoNP_Oracle`) via verifier `OracleDTM`s, injective Gödel enumeration of `OracleDTM` (`enumSpec_surjective`), query-trace oracle-agreement lemma (`runFrom_congr_of_queries`), explicit 6-state 2-tape linear-time oracle verifier (`tagVerifier`), and the diagonalizing unique-witness oracle proving `∃ A L, InNP_Oracle A L ∧ InCoNP_Oracle A L ∧ ¬ InP_Oracle A L` alongside `∃ B, InP_Oracle B DIV`.
- `NeonLean/Pratt.lean` — **Milestone 3 (Pratt Certificates & `DIV ∈ NP ∩ coNP`):** Multiplicative order modulo `n` (`modOrder`), Lagrange's polynomial root bound over `ℤ/pℤ` (`monic_roots_le_deg`), Gauss's Primitive Root Theorem (`exists_primitive_root`), inductive Pratt primality witness trees (`PrattCert`) with soundness (`PrattCert.sound`), tight logarithmic node bound (`2 * 2^nodeCount ≤ p^2`, `nodeCount < 2 * bitLen p`), completeness (`PrattCert.complete`), and polynomial-size `NP` / `coNP` certificate characterizations of `DIV` (`DIV_yes_cert_iff`, `DIV_no_cert_iff`).
- `NeonLean/AxiomCheck.lean` — `#print axioms` audit across all 44 exported theorems.
