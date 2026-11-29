# neon-lean

Lean 4 formalization and active proof-search workspace for investigating the computational complexity of the bounded divisor decision language:

$$\mathrm{DIV} = \{ (n, k) \in \mathbb{N} \times \mathbb{N} \mid \exists d,\, 1 < d \le k \land d \mid n \}$$

and its connections to the deterministic polynomial-time class $\mathsf{P}$, factoring-based cryptography (RSA & Rabin), algebraic straight-line program complexity (Shub–Smale $\tau$-complexity & Strassen BSGS), zero-oracle deterministic RSA attacks (Pollard $p-1$, Fermat close primes, Wiener's small-$d$ continued-fraction attack, and Williams' $p+1$ Lucas-sequence attack), Pratt primality certificates ($\mathsf{NP} \cap \mathsf{coNP}$), and the relativization barrier.

## Toolchain & Verification

- **Lean 4:** `v4.36.0` (zero external dependencies; pure Lean 4 core)
- **Build & Axiom Audit:**
  ```bash
  lake build
  ```
  All **81 exported theorems** in `NeonLean/AxiomCheck.lean` compile with zero warnings, zero `sorry`, zero `admit`, and are verified via `#print axioms` to depend only on Lean 4's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Repository Layout

### Foundations
- `NeonLean/Encoding.lean` — Canonical LSB-first binary encoding `toBits`, bit-length `bitLen`, and prefix-free binary pairing `encodePair : ℕ → ℕ → List Bool` with length bounds and injectivity.
- `NeonLean/Complexity.lean` — Multi-tape deterministic Turing machines (`DTM`) with zipper tapes, `PolyBound`, `InP`, closure under complement (`InP_compl`), and oracle DTMs (`OracleDTM`, `InP_Oracle`) with `InP_subset_InP_Oracle` and `InP_Oracle_self`.
- `NeonLean/Div.lean` — Formal `HasBoundedDivisor` and `DIV`, prime-factor and compositeness characterizations (`k = n - 1`, `k = ⌊√n⌋`), the exact factorial–GCD equivalence (`HasBoundedDivisor n k ↔ 1 < gcd(n, k!)`), verified logarithmic-query binary search (`div_oracle_finds_least_prime_factor`), and an explicit linear-time DTM witnessing `DIV_k2 ∈ P`.

### Direction B — Cryptographic Reductions, Relativization Barrier & `NP ∩ coNP`
- `NeonLean/Crypto.lean` — Complete prime factorization via `DIV` in `≤ (bitLen n)²` queries (`factorAll_spec`), extended Euclidean algorithm & modular inverse (`egcd_spec`, `modInv_spec`), self-contained Fermat's Little Theorem (`fermat_little_pow`, `fermat_little`), full RSA key recovery & decryption break (`rsa_decrypt_correct`, `rsaRecoverKey_breaks_rsa`), and two-way Rabin equivalence on semiprimes / Blum integers (`rabin_collision_factors_semiprime`, `crtCombine_spec`, `blum_prime_sqrt_correct`, `rabinInvertBlum_inverts`).
- `NeonLean/Relativization.lean` — Relativized `InNP_Oracle` and `InCoNP_Oracle`, injective Gödel enumeration of `OracleDTM` (`enumSpec_surjective`), query-trace agreement (`runFrom_congr_of_queries`), explicit 6-state 2-tape linear-time oracle verifier (`tagVerifier`), and diagonalizing unique-witness oracle proving `∃ A L, InNP_Oracle A L ∧ InCoNP_Oracle A L ∧ ¬ InP_Oracle A L` alongside `∃ B, InP_Oracle B DIV`.
- `NeonLean/Pratt.lean` — Multiplicative order (`modOrder`), Lagrange's polynomial root bound over `ℤ/pℤ` (`monic_roots_le_deg`), Gauss's Primitive Root Theorem (`exists_primitive_root`), inductive Pratt witness trees (`PrattCert`) with soundness (`PrattCert.sound`), tight logarithmic node bound (`2 * 2^nodeCount ≤ p^2`, `nodeCount < 2 * bitLen p`), completeness (`PrattCert.complete`), and polynomial-size `NP ∩ coNP` certificate characterizations of `DIV` (`DIV_yes_cert_iff`, `DIV_no_cert_iff`).

### Direction A — Algebraic Complexity, Offensive Cryptanalysis & Shub–Smale Barrier
- `NeonLean/AlgebraicAttack.lean` — General `k`-smooth divisor-indicator multiples (`IsSmoothMultiple`), modular straight-line programs (`ModSLP`) over `ℤ/Nℤ`, the SLP-to-RSA kill chain (`modSLP_breaks_rsa`), Strassen's exact `O(√k)` baby-step giant-step factorization (`strassen_factorial_bsgs`, `hasBoundedDivisor_iff_strassen_bsgs`), and a verified baseline `ModSLP` compiler for `k! mod N` (`naiveFactorialSLP_eval`).
- `NeonLean/WeakKeys.lean` — `lcmUpTo B`, `IsPowersmooth B m → m ∣ lcmUpTo B ∣ B!`, verified binary modular exponentiation (`powMod_eq`), Pollard's `p - 1` deterministic RSA break (`pollard_pm1_factors_rsa`, `pollard_pm1_breaks_rsa`, `pollard_pm1_powersmooth_breaks_rsa`), and Fermat's close-prime RSA break with exact step bound `s - ceilSqrt N ≤ (q - p)^2 / (8 * √N)` (`fermat_steps_exact_bound`, `fermatFactor_breaks_rsa`).
- `NeonLean/ShubSmaleBarrier.lean` — Exact integer straight-line programs (`IntSLP`, Shub–Smale `τ`-complexity), exact modular homomorphism (`IntSLP.toModSLP_eval`), double-exponential growth in linear size (`τ(2^(2^k)) ≤ k + 2`), universal double-exponential magnitude bound (`|P.eval| ≤ 2^(2^s)`), the formal target conjecture `ShubSmaleSmoothHard`, and proofs that refuting `ShubSmaleSmoothHard` yields a modulus-independent `poly(log k)`-size circuit family breaking EVERY RSA key (`neg_shubSmaleSmoothHard_breaks_rsa`) and inverting EVERY Blum-Rabin trapdoor (`neg_shubSmaleSmoothHard_inverts_blum_rabin`).
- `NeonLean/WienerAttack.lean` — Continued fractions (`convergents`, `evalCFPair`, `evalCFWithTail_eq_linear`, determinant identity `evalCFPair_det`), parity-adjustable canonical continued fractions, Legendre's Best-Approximation Theorem (`legendre_convergent`), and Wiener's zero-oracle deterministic small-private-exponent RSA break (`wienerAttack_breaks_rsa`) recovering `(p, q, d)` whenever `q < p < 2q` and `81 d^4 < N`.
- `NeonLean/WilliamsAttack.lean` — Lucas sequence `V_k(P)` with addition law (`lucasV_add`) and verified `O(bitLen k)` Montgomery binary ladder (`lucasVMod_eq`), Euler's Criterion for quadratic non-residues (`euler_criterion_nonresidue`), quadratic ring `ℤ[√D]` Frobenius conjugation (`quadInt_frobenius_nqr`), Lucas periodicity (`lucasV_mul_succ_mod_prime`), and Williams' `p + 1` zero-oracle deterministic RSA breaks (`williams_pp1_factors_rsa`, `williams_pp1_breaks_rsa`, `williams_pp1_powersmooth_breaks_rsa`) breaking even safe-prime RSA keys when `p + 1` is `B`-powersmooth.

### Audit
- `NeonLean/AxiomCheck.lean` — `#print axioms` verification for all 81 exported theorems.
