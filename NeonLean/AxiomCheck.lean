/-
  NeonLean/AxiomCheck.lean

  Explicit `#print axioms` audit for every claimed theorem in `NeonLean`,
  ensuring zero `sorryAx` and zero custom axioms.
-/

import NeonLean.Encoding
import NeonLean.Complexity
import NeonLean.Div
import NeonLean.Crypto
import NeonLean.Relativization
import NeonLean.Pratt
import NeonLean.AlgebraicAttack
import NeonLean.WeakKeys
import NeonLean.ShubSmaleBarrier
import NeonLean.WienerAttack
import NeonLean.WilliamsAttack

#print axioms NeonLean.fromBits_toBits
#print axioms NeonLean.toBits_injective
#print axioms NeonLean.encodePair_injective
#print axioms NeonLean.encodePair_length
#print axioms NeonLean.InP_empty
#print axioms NeonLean.InP_univ
#print axioms NeonLean.InP_compl
#print axioms NeonLean.InP_subset_InP_Oracle
#print axioms NeonLean.InP_Oracle_self
#print axioms NeonLean.DIV_encodePair_iff
#print axioms NeonLean.hasBoundedDivisor_iff_exists_prime
#print axioms NeonLean.hasBoundedDivisor_mono
#print axioms NeonLean.hasBoundedDivisor_pred_iff_not_prime
#print axioms NeonLean.hasBoundedDivisor_sqrt_iff_not_prime
#print axioms NeonLean.hasBoundedDivisor_iff_gcd_factorial
#print axioms NeonLean.binarySearchFirst_spec
#print axioms NeonLean.binarySearchFirst_queries_le_bitLen
#print axioms NeonLean.div_oracle_finds_least_prime_factor
#print axioms NeonLean.DIV_k2_inP
#print axioms NeonLean.factorAll_spec
#print axioms NeonLean.egcd_spec
#print axioms NeonLean.modInv_spec
#print axioms NeonLean.fermat_little_pow
#print axioms NeonLean.fermat_little
#print axioms NeonLean.rsa_decrypt_correct
#print axioms NeonLean.rsaRecoverKey_breaks_rsa
#print axioms NeonLean.rabin_collision_factors_semiprime
#print axioms NeonLean.crtCombine_spec
#print axioms NeonLean.blum_prime_sqrt_correct
#print axioms NeonLean.rabinInvertBlum_inverts
#print axioms NeonLean.enumSpec_surjective
#print axioms NeonLean.diagLang_not_inP_Oracle
#print axioms NeonLean.diagLang_inNP_Oracle
#print axioms NeonLean.diagLang_inCoNP_Oracle
#print axioms NeonLean.relativization_barrier_NP_inter_coNP_ne_P
#print axioms NeonLean.relativization_collapse_DIV
#print axioms NeonLean.PrattCert.sound
#print axioms NeonLean.PrattCert.two_mul_pow_nodeCount_le
#print axioms NeonLean.PrattCert.nodeCount_lt_two_bitLen
#print axioms NeonLean.monic_roots_le_deg
#print axioms NeonLean.exists_primitive_root
#print axioms NeonLean.PrattCert.complete
#print axioms NeonLean.DIV_yes_cert_iff
#print axioms NeonLean.DIV_no_cert_iff
#print axioms NeonLean.factorial_isSmoothMultiple
#print axioms NeonLean.hasBoundedDivisor_iff_gcd_smoothMultiple
#print axioms NeonLean.hasBoundedDivisor_iff_gcd_smoothMultiple_mod
#print axioms NeonLean.slpDivOracle_correct
#print axioms NeonLean.modSLP_breaks_rsa
#print axioms NeonLean.strassen_factorial_bsgs
#print axioms NeonLean.hasBoundedDivisor_iff_strassen_bsgs
#print axioms NeonLean.naiveFactorialSLP_size
#print axioms NeonLean.naiveFactorialSLP_eval
#print axioms NeonLean.lcmUpTo_isSmoothMultiple
#print axioms NeonLean.IsPowersmooth.dvd_lcmUpTo
#print axioms NeonLean.powMod_eq
#print axioms NeonLean.pollard_pm1_factors_rsa
#print axioms NeonLean.pollard_pm1_breaks_rsa
#print axioms NeonLean.pollard_pm1_powersmooth_breaks_rsa
#print axioms NeonLean.fermat_steps_exact_bound
#print axioms NeonLean.fermatFactor_breaks_rsa
#print axioms NeonLean.IntSLP.toModSLP_size
#print axioms NeonLean.IntSLP.toModSLP_eval
#print axioms NeonLean.IntSLP.toModSLP_eval_of_nat
#print axioms NeonLean.doubleExpSLP_size
#print axioms NeonLean.doubleExpSLP_eval
#print axioms NeonLean.IntSLP.eval_natAbs_le
#print axioms NeonLean.neg_shubSmaleSmoothHard_breaks_rsa
#print axioms NeonLean.neg_shubSmaleSmoothHard_inverts_blum_rabin
#print axioms NeonLean.evalCFWithTail_eq_linear
#print axioms NeonLean.evalCFPair_det
#print axioms NeonLean.legendre_convergent
#print axioms NeonLean.wienerAttack_breaks_rsa
#print axioms NeonLean.lucasV_add
#print axioms NeonLean.lucasVMod_eq
#print axioms NeonLean.euler_criterion_nonresidue
#print axioms NeonLean.quadInt_frobenius_nqr
#print axioms NeonLean.lucasV_mul_succ_mod_prime
#print axioms NeonLean.williams_pp1_factors_rsa
#print axioms NeonLean.williams_pp1_breaks_rsa
#print axioms NeonLean.williams_pp1_powersmooth_breaks_rsa
