/-
  NeonLean/AxiomCheck.lean

  Explicit `#print axioms` audit for every claimed theorem in `NeonLean`,
  ensuring zero `sorryAx` and zero custom axioms.
-/

import NeonLean.Encoding
import NeonLean.Complexity
import NeonLean.Div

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
