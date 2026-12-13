import PhotoacousticResponse
import Mathlib.Tactic.NormNum

#print axioms PhotoacousticResponse.response_of_ne
#print axioms PhotoacousticResponse.response_same
#print axioms PhotoacousticResponse.response_swap
#print axioms PhotoacousticResponse.response_double
#print axioms PhotoacousticResponse.response_pos
#print axioms PhotoacousticResponse.sample_ratio
#print axioms PhotoacousticResponse.sample_rate_unique

open PhotoacousticResponse in
example (t : ℝ) :
    response 1 2 t = Real.exp (-t) - Real.exp (-2 * t) := by
  rw [response_of_ne 1 2 t (by norm_num)]
  norm_num
