module

public import PhotoacousticResponse.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact two-sample calibration in the idealized model

This is a consequence of the toy forward model, not an inference guarantee
for noisy traces or for general instrument responses.
-/

@[expose] public section

namespace PhotoacousticResponse

open Real

private theorem exp_twice (a t : ℝ) :
    exp (-a * (2 * t)) = exp (-a * t) * exp (-a * t) := by
  rw [← exp_add]
  congr 1
  ring

/-- The two-time identity includes the coincident-rate case. -/
theorem response_double (a b t : ℝ) :
    response a b (2 * t) = (exp (-a * t) + exp (-b * t)) * response a b t := by
  by_cases h : a = b
  · subst b
    rw [response_same, response_same, exp_twice]
    ring
  · rw [response_of_ne a b (2 * t) h, response_of_ne a b t h, exp_twice, exp_twice]
    field_simp [sub_ne_zero.mpr (Ne.symm (show a ≠ b from h))]
    ring

/-- The ideal unit-amplitude trace cannot vanish at positive times. -/
theorem response_pos (a b t : ℝ) (ht : 0 < t) : 0 < response a b t := by
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [response_of_ne a b t hab.ne]
    exact div_pos
      (sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hab) ht)))
      (sub_pos.mpr hab)
  · subst b
    rw [response_same]
    exact mul_pos ht (exp_pos _)
  · rw [response_of_ne a b t hab.ne.symm]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hab) ht)))
      (sub_neg.mpr hab)

/-- With nonzero constant gain, two exact positive-time samples determine
the sum of the two per-step exponential factors. -/
theorem sample_ratio (a b t gain : ℝ) (ht : 0 < t) (hg : gain ≠ 0) :
    (gain * response a b (2 * t)) / (gain * response a b t) =
      exp (-a * t) + exp (-b * t) := by
  apply (div_eq_iff (mul_ne_zero hg (response_pos a b t ht).ne')).2
  rw [response_double]
  ring

/-- When the instrument rate `b` is fixed and calibrated, equal sample ratios
imply equal sample rates even if the two constant gains differ. -/
theorem sample_rate_unique (a a' b t g g' : ℝ) (ht : 0 < t) (hg : g ≠ 0)
    (hg' : g' ≠ 0)
    (h : (g * response a b (2 * t)) / (g * response a b t) =
      (g' * response a' b (2 * t)) / (g' * response a' b t)) :
    a = a' := by
  rw [sample_ratio a b t g ht hg, sample_ratio a' b t g' ht hg'] at h
  have he := exp_injective (add_right_cancel h)
  exact neg_injective (mul_right_cancel₀ ht.ne' he)

end PhotoacousticResponse
