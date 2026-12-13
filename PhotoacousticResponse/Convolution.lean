module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Causal convolution of two exponential responses

The instrument is idealized by a single exponential. This is a special case
of the forward response in Crippa, Vecli and Viappiani, §2.3, equations (14)–(15).
-/

@[expose] public section

namespace PhotoacousticResponse

open Real intervalIntegral

/-- The measured response in the unit-amplitude two-exponential model.
The interval integral also defines a mathematical extension to negative time;
the causal interpretation here is only for nonnegative time. -/
noncomputable def response (a b t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, exp (-a * s) * exp (-b * (t - s))

private theorem factor (a b t s : ℝ) :
    exp (-a * s) * exp (-b * (t - s)) = exp (-b * t) * exp ((b - a) * s) := by
  rw [← exp_add, ← exp_add]
  congr 1
  ring

/-- Exact convolution for distinct rates. -/
theorem response_of_ne (a b t : ℝ) (h : a ≠ b) :
    response a b t = (exp (-a * t) - exp (-b * t)) / (b - a) := by
  have hn : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hi : (∫ s in (0 : ℝ)..t, exp ((b - a) * s)) =
      (exp ((b - a) * t) - 1) / (b - a) := by
    apply (eq_div_iff hn).2
    rw [mul_comm, intervalIntegral.mul_integral_comp_mul_left, mul_zero,
      integral_exp, exp_zero]
  have he : exp (-b * t) * exp ((b - a) * t) = exp (-a * t) := by
    rw [← exp_add]
    congr 1
    ring
  unfold response
  simp_rw [factor a b t]
  rw [integral_const_mul, hi, ← mul_div_assoc, mul_sub, he, mul_one]

/-- At equal rates the integrand is constant in the integration variable. -/
theorem response_same (a t : ℝ) :
    response a a t = t * exp (-a * t) := by
  unfold response
  simp_rw [factor a a t, sub_self, zero_mul, exp_zero, mul_one]
  rw [integral_const, sub_zero, smul_eq_mul]

/-- Interchanging the two rates gives the same exact waveform. -/
theorem response_swap (a b t : ℝ) :
    response a b t = response b a t := by
  by_cases h : a = b
  · subst b
    rfl
  · have hab : a ≠ b := h
    have hba : b ≠ a := Ne.symm hab
    rw [response_of_ne a b t hab, response_of_ne b a t hba]
    field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hba]
    ring

end PhotoacousticResponse
