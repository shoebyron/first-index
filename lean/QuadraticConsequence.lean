import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! In degree two the binomial normalization of a + b t + c t² is
a + 2 b t + c t².  A strict first-index failure excludes all real zeros. -/

namespace BadalovQuadratic

theorem normalized_positive (a b c : ℝ) (hc : 0 < c) (hd : b^2 < a*c) (t : ℝ) :
    0 < a + 2*b*t + c*t^2 := by
  have hprod : 0 < c * (a + 2*b*t + c*t^2) := by
    nlinarith only [sq_nonneg (b+c*t), hd]
  exact (mul_pos_iff_of_pos_left hc).mp hprod

end BadalovQuadratic

#print axioms BadalovQuadratic.normalized_positive
