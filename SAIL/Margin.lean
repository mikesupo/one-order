import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic

/- S.A.I.L. | Michael S. Moniz | Finite grouping for unknown supply times -/
namespace SAIL

-- x is the first estimated cost of this group, y the cost paid,
-- p an upper bound on charges from earlier groups, and t the group number.
theorem group_bound (t p x y : ℝ) (ht : 1 ≤ t)
    (hp : t*p ≤ (2*t-1)*x)
    (hy : (t+1)*y ≤ (2*t+3)*x) :
    (t*(t+1))*(p+y) ≤ (4*(t*(t+1))-1)*x := by
  have ht0 : 0 ≤ t := by linarith
  have A := mul_le_mul_of_nonneg_left hp (show 0 ≤ t+1 by linarith)
  have B := mul_le_mul_of_nonneg_left hy ht0
  linarith only [A, B]

-- z is the next group's first estimated cost. Maximality gives hz, even strictly.
theorem carry_bound (t p x y z : ℝ) (ht : 1 ≤ t) (hx : 0 ≤ x)
    (hp : t*p ≤ (2*t-1)*x)
    (hy : (t+1)*y ≤ (2*t+3)*x)
    (hz : (2*t+3)*x ≤ (t+1)*z) :
    (t+1)*(p+y) ≤ (2*(t+1)-1)*z := by
  have ht0 : 0 < t := by linarith
  have A := mul_le_mul_of_nonneg_left (group_bound t p x y ht hp hy)
    (show 0 ≤ t+1 by linarith)
  have B := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ t*(2*t+1) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < t*(t+1) by positivity)
  linarith only [A, B, hx]

-- T = t(t+1), Q = q(q+1), w a suffix weight, u the suffix estimate, m its optimum.
theorem absorb_error (T Q w u m : ℝ) (ht : 1 ≤ T) (hq : T ≤ Q)
    (hm : 0 ≤ m) (hw : T*w ≤ (4*T-1)*u)
    (hc : (4*Q)*u ≤ (4*Q+1)*m) : w ≤ 4*m := by
  have ht0 : 0 < T := by linarith
  have hq0 : 0 < Q := by linarith
  have A := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*Q by positivity)
  have B := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*T-1 by linarith)
  have C := mul_le_mul_of_nonneg_right hq hm
  apply le_of_mul_le_mul_left _ (show 0 < (4*Q)*T by positivity)
  linarith only [A, B, C, hm]

end SAIL

#print axioms SAIL.group_bound
#print axioms SAIL.carry_bound
#print axioms SAIL.absorb_error
