import Mathlib

/-! Elementary algebraic identities and inequalities used in the proof. -/
namespace Basket.Elementary

-- A universal bound and an equality witness establish both optima.
theorem sandwich {X P : Type*} (cost : X → ℝ) (bound : P → ℝ)
    (h : ∀ x p, bound p ≤ cost x) (x : X) (p : P) (he : cost x = bound p) :
    (∀ q, bound q ≤ bound p) ∧ (∀ y, cost x ≤ cost y) := by
  constructor
  · intro q
    exact (h x q).trans (le_of_eq he)
  · intro y
    exact (le_of_eq he).trans (h y p)

-- H. Moving conditional coordinates toward a vector of sum one.
theorem put_contract (s t : ℝ) (ht : t ≤ 1) :
    max (1 - (t + (1 - t) * s)) 0 = (1 - t) * max (1 - s) 0 := by
  have ha : 1 - (t + (1 - t) * s) = (1 - t) * (1 - s) := by ring
  rw [ha]
  rcases le_total 0 (1 - s) with h | h
  · rw [max_eq_left (mul_nonneg (sub_nonneg.mpr ht) h), max_eq_left h]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) h),
        max_eq_right h, mul_zero]

-- D. The constant subtracted from each partial derivative cancels in transfers.
theorem transfer (aj ak cj ck uj uk U : ℝ) :
    2 * (ak * ck + uk) - 2 * (aj * cj + uj) =
      2 * ((ak * ck - (U - uk)) - (aj * cj - (U - uj))) := by ring

-- S. The quadratic Taylor coefficient has the desired sign and magnitude.
theorem taylor_coeff (z d f k phi eta : ℝ) (h : phi * eta = k - f) :
    -phi * (z * d ^ 2 / 2 + eta) + z * phi * d ^ 2 / 2 = f - k := by
  linear_combination -h

-- S. Use this after bounding a remainder by half the positive quadratic gain.
theorem slack_absurd (E t err : ℝ) (he : 0 < E) (ht : 0 < t)
    (hsmall : err ≤ E * t ^ 2 / 2) (h : E * (1 + t ^ 2) ≤ E + err) : False := by
  have hp : 0 < E * t ^ 2 := mul_pos he (pow_pos ht 2)
  linarith

-- Put-call parity before discounting.
theorem put_call (s k : ℝ) : max (k - s) 0 = max (s - k) 0 + k - s := by
  rcases le_total s k with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring


theorem complete_square (μ s z : ℝ) :
    μ + s * z - z ^ 2 / 2 = μ + s ^ 2 / 2 - (z - s) ^ 2 / 2 := by ring

theorem normal_tail_derivative_algebra (x tail density : ℝ) (hd : density ≠ 0) :
    tail / density - density * (x / density) -
        x * density * (-(x * tail) / density ^ 2) =
      ((1 + x ^ 2) * tail - x * density) / density := by
  field_simp
  <;> ring

theorem weighted_square (a b v w : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * v ^ 2 + b * w ^ 2) * (1 / a + 1 / b) - (v + w) ^ 2 =
      (a * v - b * w) ^ 2 / (a * b) := by
  field_simp
  <;> ring

theorem boundary_average_shift (n t : ℝ) :
    ((-(1 - 1 / n) * t) + (t / n)) / 2 = (1 / n - 1 / 2) * t := by
  ring

theorem slack_mixture (f κ t : ℝ) :
    (f + t ^ 2 * (f - κ) + t ^ 2 * κ) / (1 + t ^ 2) = f := by
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp
  <;> ring

end Basket.Elementary
