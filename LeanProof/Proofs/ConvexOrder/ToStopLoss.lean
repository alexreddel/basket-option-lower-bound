import LeanProof.Proofs.ConvexOrder.StopLoss

/-! Convex order on real laws, using finite convex functions with finite expectations. -/

noncomputable section
open MeasureTheory Set

namespace Basket

theorem ConvexOrderLE.stopLoss_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    (h : ConvexOrderLE μ ν) (K : ℝ) :
    stopLoss μ K ≤ stopLoss ν K := by
  have hconv : ConvexOn ℝ univ (fun x : ℝ => max (x - K) 0) := by
    have ha : ConvexOn ℝ univ (fun x : ℝ => x - K) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      have he : a * x + b * y - K = a * (x - K) + b * (y - K) := by
        linear_combination K * hab
      exact he.le
    exact ha.sup (convexOn_const _ convex_univ)
  exact h _ hconv ((hμ.sub (integrable_const K)).sup (integrable_const 0))
    ((hν.sub (integrable_const K)).sup (integrable_const 0))

theorem convexOrder_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    (h₁ : ConvexOrderLE μ ν) (h₂ : ConvexOrderLE ν μ) : μ = ν :=
  measure_eq_of_stopLoss_eq μ ν hμ hν <|
    funext fun K => (h₁.stopLoss_le hμ hν K).antisymm (h₂.stopLoss_le hν hμ K)

end Basket
