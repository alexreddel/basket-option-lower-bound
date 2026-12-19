import LeanProof.Proofs.Finance.PutCallParity
import LeanProof.Proofs.Ranks.RankLaws

/-! The call curve determines the law, including masses at strike points. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Basket

def stopLoss (μ : Measure ℝ) (K : ℝ) : ℝ :=
  ∫ x, max (x - K) 0 ∂μ

theorem stopLoss_sum {n : ℕ} (law : Measure (Vec n)) (K : ℝ) :
    stopLoss (law.map total) K = call law K := by
  exact integral_map (continuous_total.measurable.aemeasurable)
    (((continuous_id.sub continuous_const).max continuous_const).measurable.aestronglyMeasurable)

private theorem tendsto_stopLoss_slope_pointwise (x K : ℝ) :
    Tendsto (fun t => (max (x - t) 0 - max (x - K) 0) / (t - K)) (𝓝[>] K)
      (𝓝 ((Ioi K).indicator (fun _ => (-1 : ℝ)) x)) := by
  by_cases hx : K < x
  · have hRight : ∀ᶠ t in 𝓝[>] K, K < t := self_mem_nhdsWithin
    have hLeft : ∀ᶠ t in 𝓝[>] K, t < x :=
      (show ∀ᶠ t in 𝓝 K, t < x from Iio_mem_nhds hx).filter_mono nhdsWithin_le_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [hRight, hLeft] with t ht htx
    rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr htx.le),
      max_eq_left (sub_nonneg.mpr hx.le)]
    apply (eq_div_iff (sub_ne_zero.mpr ht.ne')).mpr
    ring
  · apply tendsto_const_nhds.congr'
    filter_upwards [show ∀ᶠ t in 𝓝[>] K, K < t from self_mem_nhdsWithin] with t ht
    have hx' := le_of_not_gt hx
    rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (hx'.trans ht.le)),
      max_eq_right (sub_nonpos.mpr hx'), sub_self, zero_div]

/-- The right derivative of the upper partial moment is minus the strict upper tail. -/
theorem hasDerivWithinAt_stopLoss_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x) μ) (K : ℝ) :
    HasDerivWithinAt (stopLoss μ) (-(μ.real (Ioi K))) (Ioi K) K := by
  have hCall (t : ℝ) : Integrable (fun x : ℝ => max (x - t) 0) μ :=
    (hi.sub (integrable_const t)).sup (integrable_const 0)
  let F (t x : ℝ) := (max (x - t) 0 - max (x - K) 0) / (t - K)
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F)
    (f := (Ioi K).indicator (fun _ => (-1 : ℝ))) (fun _ => 1)
    (Eventually.of_forall fun t => (((hCall t).sub (hCall K)).div_const _).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => by
      by_cases h : t = K
      · subst t
        simp [F]
      unfold F
      rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr h))]
      have he := abs_max_sub_max_le_abs (x - t) (x - K) (0 : ℝ)
      rwa [show x - t - (x - K) = -(t - K) by ring, abs_neg] at he)
    (integrable_const _) (Eventually.of_forall fun x => tendsto_stopLoss_slope_pointwise x K)
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_neg, mul_one] at ht
  have hs (t : ℝ) : (∫ x, F t x ∂μ) = slope (stopLoss μ) K t := by
    change (∫ x, (max (x - t) 0 - max (x - K) 0) / (t - K) ∂μ) = _
    rw [integral_div, integral_sub (hCall t) (hCall K), slope_def_field]
    rfl
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  exact ht.congr fun t => hs t

/-- The strict-tail right derivative recovers the CDF, even at an atom. -/
theorem cdf_eq_one_add_stopLoss_deriv (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) (K : ℝ) :
    ProbabilityTheory.cdf μ K = 1 + derivWithin (stopLoss μ) (Ioi K) K := by
  rw [(hasDerivWithinAt_stopLoss_right μ hμ K).derivWithin
    (uniqueDiffWithinAt_Ioi K), ProbabilityTheory.cdf_eq_real, ← compl_Ioi]
  rw [measureReal_compl measurableSet_Ioi]
  simp [sub_eq_add_neg]

theorem measure_eq_of_stopLoss_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    (h : stopLoss μ = stopLoss ν) : μ = ν := by
  apply Measure.ext_of_Iic
  intro K
  have he := (cdf_eq_one_add_stopLoss_deriv μ hμ K).trans
    (by rw [h, ← cdf_eq_one_add_stopLoss_deriv ν hν K])
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

end Basket
