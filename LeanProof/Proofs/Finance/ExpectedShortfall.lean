import LeanProof.Proofs.ConvexOrder.StopLoss
import LeanProof.Proofs.Ranks.Quantiles

/-! Upper expected shortfall and its attained scalar minimization formula. -/

noncomputable section
open MeasureTheory Set Filter

namespace Basket

def expectedShortfall (μ : Measure ℝ) (α : ℝ) : ℝ :=
  (∫ u in Ioo α 1, quantile μ u) / (1 - α)

private theorem stopLoss_eq_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : ℝ) :
    stopLoss μ K = ∫ u, max (quantile μ u - K) 0 ∂uniform01 := by
  unfold stopLoss
  nth_rw 1 [← map_quantile_uniform01 μ]
  exact integral_map (measurable_quantile μ).aemeasurable
    (((continuous_id.sub continuous_const).max continuous_const).measurable.aestronglyMeasurable)

theorem expectedShortfall_le_strike (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (K : ℝ) :
    expectedShortfall μ α ≤ K + stopLoss μ K / (1 - α) := by
  let A := Ioo α 1
  have hA : A ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hα.1.le le_rfl
  have hQ := integrable_quantile μ hμ
  have htail := hQ.mono_measure (Measure.restrict_mono hA le_rfl)
  have hCall : Integrable (fun u => max (quantile μ u - K) 0) uniform01 :=
    (hQ.sub (integrable_const K)).sup (integrable_const 0)
  have hInt :
      (∫ u in A, quantile μ u - K) ≤ stopLoss μ K := by
    rw [stopLoss_eq_quantile]
    calc
      _ ≤ ∫ u in A, max (quantile μ u - K) 0 :=
        integral_mono (htail.sub (integrable_const K))
          (hCall.mono_measure (Measure.restrict_mono hA le_rfl)) (fun _ => le_max_left _ _)
      _ ≤ _ := integral_mono_measure (Measure.restrict_mono hA le_rfl)
        (Eventually.of_forall fun _ => le_max_right _ _) hCall
  rw [integral_sub htail (integrable_const K), setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2.le), smul_eq_mul] at hInt
  unfold expectedShortfall
  have hr := sub_pos.mpr hα.2
  rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
  change (∫ u in A, quantile μ u) - (1 - α) * K ≤ stopLoss μ K at hInt
  linarith

theorem expectedShortfall_eq_at_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    expectedShortfall μ α = quantile μ α + stopLoss μ (quantile μ α) / (1 - α) := by
  let K := quantile μ α
  let A := Ioo α 1
  have hA : A ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hα.1.le le_rfl
  have hQ := integrable_quantile μ hμ
  have htail := hQ.mono_measure (Measure.restrict_mono hA le_rfl)
  have hc :
      stopLoss μ K = ∫ u in A, quantile μ u - K := by
    rw [stopLoss_eq_quantile, ← Measure.restrict_restrict_of_subset hA,
      ← integral_indicator (show MeasurableSet A from measurableSet_Ioo)]
    apply integral_congr_ae
    filter_upwards [ae_rank_mem] with u hu
    by_cases h : α < u
    · have hmem : u ∈ A := ⟨h, hu.2⟩
      rw [indicator_of_mem hmem, max_eq_left
        (sub_nonneg.mpr (monotoneOn_quantile μ hα hu h.le))]
    · have hmem : u ∉ A := fun hm => h hm.1
      rw [indicator_of_notMem hmem, max_eq_right
        (sub_nonpos.mpr (monotoneOn_quantile μ hu hα (le_of_not_gt h)))]
  rw [integral_sub htail (integrable_const K), setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2.le), smul_eq_mul] at hc
  change (∫ u in A, quantile μ u) / (1 - α) = K + stopLoss μ K / (1 - α)
  rw [hc]
  field_simp [sub_ne_zero.mpr hα.2.ne']
  ring

/-- Expected shortfall inherits minimization of the whole call curve. -/
theorem expectedShortfall_le_of_stopLoss_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x : ℝ => x) μ)
    (hν : Integrable (fun x : ℝ => x) ν) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : ∀ K, stopLoss μ K ≤ stopLoss ν K) :
    expectedShortfall μ α ≤ expectedShortfall ν α := by
  rw [expectedShortfall_eq_at_quantile ν hν hα]
  exact (expectedShortfall_le_strike μ hμ hα (quantile ν α)).trans
    (add_le_add_right (div_le_div_of_nonneg_right (h _) (sub_nonneg.mpr hα.2.le)) _)

end Basket
