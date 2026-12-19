import LeanProof.Proofs.Ranks.UniformRanks

/-! Generalized quantiles of real probability laws, including atoms. -/

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

namespace Basket

/-- The left generalized quantile, with arbitrary endpoint values. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ cdf μ x} else 0

private theorem cdf_level_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u < 1) :
    {x | u ≤ cdf μ x}.Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu)).exists
  exact ⟨x, hx.le⟩

private theorem cdf_level_bddBelow (μ : Measure ℝ) {u : ℝ} (hu : 0 < u) :
    BddBelow {x | u ≤ cdf μ x} := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu)).exists
  refine ⟨x, fun y hy => ?_⟩
  by_contra! hyx
  exact hx.not_ge (hy.trans (monotone_cdf μ hyx.le))

theorem quantile_le_iff (μ : Measure ℝ) {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  classical
  simp only [quantile, hu, ite_true]
  have hb := cdf_level_bddBelow μ hu.1
  have hs := cdf_level_nonempty μ hu.2
  refine ⟨fun hx => ?_, fun hx => csInf_le hb hx⟩
  have hlim := ((cdf μ).right_continuous x).mono (Ioi_subset_Ici_self (a := x))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨z, hz, hzy⟩ := (csInf_lt_iff hb hs).mp (hx.trans_lt (show x < y from hy))
  exact (show u ≤ cdf μ z from hz).trans (monotone_cdf μ hzy.le)

theorem monotoneOn_quantile (μ : Measure ℝ) : MonotoneOn (quantile μ) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  exact (quantile_le_iff μ hu).2 (huv.trans ((quantile_le_iff μ hv).1 le_rfl))

theorem measurable_quantile (μ : Measure ℝ) : Measurable (quantile μ) := by
  apply measurable_of_Iic
  intro x
  classical
  have h : quantile μ ⁻¹' Iic x =
      (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {u : ℝ | 0 ≤ x}) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, quantile_le_iff μ hu]
    · simp [hu, quantile]
  have hd : MeasurableSet {u : ℝ | 0 ≤ x} := by
    by_cases hx : 0 ≤ x <;> simp [hx]
  rw [h]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter hd)

theorem map_quantile_uniform01 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (quantile μ) uniform01 = μ := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic,
    uniform01, Measure.restrict_apply ((measurable_quantile μ) measurableSet_Iic)]
  have heq : quantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Iic (cdf μ x) ∩ Ioo (0 : ℝ) 1 := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> simp [hu, quantile_le_iff μ]
  rw [heq, ← ofReal_cdf]
  rcases eq_or_lt_of_le (cdf_le_one μ x) with hh | hh
  · have hsub : Ioo (0 : ℝ) 1 ⊆ Iic 1 := fun _ hu => hu.2.le
    rw [hh, inter_eq_right.mpr hsub, Real.volume_Ioo]
    norm_num
  · have h₂ : Iic (cdf μ x) ∩ Ioo (0 : ℝ) 1 = Ioc 0 (cdf μ x) := by
      ext u
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt hh⟩⟩
    rw [h₂, Real.volume_Ioc, sub_zero]

theorem integrable_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : Integrable (quantile μ) uniform01 := by
  have hmap : MeasurePreserving (quantile μ) uniform01 μ :=
    ⟨measurable_quantile μ, map_quantile_uniform01 μ⟩
  exact hmap.integrable_comp_of_integrable hμ

/-- Finite-first-moment probability laws give the rank inputs of the theorem. -/
theorem rankInput_quantile {n : ℕ} (marginals : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (marginals i)] (h : ∀ i, Integrable id (marginals i)) :
    rankInput (fun i => quantile (marginals i)) :=
  fun i => ⟨measurable_quantile _, monotoneOn_quantile _, integrable_quantile _ (h i)⟩

end Basket
