import LeanProof.Definitions

/-! Bounded laws specified by their survival profiles, including endpoint atoms. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Basket

/-- A law on the unit interval is described by a decreasing survival on the interior.
The value at zero is its right limit, and the value at one is its left limit. -/
structure SurvivalProfile where
  value : ℝ → ℝ
  continuousOn : ContinuousOn value (Icc 0 1)
  antitoneOn : AntitoneOn value (Icc 0 1)
  nonneg : ∀ x ∈ Icc 0 1, 0 ≤ value x
  le_one : ∀ x ∈ Icc 0 1, value x ≤ 1

namespace SurvivalProfile

variable (s : SurvivalProfile)

private def cdfValue (x : ℝ) : ℝ :=
  if x < 0 then 0 else if 1 ≤ x then 1 else 1 - s.value x

private theorem cdfValue_of_mem {x : ℝ} (hx : x ∈ Ico 0 1) :
    s.cdfValue x = 1 - s.value x := by
  simp [cdfValue, not_lt.mpr hx.1, not_le.mpr hx.2]

private theorem cdfValue_nonneg (x : ℝ) : 0 ≤ s.cdfValue x := by
  by_cases h0 : x < 0
  · simp [cdfValue, h0]
  by_cases h1 : 1 ≤ x
  · simp [cdfValue, h0, h1]
  exact (s.cdfValue_of_mem ⟨not_lt.mp h0, not_le.mp h1⟩).symm ▸
    sub_nonneg.mpr (s.le_one x ⟨not_lt.mp h0, (not_le.mp h1).le⟩)

private theorem cdfValue_le_one (x : ℝ) : s.cdfValue x ≤ 1 := by
  by_cases h0 : x < 0
  · simp [cdfValue, h0]
  by_cases h1 : 1 ≤ x
  · simp [cdfValue, h0, h1]
  exact (s.cdfValue_of_mem ⟨not_lt.mp h0, not_le.mp h1⟩).symm ▸
    sub_le_self _ (s.nonneg x ⟨not_lt.mp h0, (not_le.mp h1).le⟩)

/-- Extend the profile to a cumulative distribution function on the real line. -/
def cdf : StieltjesFunction ℝ where
  toFun := s.cdfValue
  mono' := by
    intro x y hxy
    by_cases hx : x < 0
    · simpa [cdfValue, hx] using s.cdfValue_nonneg y
    by_cases hy : 1 ≤ y
    · have hy' : ¬ y < 0 := by linarith
      simpa [cdfValue, hy, hy'] using s.cdfValue_le_one x
    have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨not_lt.mp hx, hxy.trans_lt (not_le.mp hy)⟩
    have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨hx'.1.trans hxy, not_le.mp hy⟩
    rw [s.cdfValue_of_mem hx', s.cdfValue_of_mem hy']
    exact sub_le_sub_left (s.antitoneOn (Ico_subset_Icc_self hx') (Ico_subset_Icc_self hy') hxy) _
  right_continuous' := by
    intro x
    by_cases hx : x < 0
    · apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      · filter_upwards [Ico_mem_nhdsGE hx] with y hy
        simp [cdfValue, hy.2]
      · simp [cdfValue, hx]
    by_cases hy : 1 ≤ x
    · apply (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with y hy'
        have h1 : 1 ≤ y := hy.trans hy'
        have h0 : ¬ y < 0 := by linarith
        simp [cdfValue, h0, h1]
      · have h0 : ¬ x < 0 := by linarith
        simp [cdfValue, h0, hy]
    have h0 := not_lt.mp hx
    have h1 := not_le.mp hy
    have hcont : ContinuousWithinAt (fun y => 1 - s.value y) (Icc 0 1) x :=
      continuousWithinAt_const.sub (s.continuousOn x ⟨h0, h1.le⟩)
    apply (hcont.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨h0, h1⟩)).congr_of_eventuallyEq
    · filter_upwards [Ico_mem_nhdsGE h1] with y hy'
      exact s.cdfValue_of_mem ⟨h0.trans hy'.1, hy'.2⟩
    · exact s.cdfValue_of_mem ⟨h0, h1⟩

theorem cdf_of_mem {x : ℝ} (hx : x ∈ Ico 0 1) : s.cdf x = 1 - s.value x :=
  s.cdfValue_of_mem hx

theorem cdf_tendsto_atBot : Tendsto s.cdf atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  exact (ite_eq_left hx).symm

theorem cdf_tendsto_atTop : Tendsto s.cdf atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h0 : ¬ x < 0 := by linarith
  change 1 = s.cdfValue x
  simp [cdfValue, h0, hx]

instance : IsProbabilityMeasure s.cdf.measure := by
  constructor
  rw [s.cdf.measure_univ s.cdf_tendsto_atBot s.cdf_tendsto_atTop]
  simp

theorem measure_Ioi_of_mem {x : ℝ} (hx : x ∈ Ico 0 1) :
    s.cdf.measure (Ioi x) = ENNReal.ofReal (s.value x) := by
  rw [s.cdf.measure_Ioi s.cdf_tendsto_atTop, s.cdf_of_mem hx]
  congr 1
  ring

theorem measure_Iio_of_mem {x : ℝ} (hx : x ∈ Ioo 0 1) :
    s.cdf.measure (Iio x) = ENNReal.ofReal (1 - s.value x) := by
  have hEq : s.cdf =ᶠ[𝓝 x] fun y => 1 - s.value y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact s.cdf_of_mem ⟨hy.1.le, hy.2⟩
  have hCont : ContinuousAt s.cdf x := by
    apply (continuousAt_const.sub
      ((s.continuousOn x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2))).congr
    exact hEq.symm
  have hLeft := (Monotone.continuousWithinAt_Iio_iff_leftLim_eq s.cdf.mono).mp
    hCont.continuousWithinAt
  rw [s.cdf.measure_Iio s.cdf_tendsto_atBot, hLeft, sub_zero, s.cdf_of_mem ⟨hx.1.le, hx.2⟩]

theorem measure_singleton_one : s.cdf.measure {1} = ENNReal.ofReal (s.value 1) := by
  have hCont : ContinuousWithinAt (fun x => 1 - s.value x) (Icc (0 : ℝ) 1) 1 :=
    continuousWithinAt_const.sub (s.continuousOn 1 unitInterval.one_mem)
  have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Icc_mem_nhdsLT zero_lt_one
  have hLim : Tendsto s.cdf (𝓝[<] (1 : ℝ)) (𝓝 (1 - s.value 1)) := by
    apply (hCont.mono_of_mem_nhdsWithin hIcc).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact (s.cdf_of_mem ⟨hx.1.le, hx.2⟩).symm
  have hLeft := tendsto_nhds_unique (s.cdf.mono.tendsto_leftLim 1) hLim
  have hOne : s.cdf 1 = 1 := by
    change s.cdfValue 1 = 1
    simp [cdfValue]
  rw [s.cdf.measure_singleton, hOne, hLeft]
  congr 1
  ring

theorem ae_mem_unitInterval : ∀ᵐ x ∂s.cdf.measure, x ∈ unitInterval := by
  have hLT : Tendsto s.cdf (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ite_eq_left hx).symm
  have hleft : leftLim s.cdf 0 = 0 :=
    tendsto_nhds_unique (s.cdf.mono.tendsto_leftLim 0) hLT
  have hLow : s.cdf.measure (Iio 0) = 0 := by
    rw [s.cdf.measure_Iio s.cdf_tendsto_atBot, hleft, sub_zero, ENNReal.ofReal_zero]
  have hHigh : s.cdf.measure (Ioi 1) = 0 := by
    rw [s.cdf.measure_Ioi s.cdf_tendsto_atTop]
    have : s.cdf 1 = 1 := by
      change s.cdfValue 1 = 1
      simp [cdfValue]
    simp [this]
  rw [ae_iff]
  change s.cdf.measure (Icc (0 : ℝ) 1)ᶜ = 0
  rw [show (Icc (0 : ℝ) 1)ᶜ = Iio 0 ∪ Ioi 1 by
    ext x
    simp only [Set.mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
    by_cases h : x < 0
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]]
  exact measure_union_null hLow hHigh

/-- Complementary survival profiles are coupled by reflection. -/
theorem exists_reflected_joint (t : SurvivalProfile)
    (hComplement : ∀ x ∈ Ioo (0 : ℝ) 1, s.value x + t.value (1 - x) = 1) :
    ∃ law : Measure (Vec 2), IsProbabilityMeasure law ∧
      (∀ᵐ y ∂law, (∀ i, y i ∈ Icc (0 : ℝ) 1) ∧ total y = 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1,
        (law {y | x < y 0}).toReal = s.value x ∧
          (law {y | x < y 1}).toReal = t.value x := by
  let g : ℝ → Vec 2 := fun x => ![x, 1 - x]
  have hMeas : Measurable g := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact measurable_id
    · exact measurable_const.sub measurable_id
  refine ⟨s.cdf.measure.map g, (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance, ?_, ?_⟩
  · rw [ae_map_iff hMeas.aemeasurable]
    · filter_upwards [s.ae_mem_unitInterval] with x hx
      constructor
      · intro i
        fin_cases i
        · exact hx
        · exact ⟨by change 0 ≤ 1 - x; linarith [hx.2], by change 1 - x ≤ 1; linarith [hx.1]⟩
      · simp [total, Fin.sum_univ_two, g]
    · have hs : MeasurableSet {y : Vec 2 | ∀ i, y i ∈ Icc (0 : ℝ) 1} := by
        rw [show {y : Vec 2 | ∀ i, y i ∈ Icc (0 : ℝ) 1} =
          ⋂ i, (fun y : Vec 2 => y i) ⁻¹' Icc 0 1 by aesop]
        exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
      exact hs.inter (measurableSet_singleton 1 |>.preimage (by unfold total; fun_prop))
  · intro x hx
    have h0 : MeasurableSet {y : Vec 2 | x < y 0} :=
      measurableSet_Ioi.preimage (measurable_pi_apply 0)
    have h1 : MeasurableSet {y : Vec 2 | x < y 1} :=
      measurableSet_Ioi.preimage (measurable_pi_apply 1)
    have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    constructor
    · rw [Measure.map_apply hMeas h0]
      change (s.cdf.measure (Ioi x)).toReal = s.value x
      rw [s.measure_Ioi_of_mem ⟨hx.1.le, hx.2⟩,
        ENNReal.toReal_ofReal (s.nonneg x (Ioo_subset_Icc_self hx))]
    · rw [Measure.map_apply hMeas h1,
        show g ⁻¹' {y : Vec 2 | x < y 1} = Iio (1 - x) by
          ext y
          change x < 1 - y ↔ y < 1 - x
          constructor <;> intro h <;> linarith,
        s.measure_Iio_of_mem hx', ENNReal.toReal_ofReal
          (sub_nonneg.mpr (s.le_one _ (Ioo_subset_Icc_self hx')))]
      have h := hComplement _ hx'
      rw [sub_sub_cancel] at h
      linarith

end SurvivalProfile

end Basket
