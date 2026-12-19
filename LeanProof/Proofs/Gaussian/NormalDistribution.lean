import LeanProof.Definitions

/-! Scalar identities for the standard normal density, CDF, and quantile. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Basket

theorem phi_pos (x : ℝ) : 0 < phi x := by
  unfold phi
  positivity

@[simp] theorem phi_neg (x : ℝ) : phi (-x) = phi x := by
  unfold phi
  rw [neg_sq]

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have hPow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hNeg : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    have hd : -(2 * x) / 2 = -x := by ring
    rw [← hd]
    exact hPow.neg.div_const 2
  have hm : Real.exp (-(x ^ 2) / 2) * (-x) * (Real.sqrt (2 * Real.pi))⁻¹ =
      -x * phi x := by
    unfold phi
    ring
  rw [← hm]
  change HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi))
    (Real.exp (-(x ^ 2) / 2) * (-x) * (Real.sqrt (2 * Real.pi))⁻¹) x
  simp only [div_eq_mul_inv]
  exact hNeg.exp.mul_const (Real.sqrt (2 * Real.pi))⁻¹

theorem continuous_phi : Continuous phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_phi x).continuousAt

theorem phi_eq_gaussianPDFReal : phi = gaussianPDFReal 0 1 := by
  ext x
  simp [phi, gaussianPDFReal, div_eq_inv_mul]

theorem integrable_phi : Integrable phi := by
  rw [phi_eq_gaussianPDFReal]
  exact integrable_gaussianPDFReal _ _

@[simp] theorem integral_phi : ∫ x, phi x = 1 := by
  rw [phi_eq_gaussianPDFReal, integral_gaussianPDFReal_eq_one 0 one_ne_zero]

theorem Phi_sub_Phi (x y : ℝ) : Phi y - Phi x = ∫ t in x..y, phi t := by
  unfold Phi
  exact (intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := phi)
    (a := x) (b := y) integrable_phi.integrableOn integrable_phi.integrableOn)

theorem hasStrictDerivAt_Phi (x : ℝ) : HasStrictDerivAt Phi (phi x) x := by
  have h : Phi = fun y => (∫ t in (0 : ℝ)..y, phi t) + Phi 0 := by
    ext y
    rw [← Phi_sub_Phi]
    ring
  rw [h]
  exact (continuous_phi.integral_hasStrictDerivAt 0 x).add_const _

theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x :=
  (hasStrictDerivAt_Phi x).hasDerivAt

theorem continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt

theorem strictMono_Phi : StrictMono Phi := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_Phi x).deriv]
  exact phi_pos x

theorem Phi_pos (x : ℝ) : 0 < Phi x := by
  have h : 0 ≤ Phi (x - 1) := integral_nonneg fun y => (phi_pos y).le
  exact h.trans_lt (strictMono_Phi (sub_lt_self _ zero_lt_one))

theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have he := integral_comp_neg_Ioi x phi
  simp only [phi_neg] at he
  have hs := intervalIntegral.integral_Iic_add_Ioi
    (b := x) integrable_phi.integrableOn integrable_phi.integrableOn
  rw [integral_phi] at hs
  unfold Phi
  rw [← he]
  linarith

theorem Phi_lt_one (x : ℝ) : Phi x < 1 := by
  have h := Phi_pos (-x)
  rw [Phi_neg] at h
  linarith

theorem Phi_mem_Ioo (x : ℝ) : Phi x ∈ Ioo (0 : ℝ) 1 :=
  ⟨Phi_pos x, Phi_lt_one x⟩

@[simp] theorem Phi_zero : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

theorem Phi_eq_cdf (x : ℝ) : Phi x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    Phi, phi_eq_gaussianPDFReal]
  exact (ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))).symm

theorem tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  rw [show Phi = fun x => cdf (gaussianReal 0 1) x from funext Phi_eq_cdf]
  exact tendsto_cdf_atBot _

theorem tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  rw [show Phi = fun x => cdf (gaussianReal 0 1) x from funext Phi_eq_cdf]
  exact tendsto_cdf_atTop _

theorem range_Phi : range Phi = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm (range_subset_iff.2 Phi_mem_Ioo) ?_
  intro u hu
  have h₀ := (tendsto_Phi_atBot.eventually_lt_const hu.1).exists
  have h₁ := (tendsto_Phi_atTop.eventually_const_lt hu.2).exists
  obtain ⟨x, hx⟩ := h₀
  obtain ⟨y, hy⟩ := h₁
  have hxy : x ≤ y := strictMono_Phi.le_iff_le.mp (hx.le.trans hy.le)
  exact (intermediate_value_Icc hxy continuous_Phi.continuousOn ⟨hx.le, hy.le⟩).imp
    fun _ hw => hw.2

@[simp] theorem Z_Phi (x : ℝ) : Z (Phi x) = x :=
  Function.leftInverse_invFun strictMono_Phi.injective x

theorem Phi_Z {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : Phi (Z u) = u :=
  Function.invFun_eq (show u ∈ range Phi by rwa [range_Phi])

theorem strictMonoOn_Z : StrictMonoOn Z (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact strictMono_Phi.lt_iff_lt.mp (by rwa [Phi_Z hx, Phi_Z hy])

theorem continuousAt_Z {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ContinuousAt Z u := by
  rw [ContinuousAt, tendsto_order]
  have hr : ∀ᶠ v in 𝓝 u, v ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hu.1 hu.2
  constructor
  · intro y hy
    have h : Phi y < u := (strictMono_Phi hy).trans_eq (Phi_Z hu)
    filter_upwards [hr, Ioi_mem_nhds h] with v hv hyv
    exact strictMono_Phi.lt_iff_lt.mp (by rwa [Phi_Z hv])
  · intro y hy
    have h : u < Phi y := (Phi_Z hu).symm.trans_lt (strictMono_Phi hy)
    filter_upwards [hr, Iio_mem_nhds h] with v hv hvy
    exact strictMono_Phi.lt_iff_lt.mp (by rwa [Phi_Z hv])

theorem hasDerivAt_Z {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Z (phi (Z u))⁻¹ u := by
  have hmem : ∀ᶠ v in 𝓝 u, v ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hu.1 hu.2
  have hinv : ∀ᶠ v in 𝓝 u, Phi (Z v) = v := hmem.mono fun _ hv => Phi_Z hv
  exact ((hasStrictDerivAt_Phi (Z u)).of_local_left_inverse (continuousAt_Z hu)
    (phi_pos _).ne' hinv).hasDerivAt

theorem Z_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : Z (1 - u) = -Z u := by
  have hv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  apply strictMono_Phi.injective
  rw [Phi_Z hv, Phi_neg, Phi_Z hu]

@[simp] theorem Z_half : Z (1 / 2) = 0 := by
  rw [← Phi_zero, Z_Phi]

theorem measurable_Z : Measurable Z := by
  classical
  have h : Z = (Ioo (0 : ℝ) 1).piecewise Z (fun _ => Classical.arbitrary ℝ) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [Set.piecewise, hu]
    · simp only [Set.piecewise, ite_eq_right hu]
      apply Function.invFun_neg
      rwa [← mem_range, range_Phi]
  have hc : ContinuousOn Z (Ioo (0 : ℝ) 1) :=
    fun x hx => (continuousAt_Z hx).continuousWithinAt
  have hm : Measurable ((Ioo (0 : ℝ) 1).piecewise Z (fun _ => Classical.arbitrary ℝ)) :=
    hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
  exact h.symm ▸ hm

theorem map_Phi_gaussianReal : Measure.map Phi (gaussianReal 0 1) = uniform01 := by
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply continuous_Phi.measurable measurableSet_Iic,
    uniform01, Measure.restrict_apply measurableSet_Iic]
  by_cases hl : u ≤ 0
  · have h₁ : Phi ⁻¹' Iic u = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      exact (Phi_pos x).not_ge ((show Phi x ≤ u from hx).trans hl)
    have h₂ : Iic u ∩ Ioo (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      exact hx.2.1.not_ge (hx.1.trans hl)
    rw [h₁, h₂, measure_empty, measure_empty]
  · by_cases hh : 1 ≤ u
    · have h₁ : Phi ⁻¹' Iic u = univ :=
        eq_univ_of_forall fun x => (Phi_lt_one x).le.trans hh
      have h₂ : Iic u ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 :=
        inter_eq_right.mpr fun _ hx => hx.2.le.trans hh
      rw [h₁, h₂, measure_univ, Real.volume_Ioo]
      norm_num
    · have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hl, lt_of_not_ge hh⟩
      have h₁ : Phi ⁻¹' Iic u = Iic (Z u) := by
        ext x
        change Phi x ≤ u ↔ x ≤ Z u
        conv_lhs => rw [← Phi_Z hu]
        exact strictMono_Phi.le_iff_le
      have h₂ : Iic u ∩ Ioo (0 : ℝ) 1 = Ioc 0 u := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt hu.2⟩⟩
      rw [h₁, h₂, Real.volume_Ioc, sub_zero, ← ofReal_cdf, ← Phi_eq_cdf, Phi_Z hu]

theorem map_Z_uniform01 : Measure.map Z uniform01 = gaussianReal 0 1 := by
  rw [← map_Phi_gaussianReal, Measure.map_map measurable_Z continuous_Phi.measurable]
  simp only [Function.comp_def, Z_Phi, Measure.map_id']

end Basket
