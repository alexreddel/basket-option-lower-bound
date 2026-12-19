import LeanProof.Proofs.CentralCoupling.ActiveConstraints.LevelSets
import LeanProof.Proofs.Gaussian.NormalDistribution
import LeanProof.Proofs.Ranks.UniformRanks

/-! Continuity of the lengths above levels down to the endpoint rank. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Basket

private theorem continuousAt_cdf_of_no_atom (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ} (h : μ {v} = 0) : ContinuousAt (cdf μ) v := by
  apply continuousAt_iff_continuous_left_right.2
  refine ⟨?_, (cdf μ).right_continuous v⟩
  apply continuousWithinAt_Iio_iff_Iic.1
  apply ((cdf μ).mono.continuousWithinAt_Iio_iff_leftLim_eq).2
  have h₁ := (cdf μ).measure_singleton v
  rw [measure_cdf, h, eq_comm, ENNReal.ofReal_eq_zero] at h₁
  exact ((cdf μ).mono.leftLim_le le_rfl).antisymm (sub_nonpos.1 h₁)

private theorem survivalLength_eq_one_sub_cdf {s : ℝ → ℝ}
    (h : AEMeasurable s uniform01) (x : ℝ) :
    survivalLength s x = 1 - cdf (Measure.map s uniform01) x := by
  let := uniform01_probability
  have := Measure.isProbabilityMeasure_map_iff h |>.2 uniform01_probability
  rw [cdf_eq_real, ← probReal_univ (μ := Measure.map s uniform01),
    ← measureReal_compl measurableSet_Iic, compl_Iic]
  simp only [survivalLength, measureReal_def, Measure.map_apply_of_aemeasurable h measurableSet_Ioi]
  rfl

private theorem levelSet_subsingleton {z : ℝ → ℝ} (hm : MonotoneOn z (Icc 0 1))
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) z) {v : ℝ} (hv : Phi (-z 1) < v) :
    ({x | Phi (-(z x)) = v} ∩ Ioo (0 : ℝ) 1).Subsingleton := by
  intro x hx y hy
  have he : z x = z y := neg_injective (strictMono_Phi.injective (hx.1.trans hy.1.symm))
  have haux {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
      (hlt : x < y) (hEq : z x = z y) : z y = z 1 := by
    let t := (y - x) / (1 - x)
    have ht₀ : 0 < t := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hx.2)
    have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr hx.2)).2 (by linarith [hy.2])
    have hcom : (1 - t) • x + t • (1 : ℝ) = y := by
      simp only [smul_eq_mul, mul_one]
      dsimp [t]
      field_simp [sub_ne_zero.mpr hx.2.ne']
      ring
    have hz := hconc.2 (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2.le⟩)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (sub_nonneg.mpr ht₁) ht₀.le
      (show 1 - t + t = 1 by ring)
    rw [hcom, hEq] at hz
    change (1 - t) * z y + t * z 1 ≤ z y at hz
    have hright : z 1 ≤ z y := by
      by_contra! h
      nlinarith [mul_pos ht₀ (sub_pos.mpr h)]
    exact (hm ⟨hy.1.le, hy.2.le⟩ (by norm_num) hy.2.le).antisymm hright
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have hz := haux hx.2 hy.2 hlt he
    exact False.elim (hv.ne (hz ▸ hy.1))
  · exact heq
  · have hz := haux hy.2 hx.2 hgt he.symm
    exact False.elim (hv.ne (hz ▸ hx.1))

/-- The only possible plateau for a nondecreasing concave score is at its terminal level.
The strict survival length is therefore continuous on every interval beginning at that rank. -/
theorem continuousOn_survivalLength_score {z : ℝ → ℝ}
    (hc : ContinuousOn z (Icc (0 : ℝ) 1)) (hm : MonotoneOn z (Icc 0 1))
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) z) (b : ℝ) :
    ContinuousOn (survivalLength fun x => Phi (-(z x))) (Icc (Phi (-z 1)) b) := by
  let s : ℝ → ℝ := fun x => Phi (-(z x))
  let := uniform01_probability
  let D := Icc (0 : ℝ) 1
  let s' := D.piecewise s (fun _ => 0)
  have hs' : Measurable s' := by
    have hcs : ContinuousOn s D := continuous_Phi.comp_continuousOn hc.neg
    exact hcs.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
  have heq : s =ᵐ[uniform01] s' := by
    filter_upwards [ae_rank_mem] with x hx
    exact (piecewise_eq_of_mem D s _ (Ioo_subset_Icc_self hx)).symm
  have hsurv : survivalLength s = survivalLength s' := by
    ext v
    unfold survivalLength
    exact congrArg ENNReal.toReal (measure_congr (heq.mono fun x hx => by simp only [mem_ofPred_eq, hx]))
  let μ := Measure.map s' uniform01
  have := (Measure.isProbabilityMeasure_map_iff hs'.aemeasurable).2 uniform01_probability
  have he : survivalLength s = fun v => 1 - cdf μ v :=
    hsurv.trans (funext (survivalLength_eq_one_sub_cdf hs'.aemeasurable))
  change ContinuousOn (survivalLength s) _
  rw [he]
  intro v hv
  apply continuousWithinAt_const.sub
  rcases hv.1.eq_or_lt with heq | hlt
  · exact ((cdf μ).right_continuous v).mono (fun x hx => heq ▸ hx.1)
  · have hmeasure : μ {v} = 0 := by
      change Measure.map s' uniform01 {v} = 0
      rw [Measure.map_apply hs' (measurableSet_singleton v), uniform01,
        Measure.restrict_apply ((measurableSet_singleton v).preimage hs')]
      have hsets : s' ⁻¹' {v} ∩ Ioo (0 : ℝ) 1 = {x | Phi (-(z x)) = v} ∩ Ioo (0 : ℝ) 1 := by
        ext x
        constructor
        · rintro ⟨hx, hx'⟩
          have hx'' : s' x = v := hx
          rw [show s' x = s x from piecewise_eq_of_mem D s _ (Ioo_subset_Icc_self hx')] at hx''
          exact ⟨hx'', hx'⟩
        · rintro ⟨hx, hx'⟩
          refine ⟨?_, hx'⟩
          change s' x = v
          rw [show s' x = s x from piecewise_eq_of_mem D s _ (Ioo_subset_Icc_self hx')]
          exact hx
      rw [hsets]
      have hsub := levelSet_subsingleton hm hconc hlt
      rcases eq_empty_or_nonempty ({x | Phi (-(z x)) = v} ∩ Ioo (0 : ℝ) 1) with h | ⟨x, hx⟩
      · rw [h, measure_empty]
      · exact measure_mono_null (fun y hy => hsub hy hx) (measure_singleton x)
    exact (continuousAt_cdf_of_no_atom μ hmeasure).continuousWithinAt

end Basket
