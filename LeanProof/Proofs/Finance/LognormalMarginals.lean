import LeanProof.Proofs.Gaussian.NormalDistribution
import LeanProof.Proofs.Ranks.UniformRanks

/-! Lognormal laws and truncated first moments. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Basket

def logScore (μ s z : ℝ) : ℝ := Real.exp (μ + s * z)

private theorem continuous_logScore (μ s : ℝ) : Continuous (logScore μ s) := by
  unfold logScore
  fun_prop

private theorem integrable_logScore (μ s : ℝ) :
    Integrable (logScore μ s) (gaussianReal 0 1) := by
  unfold logScore
  simp_rw [Real.exp_add]
  exact
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s).const_mul (Real.exp μ)

theorem logQ_map {n : ℕ} (μ s : Vec n) (i : Fin n) :
    Measure.map (logQ μ s i) uniform01 =
      Measure.map Real.exp (gaussianReal (μ i) ⟨(s i) ^ 2, sq_nonneg _⟩) := by
  change Measure.map (logScore (μ i) (s i) ∘ Z) uniform01 = _
  rw [← Measure.map_map (continuous_logScore _ _).measurable measurable_Z, map_Z_uniform01]
  have he : logScore (μ i) (s i) = Real.exp ∘ (fun x : ℝ => μ i + x) ∘
      (fun x : ℝ => s i * x) := rfl
  rw [he, ← Measure.map_map Real.continuous_exp.measurable (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]
  rfl

theorem logQ_rankInput {n : ℕ} (μ s : Vec n) (hs : ∀ i, 0 < s i) :
    rankInput (logQ μ s) := by
  intro i
  refine ⟨(continuous_logScore _ _).measurable.comp measurable_Z, ?_, ?_⟩
  · intro a ha b hb hab
    exact Real.exp_le_exp.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_left (strictMonoOn_Z.monotoneOn ha hb hab) (hs i).le) _)
  · change Integrable (logScore (μ i) (s i) ∘ Z) uniform01
    apply (integrable_map_measure (continuous_logScore _ _).measurable.aestronglyMeasurable
      measurable_Z.aemeasurable).1
    rw [map_Z_uniform01]
    exact integrable_logScore _ _

theorem logQ_scoreConvex {n : ℕ} (μ s : Vec n) : scoreConvex (logQ μ s) := by
  intro i
  simp only [logQ, Z_Phi]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := convexOn_exp.2
    (mem_univ (μ i + s i * x)) (mem_univ (μ i + s i * y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  convert h using 2
  linear_combination -(μ i) * hab

private theorem logScore_mul_pdf (μ s z : ℝ) :
    gaussianPDFReal 0 1 z * logScore μ s z =
      Real.exp (μ + s ^ 2 / 2) * gaussianPDFReal s 1 z := by
  simp only [gaussianPDFReal, logScore, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_comm (Real.exp (μ + s ^ 2 / 2)), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem logScore_setIntegral (μ s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ z in S, logScore μ s z ∂(gaussianReal 0 1)) =
      Real.exp (μ + s ^ 2 / 2) * (gaussianReal s 1 S).toReal := by
  rw [← integral_indicator hS, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  calc
    _ = ∫ z, S.indicator (fun z => Real.exp (μ + s ^ 2 / 2) * gaussianPDFReal s 1 z) z := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ S
      · simp only [indicator_of_mem hz]
        exact logScore_mul_pdf μ s z
      · simp [indicator_of_notMem hz]
    _ = _ := by
      rw [integral_indicator hS, integral_const_mul, gaussianReal_apply_eq_integral _ one_ne_zero,
        ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg s 1))]

private theorem gaussian_shift_lt (s z : ℝ) :
    (gaussianReal s 1 (Iio z)).toReal = Phi (z - s) := by
  have hmap : (gaussianReal 0 1).map (fun x => x + s) = gaussianReal s 1 := by
    simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) s)
  rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Iio]
  have hpre : (fun x : ℝ => x + s) ⁻¹' Iio z = Iio (z - s) := by
    ext x
    change x + s < z ↔ x < z - s
    exact lt_sub_iff_add_lt.symm
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [hpre, measure_congr Iio_ae_eq_Iic, Phi_eq_cdf, cdf_eq_real, Measure.real]

/-- The lognormal quantile integrated below a rank, including both endpoints. -/
theorem logQuantile_lower_integral (μ s u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ v in Ioo 0 u, logScore μ s (Z v)) =
      Real.exp (μ + s ^ 2 / 2) * shifted u (-s) := by
  rcases hu.1.eq_or_lt with h0 | h0
  · subst u
    simp [shifted]
  have hs : Ioo 0 u = Iio u ∩ Ioo 0 1 := by
    ext v
    simp only [mem_Ioo, mem_inter_iff, mem_Iio]
    exact ⟨fun h => ⟨h.2, h.1, h.2.trans_le hu.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
  have he :
      (∫ v in Ioo 0 u, logScore μ s (Z v)) =
        ∫ z, (Iio u).indicator (fun v => logScore μ s (Z v)) (Phi z) ∂(gaussianReal 0 1) := by
    have hm : Measurable ((Iio u).indicator (fun v => logScore μ s (Z v))) :=
      ((continuous_logScore μ s).measurable.comp measurable_Z).indicator measurableSet_Iio
    rw [← integral_map continuous_Phi.measurable.aemeasurable hm.aestronglyMeasurable,
      map_Phi_gaussianReal,
      integral_indicator measurableSet_Iio, uniform01,
      Measure.restrict_restrict measurableSet_Iio, ← hs]
  rw [he]
  rcases hu.2.eq_or_lt with h1 | h1
  · subst u
    simp only [mem_Iio, Phi_lt_one, indicator_of_mem, Z_Phi]
    have h := logScore_setIntegral μ s MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    rw [h]
    norm_num [shifted]
  · have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    have hcomp :
        (fun z => (Iio u).indicator (fun v => logScore μ s (Z v)) (Phi z)) =
          (Iio (Z u)).indicator (logScore μ s) := by
      funext z
      have hz : Phi z < u ↔ z < Z u := by
        conv_lhs => rw [← Phi_Z hu']
        exact strictMono_Phi.lt_iff_lt
      simp only [indicator, mem_Iio, hz, Z_Phi]
    rw [hcomp, integral_indicator measurableSet_Iio,
      logScore_setIntegral μ s measurableSet_Iio, gaussian_shift_lt]
    simp [shifted, h0.not_ge, h1.not_ge, sub_eq_add_neg]

theorem shifted_one_sub (u s : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    shifted (1 - u) (-s) = 1 - shifted u s := by
  rcases hu.1.eq_or_lt with h0 | h0
  · subst u
    norm_num [shifted]
  rcases hu.2.eq_or_lt with h1 | h1
  · subst u
    norm_num [shifted]
  have hv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simp only [shifted, ite_eq_right h0.not_ge, ite_eq_right h1.not_ge, ite_eq_right hv.1.not_ge, ite_eq_right hv.2.not_ge,
    Z_one_sub ⟨h0, h1⟩, ← neg_add, Phi_neg]

theorem logObjective_eq_objective {n : ℕ} (μ s : Vec n) (hs : ∀ i, 0 < s i)
    (K : ℝ) {p : Vec n} (hp : feasible p) :
    logObjective μ s K p = cutObjective (logQ μ s) K p := by
  have hQ := logQ_rankInput μ s hs
  rw [objective_eq_tails hQ K hp]
  unfold logObjective
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
  have hmem : p i ∈ Icc (0 : ℝ) 1 := ⟨hp.1 i, by linarith⟩
  have hmem' : 1 - p i ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have split := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmem'.1).2 <|
      (hQ i).2.2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hb) le_rfl))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).2 <|
      (hQ i).2.2.mono_measure (Measure.restrict_mono
        (Ioo_subset_Ioo hmem'.1 le_rfl) le_rfl))
  simp only [intervalIntegral.integral_of_le, hmem'.1, hb, zero_le_one,
    integral_Ioc_eq_integral_Ioo] at split
  change (∫ v in Ioo 0 (1 - p i), logScore (μ i) (s i) (Z v)) +
      (∫ v in Ioo (1 - p i) 1, logScore (μ i) (s i) (Z v)) =
      (∫ v in Ioo 0 1, logScore (μ i) (s i) (Z v)) at split
  rw [logQuantile_lower_integral _ _ _ hmem', shifted_one_sub _ _ hmem,
    logQuantile_lower_integral _ _ _ (right_mem_Icc.mpr zero_le_one)] at split
  change _ = (∫ v in Ioo 0 (total p - p i), logScore (μ i) (s i) (Z v)) +
    (∫ v in Ioo (1 - p i) 1, logScore (μ i) (s i) (Z v))
  rw [logQuantile_lower_integral _ _ _ ⟨ha, hab.trans hb⟩]
  have hshift : shifted 1 (-(s i)) = 1 := by norm_num [shifted]
  rw [hshift, mul_one] at split
  linear_combination -split

/-- The explicit lognormal formula follows for all strikes from simultaneous attainment. -/
theorem corollaryL_of_theoremA (hA : TheoremA) : CorollaryL := by
  intro n hn μ s hs
  have hQ := logQ_rankInput μ s hs
  obtain ⟨law, hlaw, hw⟩ := hA n hn _ hQ (logQ_scoreConvex μ s)
  refine ⟨hQ, law, hlaw, fun K => ?_⟩
  obtain ⟨p, hp, hcall, hmax, hmin⟩ := hw K
  refine ⟨p, hp, hcall.trans (logObjective_eq_objective μ s hs K hp).symm, ?_, hmin⟩
  intro q hq
  rw [logObjective_eq_objective μ s hs K hq, logObjective_eq_objective μ s hs K hp]
  exact hmax q hq

end Basket
