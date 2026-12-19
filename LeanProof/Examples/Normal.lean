import LeanProof.MainTheorems
import LeanProof.Proofs.Gaussian.NormalDistribution

/-! The two-normal check with equal variances and arbitrary means. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Basket

/-- Gaussian quantiles with means `μ` and common standard deviation `s`. -/
def normalQuantile (μ : Vec 2) (s : ℝ≥0) : Family 2 := fun i u => μ i + (s : ℝ) * Z u

private theorem gaussianStandard_map_affine (m a : ℝ) :
    Measure.map (fun x => m + a * x) (gaussianReal 0 1) =
      gaussianReal m (NNReal.mk (a ^ 2) (sq_nonneg a)) := by
  change Measure.map ((m + ·) ∘ (a * ·)) (gaussianReal 0 1) = _
  have hadd : Measurable (m + · : ℝ → ℝ) := measurable_const.add measurable_id
  have hmul : Measurable (a * · : ℝ → ℝ) := measurable_const.mul measurable_id
  rw [← Measure.map_map hadd hmul, gaussianReal_map_const_mul, gaussianReal_map_const_add]
  simp

theorem map_normalQuantile (μ : Vec 2) (s : ℝ≥0) (i : Fin 2) :
    Measure.map (normalQuantile μ s i) uniform01 = gaussianReal (μ i) (s ^ 2) := by
  change Measure.map ((fun x => μ i + (s : ℝ) * x) ∘ Z) uniform01 = _
  have hm : Measurable (fun x : ℝ => μ i + (s : ℝ) * x) :=
    measurable_const.add (measurable_const.mul measurable_id)
  rw [← Measure.map_map hm measurable_Z,
    map_Z_uniform01, gaussianStandard_map_affine]
  congr 1

private theorem measurable_normalQuantile (μ : Vec 2) (s : ℝ≥0) (i : Fin 2) :
    Measurable (normalQuantile μ s i) := measurable_const.add (measurable_const.mul measurable_Z)

private theorem gaussianReal_integrable_id (m : ℝ) (s : ℝ≥0) :
    Integrable (fun x : ℝ => x) (gaussianReal m s) := by
  apply integrable_of_mem_interior_integrableExpSet
  simp

theorem normalQuantile_rankInput (μ : Vec 2) (s : ℝ≥0) : rankInput (normalQuantile μ s) := by
  intro i
  have hm : MeasurePreserving (normalQuantile μ s i) uniform01 (gaussianReal (μ i) (s ^ 2)) :=
    ⟨measurable_normalQuantile μ s i, map_normalQuantile μ s i⟩
  refine ⟨hm.measurable, ?_, hm.integrable_comp_of_integrable (gaussianReal_integrable_id _ _)⟩
  intro x hx y hy hxy
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (strictMonoOn_Z.monotoneOn hx hy hxy) (NNReal.coe_nonneg s)) (μ i)

theorem normalQuantile_scoreConvex (μ : Vec 2) (s : ℝ≥0) : scoreConvex (normalQuantile μ s) := by
  intro i
  simp only [normalQuantile, Z_Phi]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul]
  have he : μ i + (s : ℝ) * (a * x + b * y) =
      a * (μ i + (s : ℝ) * x) + b * (μ i + (s : ℝ) * y) := by
    linear_combination -(μ i) * hab
  exact he.le

private def equalVarianceNormalValues (μ : Vec 2) (s : ℝ≥0) (x : ℝ) : Vec 2 :=
  ![μ 0 + (s : ℝ) * x, μ 1 + (-(s : ℝ)) * x]

private theorem measurable_equalVarianceNormalValues (μ : Vec 2) (s : ℝ≥0) :
    Measurable (equalVarianceNormalValues μ s) := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> exact measurable_const.add (measurable_const.mul measurable_id)

/-- Take the first holding along a standard Gaussian and the second along its reflection. -/
def equalVarianceNormalLaw (μ : Vec 2) (s : ℝ≥0) : Measure (Vec 2) :=
  Measure.map (equalVarianceNormalValues μ s) (gaussianReal 0 1)

theorem equalVarianceNormalLaw_couples (μ : Vec 2) (s : ℝ≥0) :
    couples (normalQuantile μ s) (equalVarianceNormalLaw μ s) := by
  have hMeas := measurable_equalVarianceNormalValues μ s
  refine ⟨(Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance, ?_⟩
  intro i
  rw [map_normalQuantile, equalVarianceNormalLaw, Measure.map_map (measurable_pi_apply i) hMeas]
  fin_cases i
  · change Measure.map (fun x => μ 0 + (s : ℝ) * x) (gaussianReal 0 1) = _
    rw [gaussianStandard_map_affine]
    congr 1
  · change Measure.map (fun x => μ 1 + (-(s : ℝ)) * x) (gaussianReal 0 1) = _
    rw [gaussianStandard_map_affine]
    congr 1
    apply Subtype.ext
    simp

theorem sumLaw_equalVarianceNormalLaw (μ : Vec 2) (s : ℝ≥0) :
    sumLaw (equalVarianceNormalLaw μ s) = Measure.dirac (μ 0 + μ 1) := by
  unfold sumLaw equalVarianceNormalLaw
  rw [Measure.map_map continuous_total.measurable (measurable_equalVarianceNormalValues μ s)]
  have he : total ∘ equalVarianceNormalValues μ s = fun _ => μ 0 + μ 1 := by
    funext x
    simp [total, equalVarianceNormalValues, Fin.sum_univ_two]
    ring
  rw [he, Measure.map_const]
  simp

theorem meanSum_normalQuantile (μ : Vec 2) (s : ℝ≥0) : meanSum (normalQuantile μ s) = μ 0 + μ 1 := by
  have h (i : Fin 2) : (∫ u, normalQuantile μ s i u ∂uniform01) = μ i := by
    calc
      _ = ∫ x : ℝ, id x ∂Measure.map (normalQuantile μ s i) uniform01 :=
        (integral_map (measurable_normalQuantile μ s i).aemeasurable
          measurable_id.aestronglyMeasurable).symm
      _ = _ := by
        rw [map_normalQuantile]
        exact integral_id_gaussianReal
  simp only [meanSum, h, Fin.sum_univ_two]

/-- In the equal-variance example the smallest sum law in convex order is the point mass
at the sum of the means. Jensen's inequality gives minimality among all couplings. -/
theorem equalVarianceNormalLaw_least (μ : Vec 2) (s : ℝ≥0) :
    leastSumLaw (normalQuantile μ s) (equalVarianceNormalLaw μ s) := by
  refine ⟨equalVarianceNormalLaw_couples μ s, ?_⟩
  intro other ho f hf _ hInt
  let := ho.1
  have : IsProbabilityMeasure (sumLaw other) := by unfold sumLaw; infer_instance
  rw [sumLaw_equalVarianceNormalLaw, integral_dirac]
  have hMean := (integral_sumLaw (normalQuantile_rankInput μ s) ho).trans (meanSum_normalQuantile μ s)
  rw [← hMean]
  exact hf.map_integral_le (hf.continuousOn isOpen_univ) isClosed_univ (by simp)
    (integrable_sumLaw (normalQuantile_rankInput μ s) ho) hInt

theorem call_equalVarianceNormalLaw (μ : Vec 2) (s : ℝ≥0) (K : ℝ) :
    call (equalVarianceNormalLaw μ s) K = max (μ 0 + μ 1 - K) 0 := by
  have hm : Measurable (fun x : ℝ => max (x - K) 0) := by fun_prop
  calc
    _ = ∫ x, max (x - K) 0 ∂sumLaw (equalVarianceNormalLaw μ s) :=
      (integral_map continuous_total.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := by rw [sumLaw_equalVarianceNormalLaw, integral_dirac]

/-- The equal-variance example attains the cut formula at every strike. -/
theorem equalVarianceNormalLaw_attains (μ : Vec 2) (s : ℝ≥0) :
    attainedCallProfile (normalQuantile μ s) (equalVarianceNormalLaw μ s) := by
  intro K
  have hRank := normalQuantile_rankInput μ s
  have hCouple := equalVarianceNormalLaw_couples μ s
  have equality : ∃ p : Vec 2, feasible p ∧
      call (equalVarianceNormalLaw μ s) K = cutObjective (normalQuantile μ s) K p := by
    rcases le_total (μ 0 + μ 1) K with h | h
    · refine ⟨0, feasible_zero, ?_⟩
      rw [call_equalVarianceNormalLaw, max_eq_right (sub_nonpos.mpr h)]
      simp [cutObjective, meanSum, total, uniform01]
    · let p : Vec 2 := ![1, 0]
      have hP : total p = 1 := by simp [total, p, Fin.sum_univ_two]
      have hFeas : feasible p := ⟨by intro i; fin_cases i <;> norm_num [p], hP.le⟩
      refine ⟨p, hFeas, ?_⟩
      rw [call_equalVarianceNormalLaw, max_eq_left (sub_nonneg.mpr h)]
      simp [cutObjective, hP, meanSum_normalQuantile]
  obtain ⟨p, hp, he⟩ := equality
  refine ⟨p, hp, he, fun q hq => ?_⟩
  rw [← he]
  exact lowerBound 2 (by omega) _ hRank _ hCouple K q hq

theorem equalVarianceNormalLaw_unique_sum (μ : Vec 2) (s : ℝ≥0) {other : Measure (Vec 2)}
    (hLeast : leastSumLaw (normalQuantile μ s) other) : sumLaw other = Measure.dirac (μ 0 + μ 1) :=
  (least_sumLaw_unique (normalQuantile_rankInput μ s)
    (equalVarianceNormalLaw_least μ s) hLeast).trans (sumLaw_equalVarianceNormalLaw μ s)

/-- The conventional marginal-law formulation of the two-normal check. -/
theorem equalVarianceNormal_sum_minimum (μ : Vec 2) (s : ℝ≥0) :
    ∃ law : Measure (Vec 2), couplesMarginals (fun i => gaussianReal (μ i) (s ^ 2)) law ∧
      sumLaw law = Measure.dirac (μ 0 + μ 1) ∧
      ∀ other : Measure (Vec 2), couplesMarginals (fun i => gaussianReal (μ i) (s ^ 2)) other →
        ConvexOrderLE (sumLaw law) (sumLaw other) := by
  have hLaw := equalVarianceNormalLaw_couples μ s
  refine ⟨equalVarianceNormalLaw μ s, ⟨hLaw.1, ?_⟩, sumLaw_equalVarianceNormalLaw μ s, ?_⟩
  · intro i
    exact (hLaw.2 i).trans (map_normalQuantile μ s i)
  · intro other hOther
    apply (equalVarianceNormalLaw_least μ s).2 other
    exact ⟨hOther.1, fun i => (hOther.2 i).trans (map_normalQuantile μ s i).symm⟩

/-- In particular, two standard normal marginals admit the least sum law concentrated at zero. -/
theorem standardNormalPair_sumLaw : sumLaw (equalVarianceNormalLaw 0 1) = Measure.dirac 0 := by
  simp [sumLaw_equalVarianceNormalLaw]

end Basket
