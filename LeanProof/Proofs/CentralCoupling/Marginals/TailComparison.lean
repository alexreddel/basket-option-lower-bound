import LeanProof.Proofs.CentralCoupling.Marginals.MeanCriterion
import LeanProof.Proofs.CentralCoupling.Compactness.MarginalCompactness

/-! A one-sided L¹ put error bound for bounded marginal laws with atoms. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Basket

private def intervalMarginalReal (m : ProbabilityMeasure unitInterval) : Measure ℝ :=
  (m : Measure unitInterval).map Subtype.val

private theorem intervalMarginalReal_probability (m : ProbabilityMeasure unitInterval) :
    IsProbabilityMeasure (intervalMarginalReal m) := by unfold intervalMarginalReal; infer_instance

private theorem intervalSurvival_eq_one_sub_cdf (m : ProbabilityMeasure unitInterval) (x : ℝ) :
    unitMeasureSurvival m x = 1 - cdf (intervalMarginalReal m) x := by
  let := intervalMarginalReal_probability m
  rw [cdf_eq_real, ← probReal_univ (μ := intervalMarginalReal m), ← measureReal_compl measurableSet_Iic,
    compl_Iic, measureReal_def, intervalMarginalReal,
    Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
  rfl

private def minMarginalRank (μ ν : ProbabilityMeasure unitInterval) (u : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (min (quantile (intervalMarginalReal μ) u)
    (quantile (intervalMarginalReal ν) u))

private theorem measurable_minMarginalRank (μ ν : ProbabilityMeasure unitInterval) :
    Measurable (minMarginalRank μ ν) :=
  continuous_projIcc.measurable.comp ((measurable_quantile _).min (measurable_quantile _))

private def minMarginal (μ ν : ProbabilityMeasure unitInterval) : ProbabilityMeasure unitInterval :=
  ProbabilityMeasure.map ⟨uniform01, uniform01_probability⟩ (minMarginalRank μ ν)

private theorem minMarginal_tail (μ ν : ProbabilityMeasure unitInterval)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    unitMeasureSurvival (minMarginal μ ν) x =
      min (unitMeasureSurvival μ x) (unitMeasureSurvival ν x) := by
  let c := max (cdf (intervalMarginalReal μ) x) (cdf (intervalMarginalReal ν) x)
  have hc : c ∈ Icc (0 : ℝ) 1 := ⟨(cdf_nonneg _ _).trans (le_max_left _ _),
    max_le (cdf_le_one _ _) (cdf_le_one _ _)⟩
  have he : minMarginalRank μ ν ⁻¹' {y : unitInterval | x < (y : ℝ)} =ᵐ[uniform01] Ioi c := by
    filter_upwards [ae_rank_mem] with u hu
    change x < (minMarginalRank μ ν u : ℝ) ↔ c < u
    rw [minMarginalRank, coe_projIcc, lt_max_iff, lt_min_iff, lt_min_iff]
    simp only [not_lt.mpr hx.1.le, false_or, hx.2, true_and, c, max_lt_iff]
    constructor
    · intro h
      exact ⟨lt_of_not_ge fun h' => h.1.not_ge ((quantile_le_iff _ hu).2 h'),
        lt_of_not_ge fun h' => h.2.not_ge ((quantile_le_iff _ hu).2 h')⟩
    · intro h
      exact ⟨lt_of_not_ge fun h' => h.1.not_ge ((quantile_le_iff _ hu).1 h'),
        lt_of_not_ge fun h' => h.2.not_ge ((quantile_le_iff _ hu).1 h')⟩
  have hset : Ioi c ∩ Ioo (0 : ℝ) 1 = Ioo c 1 := by
    ext u
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc.1.trans_lt h.1, h.2⟩⟩
  change ((uniform01.map (minMarginalRank μ ν)) {y : unitInterval | x < (y : ℝ)}).toReal = _
  have hA : MeasurableSet {y : unitInterval | x < (y : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  rw [Measure.map_apply (measurable_minMarginalRank μ ν) hA, measure_congr he,
    uniform01, Measure.restrict_apply measurableSet_Ioi, hset, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2), intervalSurvival_eq_one_sub_cdf,
    intervalSurvival_eq_one_sub_cdf]
  dsimp only [c]
  rcases le_total (cdf (intervalMarginalReal μ) x) (cdf (intervalMarginalReal ν) x) with h | h
  · rw [max_eq_right h, min_eq_right (sub_le_sub_left h _)]
  · rw [max_eq_left h, min_eq_left (sub_le_sub_left h _)]

variable {n : ℕ}

/-- Strict tail of a coordinate of an arbitrary cube law. -/
def cubeTail (law : ProbabilityMeasure (Cube n)) (i : Fin n) (x : ℝ) : ℝ :=
  (law : Measure (Cube n)).real {y | x < (y i : ℝ)}

theorem integrable_cubeTail (law : ProbabilityMeasure (Cube n)) (i : Fin n) :
    Integrable (cubeTail law i) uniform01 := by
  have hm : Antitone (cubeTail law i) := fun x y hxy =>
    measureReal_mono (fun u hu => hxy.trans_lt hu)
  refine (integrable_const (1 : ℝ)).mono hm.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hx : 0 ≤ cubeTail law i x := measureReal_nonneg
  rw [Real.norm_of_nonneg hx, norm_one]
  exact (measureReal_mono (μ := (law : Measure (Cube n))) (subset_univ _)).trans_eq probReal_univ

private theorem cubeTail_eq_marginal (law : ProbabilityMeasure (Cube n)) (i : Fin n) (x : ℝ) :
    cubeTail law i x = unitMeasureSurvival (law.map (fun y => y i)) x := by
  symm
  exact congrArg ENNReal.toReal
    (Measure.map_apply (measurable_pi_apply i) (measurableSet_Ioi.preimage measurable_subtype_coe))

theorem integral_cubeTotal_eq_cubeTail (law : ProbabilityMeasure (Cube n)) :
    (∫ y, total (cubeValues y) ∂(law : Measure (Cube n))) =
      ∑ i, ∫ x, cubeTail law i x ∂uniform01 := by
  have hInt (i : Fin n) :
      Integrable (fun y : Cube n => (y i : ℝ)) (law : Measure (Cube n)) := by
    have hc : Continuous (fun y : Cube n => (y i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    exact (ContinuousMap.equivBoundedOfCompact _ _ ⟨_, hc⟩).integrable _
  unfold total cubeValues
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  exact Finset.sum_congr rfl (fun i _ => integral_cubeCoordinate_eq_integral_tail law i)

private theorem integrable_cubePut' (law : ProbabilityMeasure (Cube n)) :
    Integrable (fun y => cubePut y) (law : Measure (Cube n)) :=
  (ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _

private theorem integrable_cubeTotal' (law : ProbabilityMeasure (Cube n)) :
    Integrable (fun y => total (cubeValues y)) (law : Measure (Cube n)) := by
  have hc : Continuous (fun y : Cube n => total (cubeValues y)) := by
    unfold total cubeValues
    fun_prop
  exact (ContinuousMap.equivBoundedOfCompact _ _ ⟨_, hc⟩).integrable _

/-- A coupling of arbitrary bounded marginals bounds the put minimum at nearby
continuous survival profiles, without requiring its own marginals to be atomless. -/
theorem centralError_le_cubePut_add_tailDist (s : Fin n → SurvivalProfile)
    (law : ProbabilityMeasure (Cube n)) :
    centralError (fun i => (s i).unitLaw) ≤
      (∫ y, cubePut y ∂(law : Measure (Cube n))) +
        ∑ i, ∫ x, |cubeTail law i x - (s i).value x| ∂uniform01 := by
  let m (i : Fin n) := minMarginal (law.map (fun y => y i)) (s i).unitLaw
  have hm (i : Fin n) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      unitMeasureSurvival (m i) x = min (cubeTail law i x) ((s i).value x) := by
    dsimp only [m]
    rw [minMarginal_tail _ _ hx, ← cubeTail_eq_marginal,
      show unitMeasureSurvival (s i).unitLaw x = (s i).value x from unitLaw_tail _ hx]
  obtain ⟨lo, hlo, hputLo⟩ := exists_cubeCoupling_put_add_total_le_of_survival_ge law m
    (fun i x hx => by
      change unitMeasureSurvival (m i) x ≤ cubeTail law i x
      rw [hm i x hx]
      exact min_le_left _ _)
  have hloTail (i : Fin n) (x : ℝ) :
      cubeTail lo i x = unitMeasureSurvival (m i) x := by
    rw [cubeTail_eq_marginal]
    exact congrArg (fun l : ProbabilityMeasure unitInterval => unitMeasureSurvival l x) (hlo i)
  obtain ⟨other, hother, hputOther⟩ := exists_cubeCoupling_put_le_of_survival_le lo
    (fun i => (s i).unitLaw) (fun i x hx => by
      change cubeTail lo i x ≤ unitMeasureSurvival ((s i).unitLaw) x
      rw [hloTail, hm i x hx,
        show unitMeasureSurvival (s i).unitLaw x = (s i).value x from unitLaw_tail _ hx]
      exact min_le_right _ _)
  have hsum : (∑ i, ∫ x, cubeTail law i x ∂uniform01) -
      (∑ i, ∫ x, cubeTail lo i x ∂uniform01) ≤
      ∑ i, ∫ x, |cubeTail law i x - (s i).value x| ∂uniform01 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi : Integrable (s i).value uniform01 :=
      (s i).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← integral_sub (integrable_cubeTail law i) (integrable_cubeTail lo i)]
    apply integral_mono_ae ((integrable_cubeTail law i).sub (integrable_cubeTail lo i))
      ((integrable_cubeTail law i).sub hi).abs
    filter_upwards [ae_rank_mem] with x hx
    change cubeTail law i x - cubeTail lo i x ≤ |cubeTail law i x - (s i).value x|
    rw [hloTail, hm i x hx]
    rcases le_total (cubeTail law i x) ((s i).value x) with h | h
    · rw [min_eq_left h, sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h]
      exact le_abs_self _
  rw [integral_add (integrable_cubePut' lo) (integrable_cubeTotal' lo),
    integral_add (integrable_cubePut' law) (integrable_cubeTotal' law),
    integral_cubeTotal_eq_cubeTail lo, integral_cubeTotal_eq_cubeTail law] at hputLo
  linarith [centralError_le hother]

end Basket
