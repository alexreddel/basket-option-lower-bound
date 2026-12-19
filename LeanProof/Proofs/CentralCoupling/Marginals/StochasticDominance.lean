import LeanProof.Proofs.CentralCoupling.Marginals.VertexMixture
import LeanProof.Proofs.CentralCoupling.Marginals.Survival
import LeanProof.Proofs.Ranks.Quantiles
import LeanProof.Proofs.Ranks.RankLift

/-! Stochastic domination for the retained and conditional marginals. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Basket

variable {n : ℕ}

private def unitProjection := Set.projIcc (0 : ℝ) 1 zero_le_one

private theorem measurable_unitProjection : Measurable unitProjection :=
  continuous_projIcc.measurable

/-- A survival profile viewed as a probability law on the subtype `[0,1]`. -/
def SurvivalProfile.unitLaw (s : SurvivalProfile) : ProbabilityMeasure unitInterval :=
  ProbabilityMeasure.map ⟨s.cdf.measure, inferInstance⟩ unitProjection

private theorem toReal_unitProjection_map (μ : Measure ℝ)
    (h : ∀ᵐ x ∂μ, x ∈ unitInterval) :
    Measure.map Subtype.val (Measure.map unitProjection μ) = μ := by
  rw [Measure.map_map measurable_subtype_coe measurable_unitProjection]
  have hEq : (Subtype.val ∘ unitProjection) =ᵐ[μ] id := h.mono fun x hx => by
    change (unitProjection x : ℝ) = x
    simp [unitProjection, projIcc_of_mem zero_le_one hx]
  rw [Measure.map_congr hEq, Measure.map_id]

theorem SurvivalProfile.map_unitLaw (s : SurvivalProfile) :
    Measure.map Subtype.val (s.unitLaw : Measure unitInterval) = s.cdf.measure :=
  toReal_unitProjection_map s.cdf.measure s.ae_mem_unitInterval

/-- On laws carried by the unit interval, strict survival ordering on the open interval
determines the ordering of their CDFs on the whole real line. -/
theorem cdf_le_of_unit_survival_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, x ∈ unitInterval)
    (hν : ∀ᵐ x ∂ν, x ∈ unitInterval)
    (hTail : ∀ x ∈ Ioo (0 : ℝ) 1, μ.real (Ioi x) ≤ ν.real (Ioi x)) :
    ∀ x, cdf ν x ≤ cdf μ x := by
  have hInterior : ∀ x ∈ Ioo (0 : ℝ) 1, cdf ν x ≤ cdf μ x := by
    intro x hx
    have hμ' := measure_add_measure_compl (μ := μ) (measurableSet_Iic (a := x))
    have hν' := measure_add_measure_compl (μ := ν) (measurableSet_Iic (a := x))
    rw [compl_Iic, measure_univ] at hμ' hν'
    have hμr := congrArg ENNReal.toReal hμ'
    have hνr := congrArg ENNReal.toReal hν'
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hμr hνr
    rw [cdf_eq_real, cdf_eq_real]
    have hTail' : (μ (Ioi x)).toReal ≤ (ν (Ioi x)).toReal := hTail x hx
    change (ν (Iic x)).toReal ≤ (μ (Iic x)).toReal
    linarith
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hZero (m : Measure ℝ) [IsProbabilityMeasure m]
        (hm : ∀ᵐ y ∂m, y ∈ unitInterval) : cdf m x = 0 := by
      have hNull : m (Iic x) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        exact hm.mono fun y hy hyx => (hx.not_ge (hy.1.trans hyx)).elim
      simp [cdf_eq_real, measureReal_def, hNull]
    rw [hZero μ hμ, hZero ν hν]
  · have hμ0 := ((cdf μ).right_continuous 0).mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
    have hν0 := ((cdf ν).right_continuous 0).mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
    apply le_of_tendsto_of_tendsto hν0 hμ0
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy using hInterior y hy
  · by_cases hx1 : x < 1
    · exact hInterior x ⟨hx, hx1⟩
    have hOne (m : Measure ℝ) [IsProbabilityMeasure m]
        (hm : ∀ᵐ y ∂m, y ∈ unitInterval) : cdf m x = 1 := by
      have hNull : m (Ioi x) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        exact hm.mono fun y hy hxy => (hxy.not_ge (hy.2.trans (le_of_not_gt hx1))).elim
      have hAll : m (Iic x) = m univ :=
        measure_of_measure_compl_eq_zero (by simpa only [compl_Iic] using hNull)
      simp [cdf_eq_real, measureReal_def, hAll]
    rw [hOne μ hμ, hOne ν hν]

theorem quantile_le_of_cdf_ge {μ ν : Measure ℝ} (h : ∀ x, cdf ν x ≤ cdf μ x)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : quantile μ u ≤ quantile ν u :=
  (quantile_le_iff μ hu).2 <|
    ((quantile_le_iff ν hu).1 le_rfl).trans (h _)

/-- The real law of one coordinate of a cube coupling. -/
def cubeMarginalReal (law : ProbabilityMeasure (Cube n)) (i : Fin n) : ProbabilityMeasure ℝ :=
  law.map (fun y => (y i : ℝ))

theorem cubeMarginalReal_ae_unit (law : ProbabilityMeasure (Cube n)) (i : Fin n) :
    ∀ᵐ x ∂(cubeMarginalReal law i : Measure ℝ), x ∈ unitInterval := by
  have hMeas : Measurable (fun y : Cube n => (y i : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  change ∀ᵐ x ∂(Measure.map (fun y : Cube n => (y i : ℝ)) (law : Measure (Cube n))),
    x ∈ unitInterval
  exact (ae_map_iff hMeas.aemeasurable measurableSet_Icc).2
    (Eventually.of_forall fun y => (y i).prop)

theorem cubeMarginalReal_tail (law : ProbabilityMeasure (Cube n)) (i : Fin n) (x : ℝ) :
    (cubeMarginalReal law i : Measure ℝ).real (Ioi x) =
      (law : Measure (Cube n)).real {y | x < (y i : ℝ)} := by
  have hMeas : Measurable (fun y : Cube n => (y i : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  simp only [cubeMarginalReal, ProbabilityMeasure.toMeasure_map, measureReal_def,
    Measure.map_apply hMeas measurableSet_Ioi]
  rfl

private def projectCube (x : Vec n) : Cube n := fun i => unitProjection (x i)

private theorem measurable_projectCube : Measurable (projectCube : Vec n → Cube n) :=
  Measurable.of_eval fun i => measurable_unitProjection.comp (measurable_pi_apply i)

@[simp] private theorem projectCube_cubeValues (x : Cube n) : projectCube (cubeValues x) = x := by
  ext i
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one (x i).prop)

private theorem map_unitProjection_val (μ : Measure unitInterval) :
    Measure.map unitProjection (Measure.map Subtype.val μ) = μ := by
  rw [Measure.map_map measurable_unitProjection measurable_subtype_coe]
  have : unitProjection ∘ (Subtype.val : unitInterval → ℝ) = id := by
    funext x
    exact (projIcc_of_mem zero_le_one x.prop).trans (Subtype.eta x _)
  rw [this, Measure.map_id]

private def projectedQuantiles (marginal : Fin n → Measure ℝ) (u : Vec n) : Cube n :=
  projectCube (holdings (fun i => quantile (marginal i)) u)

private theorem exists_cubeCoupling_integral_le_of_quantiles
    (law : ProbabilityMeasure (Cube n)) (marginal : Fin n → ProbabilityMeasure unitInterval)
    (cost : C(Cube n, ℝ))
    (hCost : ∀ (u : Vec n), (∀ i, u i ∈ Ioo (0 : ℝ) 1) →
      cost (projectedQuantiles (fun i => Measure.map Subtype.val
        (marginal i : Measure unitInterval)) u) ≤
      cost (projectedQuantiles (fun i => (cubeMarginalReal law i : Measure ℝ)) u)) :
    ∃ other ∈ cubeCouplings marginal,
      (∫ y, cost y ∂(other : Measure (Cube n))) ≤ ∫ y, cost y ∂(law : Measure (Cube n)) := by
  let μ (i : Fin n) := cubeMarginalReal law i
  let ν (i : Fin n) : ProbabilityMeasure ℝ := (marginal i).map Subtype.val
  let Q (i : Fin n) := quantile (μ i : Measure ℝ)
  let R (i : Fin n) := quantile (ν i : Measure ℝ)
  have hQm (i : Fin n) : Measurable (Q i) := measurable_quantile _
  have hRm (i : Fin n) : Measurable (R i) := measurable_quantile _
  have hQcouples : couples Q ((law.map cubeValues : ProbabilityMeasure (Vec n)) : Measure _) := by
    refine ⟨(law.map cubeValues).prop, fun i => ?_⟩
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_pi_apply i) continuous_cubeValues.measurable,
      map_quantile_uniform01]
    rfl
  obtain ⟨ranks, hr, hRanks⟩ := exists_rankCouples_map hQm hQcouples
  let := hr.1
  let lo := projectCube ∘ holdings Q
  let hi := projectCube ∘ holdings R
  have hlo : Measurable lo := measurable_projectCube.comp (measurable_holdings hQm)
  have hhi : Measurable hi := measurable_projectCube.comp (measurable_holdings hRm)
  have hLoMap : Measure.map lo ranks = (law : Measure (Cube n)) := by
    rw [← Measure.map_map measurable_projectCube (measurable_holdings hQm), hRanks,
      ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_projectCube
        continuous_cubeValues.measurable]
    have hId : (projectCube ∘ cubeValues) = (id : Cube n → Cube n) :=
      funext projectCube_cubeValues
    rw [hId, Measure.map_id]
  let other : ProbabilityMeasure (Cube n) := ProbabilityMeasure.map ⟨ranks, hr.1⟩ hi
  have hOther : other ∈ cubeCouplings marginal := by
    intro i
    apply Subtype.ext
    change Measure.map (fun y : Cube n => y i) (Measure.map hi ranks) = marginal i
    rw [Measure.map_map (measurable_pi_apply i) hhi]
    change Measure.map ((unitProjection ∘ R i) ∘ fun u : Vec n => u i) ranks = marginal i
    rw [← Measure.map_map (measurable_unitProjection.comp (hRm i)) (measurable_pi_apply i),
      hr.2 i, ← Measure.map_map measurable_unitProjection (hRm i), map_quantile_uniform01]
    exact map_unitProjection_val (marginal i)
  have hPoint : ∀ᵐ u ∂ranks, cost (hi u) ≤ cost (lo u) := by
    filter_upwards [ae_all_iff.mpr (ae_rankCoordinates hr)] with u hu
    exact hCost u hu
  have hInt (l : ProbabilityMeasure (Cube n)) :
      Integrable (fun x => cost x) (l : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ cost).integrable _
  have hIhi := (integrable_map_measure cost.continuous.aestronglyMeasurable hhi.aemeasurable).mp
    (hInt other)
  have hIlo := (integrable_map_measure cost.continuous.aestronglyMeasurable hlo.aemeasurable).mp
    (hLoMap.symm ▸ hInt law)
  refine ⟨other, hOther, ?_⟩
  change (∫ y, cost y ∂Measure.map hi ranks) ≤ ∫ y, cost y ∂(law : Measure (Cube n))
  rw [← hLoMap, integral_map hhi.aemeasurable cost.continuous.aestronglyMeasurable,
    integral_map hlo.aemeasurable cost.continuous.aestronglyMeasurable]
  exact integral_mono_ae hIhi hIlo hPoint

private theorem cdf_map_unitMarginal_ae_unit (marginal : ProbabilityMeasure unitInterval) :
    ∀ᵐ x ∂(Measure.map Subtype.val (marginal : Measure unitInterval)), x ∈ unitInterval :=
  (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).2
    (Eventually.of_forall fun y : unitInterval => y.prop)

private theorem projectedQuantiles_total_le {μ ν : Fin n → Measure ℝ}
    (h : ∀ i x, cdf (ν i) x ≤ cdf (μ i) x) {u : Vec n}
    (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    total (cubeValues (projectedQuantiles μ u)) ≤ total (cubeValues (projectedQuantiles ν u)) := by
  unfold total
  apply Finset.sum_le_sum
  intro i _
  exact monotone_projIcc zero_le_one (quantile_le_of_cdf_ge (h i) (hu i))

/-- Raise a joint law's coordinates to stochastically larger marginals by lifting to common
ranks. This can only decrease the expected put. -/
theorem exists_cubeCoupling_put_le_of_survival_le (law : ProbabilityMeasure (Cube n))
    (marginal : Fin n → ProbabilityMeasure unitInterval)
    (hTail : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (law : Measure (Cube n)).real {y | x < (y i : ℝ)} ≤
        (marginal i : Measure unitInterval).real {y | x < (y : ℝ)}) :
    ∃ other ∈ cubeCouplings marginal,
      (∫ y, cubePut y ∂(other : Measure (Cube n))) ≤ ∫ y, cubePut y ∂(law : Measure (Cube n)) := by
  apply exists_cubeCoupling_integral_le_of_quantiles law marginal cubePut
  intro u hu
  have hDom (i : Fin n) : ∀ x,
      cdf (Measure.map Subtype.val (marginal i : Measure unitInterval)) x ≤ cdf (cubeMarginalReal law i) x := by
    apply cdf_le_of_unit_survival_le (cubeMarginalReal_ae_unit law i)
      (cdf_map_unitMarginal_ae_unit (marginal i))
    intro x hx
    rw [cubeMarginalReal_tail]
    simp only [measureReal_def, Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
    exact hTail i x hx
  exact max_le_max (sub_le_sub_left (projectedQuantiles_total_le hDom hu) 1) le_rfl

/-- Lowering the coordinates under common ranks decreases the expectation of the put plus
the sum, which is a nondecreasing function of the sum. -/
theorem exists_cubeCoupling_put_add_total_le_of_survival_ge (law : ProbabilityMeasure (Cube n))
    (marginal : Fin n → ProbabilityMeasure unitInterval)
    (hTail : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (marginal i : Measure unitInterval).real {y | x < (y : ℝ)} ≤
        (law : Measure (Cube n)).real {y | x < (y i : ℝ)}) :
    ∃ other ∈ cubeCouplings marginal,
      (∫ y, cubePut y + total (cubeValues y) ∂(other : Measure (Cube n))) ≤
        ∫ y, cubePut y + total (cubeValues y) ∂(law : Measure (Cube n)) := by
  let cost : C(Cube n, ℝ) := ⟨fun x => cubePut x + total (cubeValues x), by
    apply cubePut.continuous.add
    unfold total cubeValues
    fun_prop⟩
  apply exists_cubeCoupling_integral_le_of_quantiles law marginal cost
  intro u hu
  have hDom (i : Fin n) : ∀ x,
      cdf (cubeMarginalReal law i) x ≤ cdf (Measure.map Subtype.val (marginal i : Measure unitInterval)) x := by
    apply cdf_le_of_unit_survival_le (cdf_map_unitMarginal_ae_unit (marginal i))
      (cubeMarginalReal_ae_unit law i)
    intro x hx
    rw [cubeMarginalReal_tail]
    simp only [measureReal_def, Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
    exact hTail i x hx
  have hS := projectedQuantiles_total_le hDom hu
  have hmax (x : Cube n) : cost x = max 1 (total (cubeValues x)) := by
    change max (1 - total (cubeValues x)) 0 + total (cubeValues x) = _
    rw [← max_add_add_right]
    simp
  rw [hmax, hmax]
  exact max_le_max le_rfl hS

end Basket
