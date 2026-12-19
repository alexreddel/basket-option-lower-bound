import LeanProof.Proofs.CentralCoupling.PutMinimum
import LeanProof.Proofs.CentralCoupling.Compactness.SmallDimensions
import LeanProof.Proofs.CentralCoupling.Marginals.VertexDecomposition

/-! The layer-cake calculation for the central conditional means. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Basket

variable {n : ℕ}

/-- The mean of a bounded coordinate is the integral of its survival over the unit interval. -/
theorem integral_cubeCoordinate_eq_integral_tail (law : ProbabilityMeasure (Cube n))
    (i : Fin n) :
    (∫ y : Cube n, (y i : ℝ) ∂(law : Measure (Cube n))) =
      ∫ x, (law : Measure (Cube n)).real {y | x < (y i : ℝ)} ∂uniform01 := by
  have hCont : Continuous fun y : Cube n => (y i : ℝ) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hInt : Integrable (fun y : Cube n => (y i : ℝ)) (law : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ ⟨_, hCont⟩).integrable _
  rw [hInt.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun y => (y i).prop.1)]
  unfold uniform01
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
  intro x hx
  have h1 : 1 ≤ x := le_of_not_gt fun ht => hx.2 ⟨hx.1, ht⟩
  have hEmpty : {y : Cube n | x < (y i : ℝ)} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact not_lt.mpr ((y i).prop.2.trans h1)
  simp [hEmpty]

/-- Under the central mean equation, a coupling of the conditional marginals has mean one. -/
theorem integral_cubeTotal_eq_one {z : Family n} (h : centralInput z)
    (law : ProbabilityMeasure (Cube n))
    (hTail : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (law : Measure (Cube n)).real {y | x < (y i : ℝ)} =
        (conditionalSurvival z h i).value x) :
    (∫ y, total (cubeValues y) ∂(law : Measure (Cube n))) = 1 := by
  have hInt (i : Fin n) : Integrable (fun y : Cube n => (y i : ℝ)) (law : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _
      ⟨_, continuous_subtype_val.comp (continuous_apply i)⟩).integrable _
  have hCoord (i : Fin n) :
      (∫ y : Cube n, (y i : ℝ) ∂(law : Measure (Cube n))) =
        ((∫ x, survival z i x ∂uniform01) - endpoint z i) / (1 - total (endpoint z)) := by
    rw [integral_cubeCoordinate_eq_integral_tail]
    have hAe : ∀ᵐ x ∂uniform01,
        (law : Measure (Cube n)).real {y | x < (y i : ℝ)} =
          (conditionalSurvival z h i).value x :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => hTail i x hx)
    rw [integral_congr_ae hAe]
    change (∫ x, (survival z i x - endpoint z i) / (1 - total (endpoint z)) ∂uniform01) = _
    have hS : Integrable (survival z i) uniform01 :=
      (continuousOn_survival h i).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [integral_div, integral_sub hS (integrable_const _), integral_const]
    simp [uniform01, measureReal_def, Real.volume_Ioo]
  change (∫ y, ∑ i, (y i : ℝ) ∂(law : Measure (Cube n))) = 1
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp_rw [hCoord]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, h.2.2.2]
  exact div_self (sub_ne_zero.mpr h.2.1.ne')

/-- A conditional coupling of zero put cost establishes Lemma C for its profiles. -/
theorem centralConclusion_of_zero_put {z : Family n} (h : centralInput z)
    (law : ProbabilityMeasure (Cube n))
    (hTail : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (law : Measure (Cube n)).real {y | x < (y i : ℝ)} =
        (conditionalSurvival z h i).value x)
    (hCost : (∫ x, cubePut x ∂(law : Measure (Cube n))) = 0) :
    centralConclusion z := by
  have hMap := (continuous_cubeValues (n := n)).measurable
  let push : ProbabilityMeasure (Vec n) := law.map cubeValues
  refine ⟨(push : Measure (Vec n)), push.prop, ?_, ?_⟩
  · rw [show (push : Measure (Vec n)) = (law : Measure (Cube n)).map cubeValues by rfl,
      ae_map_iff hMap.aemeasurable]
    · exact (ae_total_eq_one_of_cubePut_eq_zero law (integral_cubeTotal_eq_one h law hTail) hCost).mono
        fun x hx => ⟨fun i => (x i).prop, hx⟩
    · have hs : MeasurableSet {y : Vec n | ∀ i, y i ∈ Icc (0 : ℝ) 1} := by
        rw [show {y : Vec n | ∀ i, y i ∈ Icc (0 : ℝ) 1} =
          ⋂ i, (fun y : Vec n => y i) ⁻¹' Icc 0 1 by aesop]
        exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
      exact hs.inter (measurableSet_singleton 1 |>.preimage (by unfold total; fun_prop))
  · intro i x hx
    change (((law : Measure (Cube n)).map cubeValues)
      ((fun y : Vec n => y i) ⁻¹' Ioi x)).toReal = _
    rw [Measure.map_apply hMap (measurableSet_Ioi.preimage (measurable_pi_apply i))]
    exact hTail i x hx

/-- The unconditional survival law attached to a central score. -/
def centralSurvivalProfile (z : Family n) (h : centralInput z) (i : Fin n) : SurvivalProfile where
  value := survival z i
  continuousOn := continuousOn_survival h i
  antitoneOn := antitoneOn_survival h i
  nonneg x _ := (Phi_pos (-(z i x))).le
  le_one x _ := (Phi_lt_one (-(z i x))).le

/-- The unconditional and conditional minima of the central inputs satisfy C1. -/
theorem centralError_eq_conditional {z : Family n} (h : centralInput z) :
    centralError (fun i => (centralSurvivalProfile z h i).unitLaw) =
      (1 - total (endpoint z)) * centralError (fun i => (conditionalSurvival z h i).unitLaw) := by
  have hp : feasible (endpoint z) :=
    ⟨fun i => (Phi_pos (-(z i 1))).le, h.2.1.le⟩
  apply centralError_decompose _ _ _ hp h.2.1 (fun _ => rfl)
  intro i x _
  change survival z i x = endpoint z i +
    (1 - total (endpoint z)) * ((survival z i x - endpoint z i) / (1 - total (endpoint z)))
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h.2.1.ne')]
  ring

/-- To finish Lemma C it suffices to establish that its unconditional put minimum vanishes. -/
theorem centralConclusion_of_centralError_zero {z : Family n} (h : centralInput z)
    (hZero : centralError (fun i => (centralSurvivalProfile z h i).unitLaw) = 0) :
    centralConclusion z := by
  obtain ⟨law, hLaw, hCost⟩ := exists_centralError (fun i => (conditionalSurvival z h i).unitLaw)
  apply centralConclusion_of_zero_put h law (fun i _ hx => survival_of_cubeCouplings hLaw i hx)
  rw [hCost]
  rw [centralError_eq_conditional h] at hZero
  exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr h.2.1.ne')

end Basket
