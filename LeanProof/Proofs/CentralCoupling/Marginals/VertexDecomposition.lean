import LeanProof.Proofs.CentralCoupling.Marginals.StochasticDominance

/-! The exact decomposition of the central put minimum. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Basket

variable {n : ℕ}

private theorem cubeMarginalReal_of_coupling {s : Fin n → SurvivalProfile}
    {law : ProbabilityMeasure (Cube n)}
    (hlaw : law ∈ cubeCouplings (fun i => (s i).unitLaw)) (i : Fin n) :
    (cubeMarginalReal law i : Measure ℝ) = (s i).cdf.measure := by
  have hc : Measurable (fun y : Cube n => y i) := measurable_pi_apply i
  have heq := congrArg (fun l : ProbabilityMeasure unitInterval => (l : Measure unitInterval)) (hlaw i)
  change Measure.map (fun y : Cube n => y i) (law : Measure (Cube n)) =
    ((s i).unitLaw : Measure unitInterval) at heq
  change Measure.map (fun y : Cube n => (y i : ℝ)) (law : Measure (Cube n)) = _
  rw [show (fun y : Cube n => (y i : ℝ)) = Subtype.val ∘ (fun y : Cube n => y i) by rfl,
    ← Measure.map_map measurable_subtype_coe hc, heq, SurvivalProfile.map_unitLaw]

theorem unitLaw_tail (s : SurvivalProfile) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (s.unitLaw : Measure unitInterval).real {y | x < (y : ℝ)} = s.value x := by
  have heq := s.map_unitLaw
  change ((s.unitLaw : Measure unitInterval) (Subtype.val ⁻¹' Ioi x)).toReal = _
  rw [← Measure.map_apply measurable_subtype_coe measurableSet_Ioi, heq,
    s.measure_Ioi_of_mem ⟨hx.1.le, hx.2⟩, ENNReal.toReal_ofReal (s.nonneg _ (Ioo_subset_Icc_self hx))]

theorem cubeCouplings_of_survival {s : Fin n → SurvivalProfile}
    {law : ProbabilityMeasure (Cube n)}
    (hTail : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (law : Measure (Cube n)).real {y | x < (y i : ℝ)} = (s i).value x) :
    law ∈ cubeCouplings (fun i => (s i).unitLaw) := by
  intro i
  let μ : Measure ℝ := cubeMarginalReal law i
  let ν := (s i).cdf.measure
  have hμ : ∀ᵐ x ∂μ, x ∈ unitInterval := cubeMarginalReal_ae_unit law i
  have hν : ∀ᵐ x ∂ν, x ∈ unitInterval := (s i).ae_mem_unitInterval
  have hTail' (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : μ.real (Ioi x) = ν.real (Ioi x) := by
    change (cubeMarginalReal law i : Measure ℝ).real (Ioi x) = ((s i).cdf.measure).real (Ioi x)
    rw [cubeMarginalReal_tail, hTail i x hx, measureReal_def, (s i).measure_Ioi_of_mem ⟨hx.1.le, hx.2⟩,
      ENNReal.toReal_ofReal ((s i).nonneg _ (Ioo_subset_Icc_self hx))]
  have hCdf : cdf μ = cdf ν := by
    ext x
    exact le_antisymm (cdf_le_of_unit_survival_le hν hμ (fun y hy => (hTail' y hy).symm.le) x)
      (cdf_le_of_unit_survival_le hμ hν (fun y hy => (hTail' y hy).le) x)
  have hLaw : μ = ν := Measure.eq_of_cdf _ _ hCdf
  apply Subtype.ext
  apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
  change Measure.map Subtype.val (Measure.map (fun y : Cube n => y i) (law : Measure (Cube n))) =
    Measure.map Subtype.val ((s i).unitLaw : Measure unitInterval)
  rw [Measure.map_map measurable_subtype_coe (measurable_pi_apply i), SurvivalProfile.map_unitLaw]
  exact hLaw

theorem survival_of_cubeCouplings {s : Fin n → SurvivalProfile}
    {law : ProbabilityMeasure (Cube n)}
    (hlaw : law ∈ cubeCouplings (fun i => (s i).unitLaw)) (i : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (law : Measure (Cube n)).real {y | x < (y i : ℝ)} = (s i).value x := by
  rw [← cubeMarginalReal_tail, cubeMarginalReal_of_coupling hlaw i, measureReal_def,
    (s i).measure_Ioi_of_mem ⟨hx.1.le, hx.2⟩, ENNReal.toReal_ofReal ((s i).nonneg _ (Ioo_subset_Icc_self hx))]

theorem endpoint_of_cubeCouplings {s : Fin n → SurvivalProfile}
    {law : ProbabilityMeasure (Cube n)}
    (hlaw : law ∈ cubeCouplings (fun i => (s i).unitLaw)) (i : Fin n) :
    (law : Measure (Cube n)).real {y | (y i : ℝ) = 1} = (s i).value 1 := by
  have hm : Measurable (fun y : Cube n => (y i : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  change ((law : Measure (Cube n)) ((fun y : Cube n => (y i : ℝ)) ⁻¹' {1})).toReal = _
  rw [← Measure.map_apply hm (measurableSet_singleton 1)]
  change ((cubeMarginalReal law i : Measure ℝ) {1}).toReal = _
  rw [cubeMarginalReal_of_coupling hlaw i, (s i).measure_singleton_one,
    ENNReal.toReal_ofReal ((s i).nonneg 1 unitInterval.one_mem)]

/-- The C1 identity, which only uses bounded survival laws, the endpoint masses and the
relation between unconditional and conditional survivals. -/
theorem centralError_decompose (s t : Fin n → SurvivalProfile) (p : Vec n)
    (hp : feasible p) (hP : total p < 1) (hEnd : ∀ i, (s i).value 1 = p i)
    (hTail : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (s i).value x = p i + (1 - total p) * (t i).value x) :
    centralError (fun i => (s i).unitLaw) =
      (1 - total p) * centralError (fun i => (t i).unitLaw) := by
  have hr : 0 < 1 - total p := sub_pos.mpr hP
  apply le_antisymm
  · obtain ⟨law, hLaw, hCost⟩ := exists_centralError (fun i => (t i).unitLaw)
    have hMix : vertexMixture p hp law ∈ cubeCouplings (fun i => (s i).unitLaw) := by
      apply cubeCouplings_of_survival
      intro i x hx
      rw [vertexMixture_tail p hp law i hx, survival_of_cubeCouplings hLaw i hx, hTail i x hx]
    exact (centralError_le hMix).trans_eq ((vertexMixture_put p hp law).trans (by rw [hCost]))
  · obtain ⟨law, hLaw, hCost⟩ := exists_centralError (fun i => (s i).unitLaw)
    have hEnd' (i : Fin n) : (law : Measure (Cube n)).real {y | (y i : ℝ) = 1} = p i :=
      (endpoint_of_cubeCouplings hLaw i).trans (hEnd i)
    have hM : 1 - total p ≤ 1 - (∑ i, (law : Measure (Cube n)).real {y | (y i : ℝ) = 1}) := by
      simp_rw [hEnd', total]
      exact le_rfl
    obtain ⟨retained, hTailRet, hCostRet⟩ := exists_retained_law law hr hM
    obtain ⟨other, hOther, hCostOther⟩ := exists_cubeCoupling_put_le_of_survival_le retained
      (fun i => (t i).unitLaw) (by
        intro i x hx
        rw [unitLaw_tail _ hx]
        refine (hTailRet i x hx.2).trans_eq ?_
        rw [hEnd', survival_of_cubeCouplings hLaw i hx, hTail i x hx, add_sub_cancel_left,
          mul_div_cancel_left₀ _ hr.ne'])
    exact (mul_le_mul_of_nonneg_left ((centralError_le hOther).trans hCostOther) hr.le).trans
      (hCostRet.trans_eq hCost)

end Basket
