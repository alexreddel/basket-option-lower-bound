import LeanProof.Proofs.CentralCoupling.PutMinimum

/-! The zero-coordinate dimension reduction of the central put problem. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Basket

variable {n : ℕ}

private def pointZero : ProbabilityMeasure unitInterval := ⟨Measure.dirac 0, inferInstance⟩

private def padZero (x : Cube n) : Cube (n + 1) :=
  Fin.cons (α := fun _ => unitInterval) 0 x

private theorem measurable_consZero : Measurable (padZero : Cube n → Cube (n + 1)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases
  · exact measurable_const
  · exact measurable_pi_apply _

private theorem measurable_cubeTail : Measurable (Fin.tail : Cube (n + 1) → Cube n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.succ

private theorem cubePut_consZero (x : Cube n) : cubePut (Fin.cons (0 : unitInterval) x) = cubePut x := by
  change max (1 - total (cubeValues (Fin.cons (0 : unitInterval) x))) 0 =
    max (1 - total (cubeValues x)) 0
  simp [total, cubeValues, Fin.sum_univ_succ]

/-- Adjoining a deterministic zero leaves the central put minimum unchanged. -/
theorem centralError_cons_zero (marginal : Fin n → ProbabilityMeasure unitInterval) :
    centralError (Fin.cons pointZero marginal) = centralError marginal := by
  apply le_antisymm
  · obtain ⟨law, hLaw, hCost⟩ := exists_centralError marginal
    let padded := law.map padZero
    have hPadded : padded ∈ cubeCouplings (Fin.cons pointZero marginal) := by
      intro i
      apply Subtype.ext
      change Measure.map (fun x : Cube (n + 1) => x i)
        (Measure.map padZero (law : Measure (Cube n))) = _
      rw [Measure.map_map (measurable_pi_apply i) measurable_consZero]
      cases i using Fin.cases with
      | zero =>
        change Measure.map (fun _ : Cube n => (0 : unitInterval)) (law : Measure (Cube n)) = Measure.dirac 0
        simp [Measure.map_const]
      | succ i =>
        exact congrArg (fun μ : ProbabilityMeasure unitInterval => (μ : Measure unitInterval)) (hLaw i)
    have hCostPadded : (∫ x, cubePut x ∂(padded : Measure (Cube (n + 1)))) = centralError marginal := by
      change (∫ x, cubePut x ∂(Measure.map padZero (law : Measure (Cube n)))) = _
      rw [integral_map measurable_consZero.aemeasurable cubePut.continuous.aestronglyMeasurable]
      simp_rw [padZero, cubePut_consZero]
      exact hCost
    exact (centralError_le hPadded).trans_eq hCostPadded
  · obtain ⟨law, hLaw, hCost⟩ := exists_centralError (Fin.cons pointZero marginal)
    let reduced : ProbabilityMeasure (Cube n) := law.map Fin.tail
    have hReduced : reduced ∈ cubeCouplings marginal := by
      intro i
      apply Subtype.ext
      change Measure.map (fun x : Cube n => x i)
        (Measure.map Fin.tail (law : Measure (Cube (n + 1)))) = _
      rw [Measure.map_map (measurable_pi_apply i) measurable_cubeTail]
      exact congrArg (fun μ : ProbabilityMeasure unitInterval => (μ : Measure unitInterval)) (hLaw i.succ)
    have hZero : ∀ᵐ x ∂(law : Measure (Cube (n + 1))), x 0 = 0 := by
      have hm : Measurable (fun x : Cube (n + 1) => x 0) := measurable_pi_apply 0
      apply (ae_map_iff hm.aemeasurable (measurableSet_singleton 0)).mp
      have hm0 := congrArg (fun μ : ProbabilityMeasure unitInterval => (μ : Measure unitInterval)) (hLaw 0)
      change Measure.map (fun x : Cube (n + 1) => x 0) (law : Measure (Cube (n + 1))) =
        Measure.dirac 0 at hm0
      rw [hm0]
      simp [ae_dirac_eq]
    have hCostReduced : (∫ x, cubePut x ∂(reduced : Measure (Cube n))) =
        centralError (Fin.cons pointZero marginal) := by
      rw [← hCost]
      change (∫ x, cubePut x ∂Measure.map Fin.tail (law : Measure (Cube (n + 1)))) = _
      rw [integral_map measurable_cubeTail.aemeasurable cubePut.continuous.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hZero] with x hx
      rw [← cubePut_consZero (Fin.tail x), show Fin.cons (0 : unitInterval) (Fin.tail x) = x by
        rw [← hx, Fin.cons_self_tail]]
    exact (centralError_le hReduced).trans_eq hCostReduced

end Basket
