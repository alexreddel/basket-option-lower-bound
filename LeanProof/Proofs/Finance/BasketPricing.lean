import LeanProof.Proofs.ConvexOrder.LeastSum
import LeanProof.Definitions
import LeanProof.Proofs.Finance.ExpectedShortfall
import LeanProof.Proofs.Finance.LognormalMarginals

/-! Consequences of the convex-order minimum for utility and basket prices. -/

noncomputable section
open MeasureTheory Set

namespace Basket

variable {n : ℕ}

theorem corollaryL_of_convexOrderMinimum (h : ConvexOrderMinimum) : CorollaryL :=
  corollaryL_of_theoremA (theoremA_of_convexOrderMinimum h)

theorem leastSumLaw_maximizes_concave {Q : Family n} {law other : Measure (Vec n)}
    (h : leastSumLaw Q law) (ho : couples Q other)
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f)
    (hl : Integrable f (sumLaw law)) (hr : Integrable f (sumLaw other)) :
    (∫ x, f x ∂sumLaw other) ≤ ∫ x, f x ∂sumLaw law := by
  have hc := h.2 other ho (fun x => -f x) hf.neg hl.neg hr.neg
  rw [integral_neg, integral_neg] at hc
  exact neg_le_neg_iff.mp hc

theorem leastSumLaw_expectedShortfall {Q : Family n} (hQ : rankInput Q)
    {law other : Measure (Vec n)} (ho : couples Q other)
    (h : leastSumLaw Q law) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    expectedShortfall (sumLaw law) α ≤ expectedShortfall (sumLaw other) α := by
  have hl := h.1
  let : IsProbabilityMeasure law := hl.1
  let : IsProbabilityMeasure other := ho.1
  have : IsProbabilityMeasure (sumLaw law) := by unfold sumLaw; infer_instance
  have : IsProbabilityMeasure (sumLaw other) := by unfold sumLaw; infer_instance
  have hInt := integrable_sumLaw hQ hl
  have hInt' := integrable_sumLaw hQ ho
  exact expectedShortfall_le_of_stopLoss_le _ _ hInt hInt' hα ((h.2 other ho).stopLoss_le hInt hInt')

theorem weightedQuantiles_rankInput {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    {Q : Family n} (hQ : rankInput Q) : rankInput (weightedQuantiles w Q) := by
  intro i
  exact ⟨measurable_const.mul (hQ i).1,
    fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left ((hQ i).2.1 hx hy hxy) (hw i),
    (hQ i).2.2.const_mul _⟩

theorem weightedQuantiles_scoreConvex {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    {Q : Family n} (hQ : scoreConvex Q) : scoreConvex (weightedQuantiles w Q) := by
  intro i
  exact (hQ i).smul (hw i)


/-- Both extrema in the cut formula are attained, by one joint law at all strikes. -/
theorem call_extrema_of_theoremA (h : TheoremA)
    (hn : 0 < n) (Q : Family n) (hQ : rankInput Q) (hConvex : scoreConvex Q) :
    ∃ law ∈ jointLaws Q, ∀ K : ℝ, ∃ p ∈ cuts n,
      sInf (callValues Q K) = sSup (cutValues Q K) ∧
      call law K = sInf (callValues Q K) ∧
      cutObjective Q K p = sSup (cutValues Q K) := by
  obtain ⟨law, hl, hw⟩ := h n hn Q hQ hConvex
  refine ⟨law, hl, fun K => ?_⟩
  obtain ⟨p, hp, he, hmax, hmin⟩ := hw K
  have least : IsLeast (callValues Q K) (call law K) := by
    refine ⟨⟨law, hl, rfl⟩, ?_⟩
    rintro _ ⟨other, ho, rfl⟩
    exact hmin other ho
  have greatest : IsGreatest (cutValues Q K) (cutObjective Q K p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmax q hq
  exact ⟨p, hp, least.csInf_eq.trans (he.trans greatest.csSup_eq.symm),
    least.csInf_eq.symm, greatest.csSup_eq.symm⟩

theorem discounted_call_put_of_convexOrderMinimum (h : ConvexOrderMinimum)
    (hn : 0 < n) {Q : Family n} (hQ : rankInput Q) (hConvex : scoreConvex Q)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ law : Measure (Vec n), couples Q law ∧
      ∀ K : ℝ, ∃ p : Vec n, feasible p ∧ D * call law K = D * cutObjective Q K p ∧
        D * put law K = D * (cutObjective Q K p + K - meanSum Q) ∧
        ∀ other : Measure (Vec n), couples Q other →
          D * call law K ≤ D * call other K ∧ D * put law K ≤ D * put other K := by
  obtain ⟨law, hl, hw⟩ := theoremA_of_convexOrderMinimum h n hn Q hQ hConvex
  refine ⟨law, hl, fun K => ?_⟩
  obtain ⟨p, hp, he, _, hm⟩ := hw K
  refine ⟨p, hp, congrArg (D * ·) he, ?_, fun other ho => ?_⟩
  · rw [put_call_parity hQ hl, he]
  · refine ⟨mul_le_mul_of_nonneg_left (hm other ho) hD, ?_⟩
    rw [put_call_parity hQ hl, put_call_parity hQ ho]
    exact mul_le_mul_of_nonneg_left (by linarith [hm other ho]) hD


theorem integral_abs_deviation {Q : Family n} (hQ : rankInput Q)
    {law : Measure (Vec n)} (hlaw : couples Q law) (a : ℝ) :
    (∫ x, |total x - a| ∂law) = 2 * call law a + a - meanSum Q := by
  let : IsProbabilityMeasure law := hlaw.1
  have htot : Integrable total law :=
    integrable_finsetSum _ fun i _ => integrable_holding hQ hlaw i
  have hc : Integrable (fun x : Vec n => max (total x - a) 0) law :=
    (htot.sub (integrable_const a)).sup (integrable_const 0)
  have hp : Integrable (fun x : Vec n => max (a - total x) 0) law :=
    ((integrable_const a).sub htot).sup (integrable_const 0)
  have he (x : Vec n) : |total x - a| = max (total x - a) 0 + max (a - total x) 0 := by
    rcases le_total a (total x) with h | h
    · simp [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h)]
    · simp [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h)]
  simp_rw [he]
  rw [integral_add hc hp]
  change call law a + put law a = _
  rw [put_call_parity hQ hlaw]
  ring


theorem corollaryL : CorollaryL :=
  corollaryL_of_convexOrderMinimum convexOrderMinimum

end Basket
