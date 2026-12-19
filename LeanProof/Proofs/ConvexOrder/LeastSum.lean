import LeanProof.Proofs.Attainment.Simultaneous
import LeanProof.Proofs.CentralCoupling.Theorem
import LeanProof.Proofs.ConvexOrder.FromStopLoss
import LeanProof.Proofs.Ranks.Quantiles

/-! Supporting convex-order results for MainTheorems.lean. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Basket

variable {n : ℕ}

theorem integrable_sumLaw {Q : Family n} (hQ : rankInput Q) {law : Measure (Vec n)}
    (hlaw : couples Q law) : Integrable (fun x : ℝ => x) (sumLaw law) := by
  apply (integrable_map_measure measurable_id.aestronglyMeasurable
    continuous_total.measurable.aemeasurable).2
  change Integrable (fun x : Vec n => ∑ i, x i) law
  exact integrable_finsetSum Finset.univ fun i _ => integrable_holding hQ hlaw i

theorem integral_sumLaw {Q : Family n} (hQ : rankInput Q) {law : Measure (Vec n)}
    (hlaw : couples Q law) : (∫ x, x ∂sumLaw law) = meanSum Q :=
  (integral_map continuous_total.measurable.aemeasurable
    measurable_id.aestronglyMeasurable).trans (integral_total hQ hlaw)

theorem least_sumLaw_unique {Q : Family n} (hQ : rankInput Q)
    {law other : Measure (Vec n)}
    (h₁ : leastSumLaw Q law) (h₂ : leastSumLaw Q other) : sumLaw other = sumLaw law := by
  have hlaw := h₁.1
  have hother := h₂.1
  let : IsProbabilityMeasure law := hlaw.1
  let : IsProbabilityMeasure other := hother.1
  have : IsProbabilityMeasure (sumLaw law) := by unfold sumLaw; infer_instance
  have : IsProbabilityMeasure (sumLaw other) := by unfold sumLaw; infer_instance
  exact convexOrder_eq (integrable_sumLaw hQ hother) (integrable_sumLaw hQ hlaw)
    (h₂.2 law hlaw) (h₁.2 other hother)


theorem theoremA_of_convexOrderMinimum (h : ConvexOrderMinimum) : TheoremA := by
  intro n hn Q hQ hG
  obtain ⟨law, ⟨hlaw, hleast⟩, hp, _⟩ := h n hn Q hQ hG
  let : IsProbabilityMeasure law := hlaw.1
  refine ⟨law, hlaw, fun K => ?_⟩
  obtain ⟨p, hfeas, he, hmax⟩ := hp K
  refine ⟨p, hfeas, he, hmax, fun other hother => ?_⟩
  let : IsProbabilityMeasure other := hother.1
  have : IsProbabilityMeasure (sumLaw law) := by unfold sumLaw; infer_instance
  have : IsProbabilityMeasure (sumLaw other) := by unfold sumLaw; infer_instance
  simpa only [sumLaw, stopLoss_sum] using
    (hleast other hother).stopLoss_le (integrable_sumLaw hQ hlaw)
      (integrable_sumLaw hQ hother) K

theorem convexOrderMinimum_of_theoremA (hA : TheoremA) : ConvexOrderMinimum := by
  intro n hn Q hQ hG
  obtain ⟨law, hlaw, hw⟩ := hA n hn Q hQ hG
  let : IsProbabilityMeasure law := hlaw.1
  have hleast : leastSumLaw Q law := by
    refine ⟨hlaw, ?_⟩
    intro other hother
    let : IsProbabilityMeasure other := hother.1
    have : IsProbabilityMeasure (sumLaw law) := by unfold sumLaw; infer_instance
    have : IsProbabilityMeasure (sumLaw other) := by unfold sumLaw; infer_instance
    apply convexOrderLE_of_stopLoss_le (integrable_sumLaw hQ hlaw) (integrable_sumLaw hQ hother)
    · rw [integral_sumLaw hQ hlaw, integral_sumLaw hQ hother]
    · intro K
      obtain ⟨_, _, _, _, hmin⟩ := hw K
      simpa only [sumLaw, stopLoss_sum] using hmin other hother
  refine ⟨law, hleast, ?_, fun _ h => least_sumLaw_unique hQ hleast h⟩
  intro K
  obtain ⟨p, hp, he, hm, _⟩ := hw K
  exact ⟨p, hp, he, hm⟩

/-- Lemma C supplies the existence step in the convex-order minimum theorem. -/
theorem convexOrderMinimum_of_lemmaC (hC : LemmaC) : ConvexOrderMinimum :=
  convexOrderMinimum_of_theoremA (theoremA_of_lemmaC hC)


theorem attainedCallProfile_call_eq {Q : Family n} {law : Measure (Vec n)}
    (h : attainedCallProfile Q law) (K : ℝ) : call law K = callProfile Q K := by
  obtain ⟨p, hp, he, hmax⟩ := h K
  have hGreatest : IsGreatest (cutObjective Q K '' {p | feasible p}) (cutObjective Q K p) :=
    ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax q hq⟩
  exact he.trans hGreatest.csSup_eq.symm

theorem cdf_sumLaw_eq_profile_deriv {Q : Family n} (hQ : rankInput Q)
    {law : Measure (Vec n)} (hl : couples Q law) (hp : attainedCallProfile Q law) (K : ℝ) :
    ProbabilityTheory.cdf (sumLaw law) K =
      1 + derivWithin (callProfile Q) (Ioi K) K := by
  let : IsProbabilityMeasure law := hl.1
  have : IsProbabilityMeasure (sumLaw law) := by unfold sumLaw; infer_instance
  have he : stopLoss (sumLaw law) = callProfile Q :=
    funext fun k => (stopLoss_sum law k).trans (attainedCallProfile_call_eq hp k)
  rw [← he]
  exact cdf_eq_one_add_stopLoss_deriv _ (integrable_sumLaw hQ hl) K

theorem couples_quantile_iff (marginals : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (marginals i)] (law : Measure (Vec n)) :
    couples (fun i => quantile (marginals i)) law ↔ couplesMarginals marginals law := by
  unfold couples couplesMarginals
  simp only [map_quantile_uniform01]

/-- The convex-order minimum, its attained call profile, and its unique sum law. -/
theorem convexOrderMinimum : ConvexOrderMinimum :=
  convexOrderMinimum_of_lemmaC lemmaC

/-- The convex-order minimum for prescribed integrable probability marginals. -/
theorem convexOrderMinimum_for_marginals (hn : 0 < n)
    (marginals : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (marginals i)]
    (hi : ∀ i, Integrable id (marginals i))
    (hG : scoreConvex (fun i => quantile (marginals i))) :
    ∃ law : Measure (Vec n), couplesMarginals marginals law ∧
      attainedCallProfile (fun i => quantile (marginals i)) law ∧
      (∀ other, couplesMarginals marginals other → ConvexOrderLE (sumLaw law) (sumLaw other)) ∧
      (∀ other, couplesMarginals marginals other →
        (∀ competitor, couplesMarginals marginals competitor →
          ConvexOrderLE (sumLaw other) (sumLaw competitor)) → sumLaw other = sumLaw law) := by
  obtain ⟨law, ⟨hl, hleast⟩, hp, hu⟩ :=
    convexOrderMinimum n hn _ (rankInput_quantile marginals hi) hG
  have hc := couples_quantile_iff marginals
  exact ⟨law, (hc law).mp hl, hp, fun other ho => hleast other ((hc other).mpr ho),
    fun other ho hother => hu other ⟨(hc other).mpr ho, fun competitor hh =>
      hother competitor ((hc competitor).mp hh)⟩⟩

/-- The basket-call theorem follows from the convex-order minimum. -/
theorem theoremA : TheoremA :=
  theoremA_of_convexOrderMinimum convexOrderMinimum

end Basket
