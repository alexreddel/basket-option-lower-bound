import LeanProof.Proofs.Duality.Functional
import LeanProof.Proofs.Attainment.Tails.OuterLaw

/-! Compact rank couplings let us minimise a payoff for each fixed strike even
when simultaneous attainment at all strikes need not hold. -/

noncomputable section
open scoped Classical
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

theorem exists_uniformRanks_lift {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    {law : Measure (Vec n)} (hlaw : couples Q law) :
    ∃ ν : ProbabilityMeasure (RankCube n), uniformRanks ν ∧ holdingsLaw Q ν = law := by
  obtain ⟨ranks, hr, he⟩ := exists_rankCouples_map hQ hlaw
  let : IsProbabilityMeasure ranks := hr.1
  have hmem : ∀ᵐ u ∂ranks, ∀ i, u i ∈ Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i => (ae_rankCoordinates hr i).mono fun _ hu => Ioo_subset_Icc_self hu
  let ν : ProbabilityMeasure (RankCube n) :=
    ⟨ranks.map clipRanks, (Measure.isProbabilityMeasure_map_iff
      continuous_clipRanks.measurable.aemeasurable).2 inferInstance⟩
  refine ⟨ν, fun i => (clipRanks_preserves_marginals ranks hmem i).trans (hr.2 i), ?_⟩
  change (ranks.map clipRanks).map (rankHoldings Q) = law
  rw [Measure.map_map (measurable_rankHoldings hQ) continuous_clipRanks.measurable]
  exact (Measure.map_congr (hmem.mono fun u hu => rankHoldings_clipRanks Q hu)).trans he

theorem uniformRanks_nonempty (n : ℕ) :
    {ν : ProbabilityMeasure (RankCube n) | uniformRanks ν}.Nonempty := by
  obtain ⟨ν, hν, _⟩ := exists_uniformRanks_lift (Q := fun _ u => u)
    (fun _ => measurable_id) (rankCouples_holdings (fun _ => measurable_id) (rankCouples_pi n))
  exact ⟨ν, hν⟩

def rankPutPrice (Q : Family n) (K : ℝ) (ν : ProbabilityMeasure (RankCube n)) : ℝ :=
  ∫ u, max (K - total (rankHoldings Q u)) 0 ∂(ν : Measure (RankCube n))

theorem rankPutPrice_neg (Q : Family n) (K : ℝ) (ν : ProbabilityMeasure (RankCube n)) :
    rankPutPrice Q K ν = rankPrice (fun i u => -Q i u) (-K) ν := by
  unfold rankPutPrice rankPrice rankPayoff total rankHoldings
  simp only [Finset.sum_neg_distrib]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by congr 1; ring

theorem put_holdingsLaw {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    (ν : ProbabilityMeasure (RankCube n)) (K : ℝ) :
    put (holdingsLaw Q ν) K = rankPutPrice Q K ν := by
  have hp : Continuous (fun x : Vec n => max (K - total x) 0) :=
    (continuous_const.sub continuous_total).max continuous_const
  exact integral_map (measurable_rankHoldings hQ).aemeasurable
    hp.measurable.aestronglyMeasurable

theorem abs_rankPutPrice_sub_le {Q R : Family n} {ν : ProbabilityMeasure (RankCube n)}
    (hν : uniformRanks ν) (hQ : ∀ i, Measurable (Q i)) (hQi : ∀ i, Integrable (Q i) uniform01)
    (hR : ∀ i, Measurable (R i)) (hRi : ∀ i, Integrable (R i) uniform01) (K : ℝ) :
    |rankPutPrice Q K ν - rankPutPrice R K ν| ≤ l1Distance Q R := by
  rw [rankPutPrice_neg, rankPutPrice_neg]
  have h := abs_rankPrice_sub_le (Q := fun i u => -Q i u)
    (R := fun i u => -R i u) hν (fun i => (hQ i).neg) (fun i => (hR i).neg)
    (fun i => (hQi i).neg) (fun i => (hRi i).neg) (-K)
  simpa only [l1Distance, Pi.neg_apply, neg_sub_neg, abs_sub_comm] using h

theorem continuousOn_rankPutPrice {Q : Family n}
    (hQ : ∀ i, Measurable (Q i)) (hQi : ∀ i, Integrable (Q i) uniform01) (K : ℝ) :
    ContinuousOn (rankPutPrice Q K) {ν : ProbabilityMeasure (RankCube n) | uniformRanks ν} := by
  have he : rankPutPrice Q K = rankPrice (fun i u => -Q i u) (-K) :=
    funext fun ν => rankPutPrice_neg Q K ν
  rw [he, continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro ν
  let s := {ν : ProbabilityMeasure (RankCube n) | uniformRanks ν}
  have ht : Tendsto (fun a : s => a.val) (𝓝 ν) (𝓝 ν.val) :=
    continuous_subtype_val.continuousAt
  exact tendsto_rankPrice (Q := fun i u => -Q i u) ht (fun a => a.property) ν.property
    (fun i => (hQ i).neg) (fun i => (hQi i).neg) (-K)


theorem exists_min_rankPutPrice {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    (hQi : ∀ i, Integrable (Q i) uniform01) (K : ℝ) :
    ∃ ν : ProbabilityMeasure (RankCube n), uniformRanks ν ∧
      ∀ other : ProbabilityMeasure (RankCube n), uniformRanks other →
        rankPutPrice Q K ν ≤ rankPutPrice Q K other := by
  obtain ⟨ν, hν, hmin⟩ := isClosed_uniformRanks.isCompact.exists_isMinOn
    (uniformRanks_nonempty n) (continuousOn_rankPutPrice hQ hQi K)
  exact ⟨ν, hν, fun other ho => hmin ho⟩

end Basket
