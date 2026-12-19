import LeanProof.Proofs.Attainment.Assembly
import LeanProof.Proofs.Attainment.Tails.Branches

/-! Move the outer rank mass to the compact rank cube. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators

namespace Basket

variable {n : ℕ}

def clipRanks (u : Vec n) : RankCube n :=
  fun i => projIcc 0 1 zero_le_one (u i)

theorem continuous_clipRanks : Continuous (@clipRanks n) :=
  continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)

theorem rankCoord_clipRanks {u : Vec n} {i : Fin n} (hu : u i ∈ Icc (0 : ℝ) 1) :
    rankCoord i (clipRanks u) = u i := by
  unfold rankCoord clipRanks
  rw [projIcc_of_mem _ hu]

theorem clipRanks_preserves_marginals (μ : Measure (Vec n))
    (hμ : ∀ᵐ u ∂μ, ∀ i, u i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    (μ.map clipRanks).map (rankCoord i) = μ.map (fun u : Vec n => u i) := by
  rw [Measure.map_map (continuous_rankCoord i).measurable continuous_clipRanks.measurable]
  exact Measure.map_congr (hμ.mono fun u hu => rankCoord_clipRanks (hu i))

theorem rankHoldings_clipRanks (Q : Family n) {u : Vec n}
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) : rankHoldings Q (clipRanks u) = holdings Q u :=
  funext fun i => congrArg (Q i) (rankCoord_clipRanks (hu i))

def outerCubeLaw (p : ℝ → Vec n) (a : ℝ) : Measure (RankCube n) :=
  (∑ i, tailBranchLaw p a i).map clipRanks

theorem outerCubeLaw_marginal {p : ℝ → Vec n} {a : ℝ} (h : TailRankCurve p a)
    (hn : 2 ≤ n) (ht : total (p a) < 1) (j : Fin n) :
    (outerCubeLaw p a).map (rankCoord j) = volume.restrict (rankTails (p a) j) := by
  classical
  have hsup : ∀ᵐ u ∂(∑ i, tailBranchLaw p a i), ∀ j, u j ∈ Icc (0 : ℝ) 1 := by
    rw [ae_finsetSum_measure_iff]
    exact fun i _ => (h.ae_tailBranchLaw_mem_Ioo hn ht i).mono fun _ hu j =>
      Ioo_subset_Icc_self (hu j)
  unfold outerCubeLaw
  rw [clipRanks_preserves_marginals _ hsup, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    Measure.map_add _ _ (measurable_pi_apply j), h.tailBranchLaw_lower hn j, h.tailBranchLaw_upper j]
  have hd : Disjoint (Ioo (0 : ℝ) (lowerRank (p a) j)) (Ioo (1 - p a j) 1) :=
    Set.disjoint_left.mpr fun _ hl hu =>
      (hl.2.trans (lowerRank_lt_upperRank ht j)).not_ge hu.1.le
  exact (Measure.restrict_union hd measurableSet_Ioo).symm

theorem outerCubeLaw_sum_ge {p : ℝ → Vec n} {a : ℝ} (h : TailRankCurve p a)
    {Q : Family n} (hQ : rankInput Q)
    (htight : ∀ s ∈ Ici a, ∀ i, tailLevel Q (p s) i = s)
    (hn : 2 ≤ n) (ht : total (p a) < 1) :
    ∀ᵐ u ∂outerCubeLaw p a, a ≤ total (rankHoldings Q u) := by
  have hm : Measurable (fun u => total (rankHoldings Q u)) :=
    continuous_total.measurable.comp (measurable_rankHoldings fun i => (hQ i).1)
  unfold outerCubeLaw
  rw [ae_map_iff continuous_clipRanks.measurable.aemeasurable (measurableSet_le measurable_const hm),
    ae_finsetSum_measure_iff]
  intro i _
  unfold tailBranchLaw
  apply (ae_map_iff (h.measurable_tailBranchRanks i).aemeasurable
    (measurableSet_le measurable_const (hm.comp continuous_clipRanks.measurable))).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  change a ≤ total (rankHoldings Q (clipRanks (tailBranchRanks p a i u)))
  rw [rankHoldings_clipRanks Q (fun j => Ioo_subset_Icc_self (h.tailBranchRanks_mem_Ioo hn ht i j hu))]
  change a ≤ ∑ j, Q j (tailBranchRanks p a i u j)
  rw [h.tailBranch_sum htight i hu]
  exact (h.tailBranchTime_mem i hu).le

theorem outerCubeLaw_exercise {p : ℝ → Vec n} {a : ℝ} (h : TailRankCurve p a)
    {Q : Family n} (hQ : rankInput Q)
    (htight : ∀ s ∈ Ici a, ∀ i, tailLevel Q (p s) i = s)
    (hn : 2 ≤ n) (ht : total (p a) < 1) {K : ℝ} (hK : a ≤ K) (j : Fin n) :
    ∀ᵐ u ∂outerCubeLaw p a, K < total (rankHoldings Q u) ↔ rankCoord j u ∈ rankTails (p K) j := by
  have hm : Measurable (fun u => total (rankHoldings Q u)) :=
    continuous_total.measurable.comp (measurable_rankHoldings fun i => (hQ i).1)
  have he : MeasurableSet {u : RankCube n | K < total (rankHoldings Q u) ↔
      rankCoord j u ∈ rankTails (p K) j} :=
    (measurableSet_lt measurable_const hm).iff
      (measurableSet_Ioo.union measurableSet_Ioo |>.preimage (continuous_rankCoord j).measurable)
  unfold outerCubeLaw
  rw [ae_map_iff continuous_clipRanks.measurable.aemeasurable he, ae_finsetSum_measure_iff]
  intro i _
  unfold tailBranchLaw
  apply (ae_map_iff (h.measurable_tailBranchRanks i).aemeasurable
    (he.preimage continuous_clipRanks.measurable)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hcube j := Ioo_subset_Icc_self (h.tailBranchRanks_mem_Ioo hn ht i j hu)
  rw [rankHoldings_clipRanks Q hcube, rankCoord_clipRanks (hcube j)]
  change K < (∑ k, Q k (tailBranchRanks p a i u k)) ↔ _
  rw [h.tailBranch_sum htight i hu]
  exact h.exercise_tailBranch_iff hn ht i j hu hK

end Basket
