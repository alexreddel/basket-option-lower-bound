import LeanProof.Proofs.Attainment.Approximation
import LeanProof.Proofs.Attainment.Cuts

/-! Equality when one exercise event selects the designated tails. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators

namespace Basket

variable {n : ℕ}

def rankTails (p : Vec n) (i : Fin n) : Set ℝ :=
  Ioo 0 (lowerRank p i) ∪ Ioo (1 - p i) 1

private theorem measurableSet_rankTails (p : Vec n) (i : Fin n) :
    MeasurableSet (rankTails p i) :=
  measurableSet_Ioo.union measurableSet_Ioo

private theorem rankTails_subset {p : Vec n} (hp : feasible p) (i : Fin n) :
    rankTails p i ⊆ Ioo (0 : ℝ) 1 := by
  obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
  rw [← lowerRank_eq_total_sub] at ha hab
  exact union_subset (Ioo_subset_Ioo le_rfl (hab.trans hb))
    (Ioo_subset_Ioo (ha.trans hab) le_rfl)

private theorem rankTails_disjoint {p : Vec n} (hp : feasible p) (i : Fin n) :
    Disjoint (Ioo (0 : ℝ) (lowerRank p i)) (Ioo (1 - p i) 1) := by
  have h : lowerRank p i ≤ 1 - p i := by
    rw [lowerRank_eq_total_sub]
    exact (feasible_cut_bounds hp i).2.1
  exact Set.disjoint_left.mpr fun _ hx hy => (hx.2.trans_le h).not_ge hy.1.le

theorem uniform01_rankTails {p : Vec n} (hp : feasible p) (i : Fin n) :
    (uniform01 (rankTails p i)).toReal = total p := by
  obtain ⟨ha, _, hb⟩ := feasible_cut_bounds hp i
  rw [← lowerRank_eq_total_sub] at ha
  rw [uniform01, Measure.restrict_apply (measurableSet_rankTails p i),
    inter_eq_left.mpr (rankTails_subset hp i), rankTails,
    measure_union (rankTails_disjoint hp i) measurableSet_Ioo, Real.volume_Ioo,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_add ha (sub_nonneg.mpr hb), lowerRank_eq_total_sub]
  rw [show total p - p i + (1 - (1 - p i)) = total p by ring]
  rw [lowerRank_eq_total_sub] at ha
  exact ENNReal.toReal_ofReal (by linarith [hp.1 i])

/-- A single event selects all marginal tails and has the exercise sign. -/
theorem rankPrice_eq_objective_of_exercise {Q : Family n} (hQ : rankInput Q)
    (hn : 0 < n) {ν : ProbabilityMeasure (RankCube n)} (hν : uniformRanks ν)
    (K : ℝ) {p : Vec n} (hp : feasible p) {A : Set (RankCube n)} (hA : MeasurableSet A)
    (hsign : ∀ᵐ u ∂(ν : Measure (RankCube n)),
      (u ∈ A → K ≤ total (rankHoldings Q u)) ∧ (u ∉ A → total (rankHoldings Q u) ≤ K))
    (hselect : ∀ i, ∀ᵐ u ∂(ν : Measure (RankCube n)), u ∈ A ↔ rankCoord i u ∈ rankTails p i) :
    rankPrice Q K ν = cutObjective Q K p := by
  let μ : Measure (RankCube n) := ν
  have hm : μ A = uniform01 (rankTails p ⟨0, hn⟩) := by
    let i : Fin n := ⟨0, hn⟩
    change μ A = uniform01 (rankTails p i)
    rw [← hν i, Measure.map_apply (continuous_rankCoord i).measurable (measurableSet_rankTails p i)]
    exact measure_congr (hselect i)
  have hcoord i : Integrable (fun u => Q i (rankCoord i u)) μ :=
    integrable_rankCoord hν i (hQ i).1 (hQ i).2.2
  have hs : Integrable (fun u => total (rankHoldings Q u)) μ :=
    integrable_finsetSum _ fun i _ => hcoord i
  have hi (i : Fin n) :
      (∫ u in A, Q i (rankCoord i u) ∂μ) =
        (∫ v in Ioo 0 (lowerRank p i), Q i v) + ∫ v in Ioo (1 - p i) 1, Q i v := by
    have hmT := measurableSet_rankTails p i
    have hMeas := (hQ i).1.indicator hmT
    have hEq : (∫ u in A, Q i (rankCoord i u) ∂μ) =
        ∫ v in rankTails p i, Q i v ∂uniform01 := by
      rw [← integral_indicator hA, ← integral_indicator hmT, ← hν i,
        integral_map (continuous_rankCoord i).measurable.aemeasurable hMeas.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hselect i] with u hu
      by_cases h : u ∈ A
      · simp [indicator, h, hu.mp h]
      · have hv : rankCoord i u ∉ rankTails p i := fun hv => h (hu.mpr hv)
        simp [indicator, h, hv]
    rw [hEq, uniform01, Measure.restrict_restrict hmT,
      inter_eq_left.mpr (rankTails_subset hp i), rankTails]
    exact setIntegral_union (rankTails_disjoint hp i) measurableSet_Ioo
      ((hQ i).2.2.mono_measure (Measure.restrict_mono
        ((subset_union_left : Ioo 0 (lowerRank p i) ⊆ rankTails p i).trans
          (rankTails_subset hp i)) le_rfl))
      ((hQ i).2.2.mono_measure (Measure.restrict_mono
        ((subset_union_right : Ioo (1 - p i) 1 ⊆ rankTails p i).trans
          (rankTails_subset hp i)) le_rfl))
  calc
    rankPrice Q K ν = ∫ u in A, total (rankHoldings Q u) - K ∂μ := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards [hsign] with u hu
      by_cases h : u ∈ A
      · simp [rankPayoff, h, max_eq_left (sub_nonneg.mpr (hu.1 h))]
      · simp [rankPayoff, h, max_eq_right (sub_nonpos.mpr (hu.2 h))]
    _ = (∑ i, ((∫ v in Ioo 0 (lowerRank p i), Q i v) +
        ∫ v in Ioo (1 - p i) 1, Q i v)) - K * total p := by
      rw [integral_sub hs.restrict (integrable_const K), setIntegral_const,
        Measure.real, hm, uniform01_rankTails hp, smul_eq_mul, mul_comm (total p)]
      unfold total rankHoldings
      rw [integral_finsetSum _ (fun i _ => (hcoord i).restrict)]
      simp_rw [hi]
    _ = cutObjective Q K p := by
      rw [objective_eq_tails hQ K hp]
      simp_rw [lowerRank_eq_total_sub]


theorem rankPrice_eq_mean_sub_of_ae_le {Q : Family n} (hQ : rankInput Q)
    {ν : ProbabilityMeasure (RankCube n)} (hν : uniformRanks ν) {K : ℝ}
    (hK : ∀ᵐ u ∂(ν : Measure (RankCube n)), K ≤ total (rankHoldings Q u)) :
    rankPrice Q K ν = meanSum Q - K := by
  let μ : Measure (RankCube n) := ν
  have hcoord i : Integrable (fun u => Q i (rankCoord i u)) μ :=
    integrable_rankCoord hν i (hQ i).1 (hQ i).2.2
  have hs : Integrable (fun u => total (rankHoldings Q u)) μ :=
    integrable_finsetSum _ fun i _ => hcoord i
  have he :
      (∫ u, rankPayoff Q K u ∂μ) = ∫ u, total (rankHoldings Q u) - K ∂μ :=
    integral_congr_ae (hK.mono fun _ hh => max_eq_left (sub_nonneg.mpr hh))
  unfold rankPrice
  rw [he, integral_sub hs (integrable_const K), integral_const]
  simp only [probReal_univ, one_smul]
  unfold total rankHoldings meanSum
  rw [integral_finsetSum _ (fun i _ => hcoord i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_map (continuous_rankCoord i).measurable.aemeasurable
    (hQ i).1.aestronglyMeasurable, hν i]

theorem exists_objective_eq_mean_sub (hn : 0 < n) (Q : Family n) (K : ℝ) :
    ∃ p : Vec n, feasible p ∧ cutObjective Q K p = meanSum Q - K := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let p : Vec n := fun j => if j = i then 1 else 0
  have hP : total p = 1 := by simp [total, p]
  have hp : feasible p := ⟨fun j => by dsimp [p]; split <;> norm_num, hP.le⟩
  exact ⟨p, hp, by simp [cutObjective, hP]⟩


private theorem restrict_middle_add_tails {top : Vec n} (h : feasible top) (i : Fin n) :
    (volume : Measure ℝ).restrict (Ioo (lowerRank top i) (1 - top i)) +
      volume.restrict (rankTails top i) = uniform01 := by
  obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds h i
  rw [← lowerRank_eq_total_sub] at ha hab
  have split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
      (volume : Measure ℝ).restrict (Ioo a b) + volume.restrict (Ioo b c) =
        volume.restrict (Ioo a c) := by
    simp only [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc hab hbc]
  rw [rankTails, Measure.restrict_union (rankTails_disjoint h i) measurableSet_Ioo,
    ← add_assoc, add_comm ((volume : Measure ℝ).restrict (Ioo (lowerRank top i) (1 - top i))),
    split ha hab, split (ha.trans hab) hb]
  rfl

/-- Combining the middle and outer masses gives a rank law exact at all strikes. -/
theorem rankExact_of_middle_outer {Q : Family n} (hQ : rankInput Q) (hn : 0 < n)
    {top : Vec n} (htop : feasible top) {t : ℝ} (mid outer : Measure (RankCube n))
    (hmargMid : ∀ i, mid.map (rankCoord i) = volume.restrict (Ioo (lowerRank top i) (1 - top i)))
    (hmargOuter : ∀ i, outer.map (rankCoord i) = volume.restrict (rankTails top i))
    (hsumMid : ∀ᵐ u ∂mid, total (rankHoldings Q u) = t)
    (hsumOuter : ∀ᵐ u ∂outer, t ≤ total (rankHoldings Q u))
    (hChoose : ∀ K, t ≤ K → ∃ p : Vec n, feasible p ∧ p ≤ top ∧
      ∀ i, ∀ᵐ u ∂outer, K < total (rankHoldings Q u) ↔ rankCoord i u ∈ rankTails p i) :
    RankExact Q := by
  let μ := mid + outer
  have hμ i : μ.map (rankCoord i) = uniform01 := by
    change (mid + outer).map (rankCoord i) = uniform01
    rw [Measure.map_add _ _ (continuous_rankCoord i).measurable, hmargMid i, hmargOuter i,
      restrict_middle_add_tails htop]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    let i : Fin n := ⟨0, hn⟩
    have hp := congrArg (fun m : Measure ℝ => m univ) (hμ i)
    rw [Measure.map_apply (continuous_rankCoord i).measurable MeasurableSet.univ,
      preimage_univ] at hp
    exact hp.trans (measure_univ (μ := uniform01))
  let ν : ProbabilityMeasure (RankCube n) := ⟨μ, hprob⟩
  have hν : uniformRanks ν := hμ
  refine ⟨ν, hν, fun K => ?_⟩
  by_cases hK : t ≤ K
  · obtain ⟨p, hp, hptop, hout⟩ := hChoose K hK
    let A := {u : RankCube n | K < total (rankHoldings Q u)}
    have hA : MeasurableSet A := measurableSet_lt measurable_const
      (continuous_total.measurable.comp (measurable_rankHoldings fun i => (hQ i).1))
    refine ⟨p, hp, rankPrice_eq_objective_of_exercise hQ hn hν K hp hA
      (Eventually.of_forall fun u => ⟨fun h => h.le, fun h => le_of_not_gt (show ¬ K < total (rankHoldings Q u) from h)⟩) (fun i => ?_)⟩
    change ∀ᵐ u ∂(mid + outer), u ∈ A ↔ rankCoord i u ∈ rankTails p i
    rw [ae_add_measure_iff]
    refine ⟨?_, hout i⟩
    have hmid : ∀ᵐ u ∂mid, rankCoord i u ∈ Ioo (lowerRank top i) (1 - top i) := by
      apply (ae_map_iff (continuous_rankCoord i).measurable.aemeasurable measurableSet_Ioo).mp
      rw [hmargMid i]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmid, hsumMid] with u hu hs
    have hnA : u ∉ A := by
      change ¬ K < total (rankHoldings Q u)
      rw [hs]
      exact not_lt.mpr hK
    have hnT : rankCoord i u ∉ rankTails p i := by
      intro h
      rcases h with h | h
      · exact ((lowerRank_mono hptop i).trans_lt hu.1).not_ge h.2.le
      · linarith [h.1, hu.2, hptop i]
    exact iff_of_false hnA hnT
  · obtain ⟨p, hp, he⟩ := exists_objective_eq_mean_sub hn Q K
    refine ⟨p, hp, (rankPrice_eq_mean_sub_of_ae_le hQ hν ?_).trans he.symm⟩
    change ∀ᵐ u ∂(mid + outer), K ≤ total (rankHoldings Q u)
    exact ae_add_measure_iff.mpr ⟨hsumMid.mono fun _ h => h ▸ le_of_not_ge hK,
      hsumOuter.mono fun _ h => (le_of_not_ge hK).trans h⟩

end Basket
