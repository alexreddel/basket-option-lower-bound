import LeanProof.Proofs.Ranks.RankLaws
import LeanProof.Proofs.Ranks.UniformRanks

/-! Simultaneous attainment is closed under marginal L¹ approximation. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Basket

variable {n : ℕ}

/-- One law of uniform ranks has an equality witness at every strike. -/
def RankExact (Q : Family n) : Prop :=
  ∃ ν : ProbabilityMeasure (RankCube n), uniformRanks ν ∧
    ∀ K : ℝ, ∃ p : Vec n, feasible p ∧ rankPrice Q K ν = cutObjective Q K p

theorem simultaneous_of_rankExact {Q : Family n} (hQ : rankInput Q)
    (hLower : ∀ law : Measure (Vec n), couples Q law →
      ∀ (K : ℝ) (p : Vec n), feasible p → cutObjective Q K p ≤ call law K)
    (hExact : RankExact Q) : simultaneous Q (cutObjective Q) := by
  obtain ⟨ν, hν, hw⟩ := hExact
  have hCouple := couples_holdingsLaw (fun i => (hQ i).1) hν
  refine ⟨holdingsLaw Q ν, hCouple, fun K => ?_⟩
  obtain ⟨p, hp, he⟩ := hw K
  have hc := (call_holdingsLaw (fun i => (hQ i).1) ν K).trans he
  refine ⟨p, hp, hc, fun q hq => ?_, fun other ho => ?_⟩
  · exact (hLower _ hCouple K q hq).trans_eq hc
  · exact hc.le.trans (hLower _ ho K p hp)

theorem l1Distance_nonneg (Q R : Family n) : 0 ≤ l1Distance Q R :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

theorem abs_objective_sub_le {Q R : Family n}
    (hQ : ∀ i, Integrable (Q i) uniform01) (hR : ∀ i, Integrable (R i) uniform01)
    (K : ℝ) {p : Vec n} (hp : feasible p) :
    |cutObjective Q K p - cutObjective R K p| ≤ 2 * l1Distance Q R := by
  have hmean : |meanSum Q - meanSum R| ≤ l1Distance Q R := by
    unfold meanSum l1Distance
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← integral_sub (hQ i) (hR i)]
    exact abs_integral_le_integral_abs
  have hmiddle :
      |(∑ i, ∫ u in Ioo (total p - p i) (1 - p i), Q i u) -
        (∑ i, ∫ u in Ioo (total p - p i) (1 - p i), R i u)| ≤ l1Distance Q R := by
    unfold l1Distance
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨ha, _, hb⟩ := feasible_cut_bounds hp i
    have hsub := Ioo_subset_Ioo ha hb
    rw [← integral_sub ((hQ i).mono_measure (Measure.restrict_mono hsub le_rfl))
      ((hR i).mono_measure (Measure.restrict_mono hsub le_rfl))]
    refine abs_integral_le_integral_abs.trans ?_
    exact setIntegral_mono_set ((hQ i).sub (hR i)).abs
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)
  unfold cutObjective
  have he :
      meanSum Q - K * total p - (∑ i, ∫ u in Ioo (total p - p i) (1 - p i), Q i u) -
        (meanSum R - K * total p - (∑ i, ∫ u in Ioo (total p - p i) (1 - p i), R i u)) =
      (meanSum Q - meanSum R) -
        ((∑ i, ∫ u in Ioo (total p - p i) (1 - p i), Q i u) -
          (∑ i, ∫ u in Ioo (total p - p i) (1 - p i), R i u)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith)

/-- Passing to a weak subsequence before introducing the strike preserves
simultaneous attainment. The approximants need only converge in marginal L¹. -/
theorem rankExact_of_l1_approx {Q : Family n} {Qs : ℕ → Family n}
    (hQ : rankInput Q) (hQs : ∀ m, rankInput (Qs m))
    (hL1 : Tendsto (fun m => l1Distance (Qs m) Q) atTop (𝓝 0))
    (hLower : ∀ m (law : Measure (Vec n)), couples (Qs m) law →
      ∀ (K : ℝ) (p : Vec n), feasible p → cutObjective (Qs m) K p ≤ call law K)
    (hExact : ∀ m, RankExact (Qs m)) :
    RankExact Q := by
  choose νs hνs hw using hExact
  obtain ⟨ν, hν, f, hf, hlim⟩ := uniformRanks_subseq νs hνs
  refine ⟨ν, hν, fun K => ?_⟩
  obtain ⟨p, hp, hmax⟩ := objective_attains_max hQ K
  refine ⟨p, hp, ?_⟩
  have hPrice := tendsto_rankPrice hlim (fun m => hνs (f m)) hν
    (fun i => (hQ i).1) (fun i => (hQ i).2.2) K
  have hError : Tendsto (fun m => 3 * l1Distance (Qs (f m)) Q) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (hL1.comp hf.tendsto_atTop)
  have hdist m : |rankPrice Q K (νs (f m)) - cutObjective Q K p| ≤
      3 * l1Distance (Qs (f m)) Q := by
    let j := f m
    obtain ⟨q, hq, he⟩ := hw j K
    have h₁ := abs_rankPrice_sub_le (hνs j)
      (fun i => (hQs j i).1) (fun i => (hQ i).1)
      (fun i => (hQs j i).2.2) (fun i => (hQ i).2.2) K
    have h₂ := abs_objective_sub_le (fun i => (hQs j i).2.2) (fun i => (hQ i).2.2) K hq
    have h₃ := abs_objective_sub_le (fun i => (hQs j i).2.2) (fun i => (hQ i).2.2) K hp
    have h₄ := hLower j (holdingsLaw (Qs j) (νs j))
      (couples_holdingsLaw (fun i => (hQs j i).1) (hνs j)) K p hp
    rw [call_holdingsLaw (fun i => (hQs j i).1)] at h₄
    have h₅ := hmax q hq
    change |rankPrice Q K (νs j) - cutObjective Q K p| ≤ 3 * l1Distance (Qs j) Q
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith
  have hAbs :
      Tendsto (fun m => |rankPrice Q K (νs (f m)) - cutObjective Q K p|) atTop
        (𝓝 |rankPrice Q K ν - cutObjective Q K p|) :=
    (hPrice.sub_const _).abs
  exact sub_eq_zero.mp <| abs_eq_zero.mp <|
    le_antisymm (le_of_tendsto_of_tendsto' hAbs hError hdist) (abs_nonneg _)

end Basket
