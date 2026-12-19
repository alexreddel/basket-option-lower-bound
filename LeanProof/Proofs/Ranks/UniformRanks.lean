import LeanProof.Definitions

/-! Uniform rank couplings and the feasible simplex. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Basket

theorem ae_rank_mem : ∀ᵐ u ∂uniform01, u ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

variable {n : ℕ}

/-- A probability law whose coordinates have uniform rank. -/
def rankCouples (ranks : Measure (Vec n)) : Prop :=
  IsProbabilityMeasure ranks ∧
    ∀ i : Fin n, Measure.map (fun u : Vec n => u i) ranks = uniform01

/-- Convert ranks into holdings by applying each marginal quantile. -/
def holdings (Q : Family n) (u : Vec n) : Vec n := fun i => Q i (u i)

theorem measurable_holdings {Q : Family n} (hQ : ∀ i, Measurable (Q i)) :
    Measurable (holdings Q) :=
  measurable_pi_iff.mpr fun i => (hQ i).comp (measurable_pi_apply i)

theorem rankCouples_holdings {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    {ranks : Measure (Vec n)} (hranks : rankCouples ranks) :
    couples Q (Measure.map (holdings Q) ranks) := by
  let := hranks.1
  refine ⟨⟨by rw [Measure.map_apply (measurable_holdings hQ) MeasurableSet.univ]; simp⟩, ?_⟩
  intro i
  rw [Measure.map_map (measurable_pi_apply i) (measurable_holdings hQ)]
  change Measure.map (Q i ∘ fun u : Vec n => u i) ranks = _
  rw [← Measure.map_map (hQ i) (measurable_pi_apply i), hranks.2 i]

theorem rankCouples_pi (n : ℕ) : rankCouples (Measure.pi fun _ : Fin n => uniform01) :=
  ⟨inferInstance, fun i => (measurePreserving_eval (fun _ : Fin n => uniform01) i).map_eq⟩

theorem ae_rankCoordinates {ranks : Measure (Vec n)} (h : rankCouples ranks) (i : Fin n) :
    ∀ᵐ u ∂ranks, u i ∈ Ioo (0 : ℝ) 1 := by
  apply (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioo).mp
  rw [h.2 i]
  exact ae_rank_mem

/-- Relative to a feasible vector, its lower and upper cuts belong to the unit
interval and the lower cut is at most the upper cut. -/
theorem feasible_cut_bounds {p : Vec n} (hp : feasible p) (i : Fin n) :
    0 ≤ total p - p i ∧ total p - p i ≤ 1 - p i ∧ 1 - p i ≤ 1 := by
  have hi : p i ≤ total p :=
    Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  exact ⟨sub_nonneg.mpr hi, sub_le_sub_right hp.2 _, by linarith [hp.1 i]⟩

theorem feasible_zero : feasible (0 : Vec n) := by simp [feasible, total]

theorem compact_feasible (n : ℕ) : IsCompact {p : Vec n | feasible p} := by
  have hclosed : IsClosed {p : Vec n | feasible p} := by
    have heq : {p : Vec n | feasible p} =
        (⋂ i : Fin n, {p : Vec n | 0 ≤ p i}) ∩ {p : Vec n | total p ≤ 1} := by
      ext p
      simp [feasible]
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by unfold total; fun_prop) continuous_const)
  refine (isCompact_univ_pi (s := fun _ : Fin n => Icc (0 : ℝ) 1)
    fun _ => isCompact_Icc).of_isClosed_subset hclosed ?_
  intro p hp i _
  exact ⟨hp.1 i, (Finset.single_le_sum (fun j _ => hp.1 j)
    (Finset.mem_univ i)).trans hp.2⟩

private theorem rankIntervalIntegrable {f : ℝ → ℝ} (hf : Integrable f uniform01)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 <|
    hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)

theorem objective_eq_tails {Q : Family n} (hQ : rankInput Q) (K : ℝ)
    {p : Vec n} (hp : feasible p) :
    cutObjective Q K p = (∑ i, ((∫ u in Ioo 0 (total p - p i), Q i u) +
      ∫ u in Ioo (1 - p i) 1, Q i u)) - K * total p := by
  unfold cutObjective meanSum
  have split (i : Fin n) :
      (∫ u, Q i u ∂uniform01) =
        (∫ u in Ioo 0 (total p - p i), Q i u) +
        (∫ u in Ioo (1 - p i) 1, Q i u) +
        (∫ u in Ioo (total p - p i) (1 - p i), Q i u) := by
    obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
    have hqa := rankIntervalIntegrable (hQ i).2.2 le_rfl ha ((hab.trans hb))
    have habint := rankIntervalIntegrable (hQ i).2.2 ha hab hb
    have hbint := rankIntervalIntegrable (hQ i).2.2 (ha.trans hab) hb le_rfl
    have h₁ := intervalIntegral.integral_add_adjacent_intervals hqa habint
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (hqa.trans habint) hbint
    simp only [intervalIntegral.integral_of_le, ha, hab, hb, ha.trans hab,
      show (0 : ℝ) ≤ 1 by norm_num, integral_Ioc_eq_integral_Ioo] at h₁ h₂
    change (∫ u in Ioo (0 : ℝ) 1, Q i u) = _
    linarith
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  ring

theorem continuousOn_objective {Q : Family n} (hQ : rankInput Q) (K : ℝ) :
    ContinuousOn (cutObjective Q K) {p : Vec n | feasible p} := by
  have hprimitive (i : Fin n) :
      ContinuousOn (fun b : ℝ => ∫ u in 0..b, Q i u) (Icc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval'
        (rankIntervalIntegrable (hQ i).2.2 le_rfl zero_le_one le_rfl) left_mem_uIcc)
  have htotal : Continuous (total : Vec n → ℝ) := by unfold total; fun_prop
  have hlower (i : Fin n) : ContinuousOn
      (fun p : Vec n => ∫ u in 0..(total p - p i), Q i u) {p | feasible p} :=
    (hprimitive i).comp (htotal.sub (continuous_apply i)).continuousOn (fun p hp => by
      obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
      exact ⟨ha, hab.trans hb⟩)
  have hupper (i : Fin n) : ContinuousOn
      (fun p : Vec n => ∫ u in 0..(1 - p i), Q i u) {p | feasible p} :=
    (hprimitive i).comp (continuous_const.sub (continuous_apply i)).continuousOn (fun p hp => by
      obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
      exact ⟨ha.trans hab, hb⟩)
  have hmiddle (i : Fin n) : ContinuousOn
      (fun p : Vec n => ∫ u in Ioo (total p - p i) (1 - p i), Q i u) {p | feasible p} := by
    apply ((hupper i).sub (hlower i)).congr
    intro p hp
    obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
    have h := intervalIntegral.integral_add_adjacent_intervals
      (rankIntervalIntegrable (hQ i).2.2 le_rfl ha (hab.trans hb))
      (rankIntervalIntegrable (hQ i).2.2 ha hab hb)
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at h
    change (∫ u in Ioo (total p - p i) (1 - p i), Q i u) =
      (∫ u in 0..(1 - p i), Q i u) - (∫ u in 0..(total p - p i), Q i u)
    linarith
  exact (continuousOn_const.sub (continuousOn_const.mul htotal.continuousOn)).sub
    (continuousOn_finsetSum _ fun i _ => hmiddle i)

theorem objective_attains_max {Q : Family n} (hQ : rankInput Q) (K : ℝ) :
    ∃ p : Vec n, feasible p ∧ ∀ q : Vec n, feasible q → cutObjective Q K q ≤ cutObjective Q K p :=
  (compact_feasible n).exists_isMaxOn ⟨0, feasible_zero⟩ (continuousOn_objective hQ K)

end Basket
