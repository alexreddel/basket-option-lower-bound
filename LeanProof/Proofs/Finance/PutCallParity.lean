import LeanProof.Proofs.Ranks.LowerBound

/-! Put–call parity and finite convex combinations of call payoffs. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace Basket

variable {n : ℕ}

theorem integrable_holding {Q : Family n} (hQ : rankInput Q)
    {law : Measure (Vec n)} (hlaw : couples Q law) (i : Fin n) :
    Integrable (fun x : Vec n => x i) law := by
  have hm : Measurable (fun x : Vec n => x i) := measurable_pi_apply i
  change Integrable (id ∘ fun x : Vec n => x i) law
  refine (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).1 ?_
  rw [hlaw.2 i]
  exact (integrable_map_measure measurable_id.aestronglyMeasurable (hQ i).1.aemeasurable).2
    (hQ i).2.2

theorem integral_holding {Q : Family n} (hQ : rankInput Q)
    {law : Measure (Vec n)} (hlaw : couples Q law) (i : Fin n) :
    (∫ x, x i ∂law) = ∫ u, Q i u ∂uniform01 := by
  have hm : Measurable (fun x : Vec n => x i) := measurable_pi_apply i
  change (∫ x, id (x i) ∂law) = _
  rw [← integral_map hm.aemeasurable measurable_id.aestronglyMeasurable, hlaw.2 i,
    integral_map (hQ i).1.aemeasurable measurable_id.aestronglyMeasurable]
  rfl

theorem integral_total {Q : Family n} (hQ : rankInput Q)
    {law : Measure (Vec n)} (hlaw : couples Q law) :
    (∫ x, total x ∂law) = meanSum Q := by
  unfold total meanSum
  rw [integral_finsetSum _ (fun i _ => integrable_holding hQ hlaw i)]
  exact Finset.sum_congr rfl (fun i _ => integral_holding hQ hlaw i)

theorem put_call_parity {Q : Family n} (hQ : rankInput Q)
    {law : Measure (Vec n)} (hlaw : couples Q law) (K : ℝ) :
    put law K = call law K + K - meanSum Q := by
  let := hlaw.1
  have htot : Integrable total law :=
    integrable_finsetSum _ fun i _ => integrable_holding hQ hlaw i
  have hc : Integrable (fun x : Vec n => max (total x - K) 0) law :=
    (htot.sub (integrable_const K)).sup (integrable_const 0)
  have hput : (fun x : Vec n => max (K - total x) 0) =
      (fun x => max (total x - K) 0 + (K - total x)) := by
    funext x
    by_cases hx : K ≤ total x
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
      ring
    · have hx' := (le_of_not_ge hx)
      rw [max_eq_left (sub_nonneg.mpr hx'), max_eq_right (sub_nonpos.mpr hx')]
      ring
  have hlin : Integrable (fun x : Vec n => K - total x) law :=
    (integrable_const K).sub htot
  unfold put call
  rw [hput, integral_add hc hlin,
    integral_sub (integrable_const K) htot, integral_total hQ hlaw]
  simp [sub_eq_add_neg, add_assoc]

/-- A witness minimizing calls at all strikes also minimizes all puts. -/
theorem simultaneous_put_of_call {Q : Family n} (hQ : rankInput Q)
    (hs : simultaneous Q (cutObjective Q)) :
    ∃ law : Measure (Vec n), couples Q law ∧
      ∀ K : ℝ, ∃ p : Vec n, feasible p ∧
        put law K = cutObjective Q K p + K - meanSum Q ∧
        (∀ q : Vec n, feasible q → cutObjective Q K q ≤ cutObjective Q K p) ∧
        (∀ other : Measure (Vec n), couples Q other → put law K ≤ put other K) := by
  obtain ⟨law, hlaw, hexact⟩ := hs
  refine ⟨law, hlaw, fun K => ?_⟩
  obtain ⟨p, hp, heq, hmax, hmin⟩ := hexact K
  refine ⟨p, hp, ?_, hmax, ?_⟩
  · rw [put_call_parity hQ hlaw, heq]
  · intro other hother
    rw [put_call_parity hQ hlaw, put_call_parity hQ hother]
    linarith [hmin other hother]

/-- Price of an affine payoff plus a finite sum of calls. Nonnegative call
coefficients represent the upward slope jumps of a convex piecewise linear payoff. -/
def piecewiseLinearPrice {m : ℕ} (law : Measure (Vec n)) (a b : ℝ)
    (weight strike : Vec m) : ℝ :=
  ∫ x, a + b * total x + ∑ j, weight j * max (total x - strike j) 0 ∂law

theorem piecewiseLinearPrice_eq {m : ℕ} {Q : Family n} (hQ : rankInput Q)
    {law : Measure (Vec n)} (hlaw : couples Q law) (a b : ℝ) (weight strike : Vec m) :
    piecewiseLinearPrice law a b weight strike =
      a + b * meanSum Q + ∑ j, weight j * call law (strike j) := by
  let := hlaw.1
  have htot : Integrable total law :=
    integrable_finsetSum _ fun i _ => integrable_holding hQ hlaw i
  have hc (j : Fin m) : Integrable (fun x : Vec n => max (total x - strike j) 0) law :=
    (htot.sub (integrable_const (strike j))).sup (integrable_const 0)
  have hw (j : Fin m) : Integrable (fun x : Vec n => weight j * max (total x - strike j) 0) law :=
    (hc j).const_mul (weight j)
  have ha : Integrable (fun x : Vec n => a + b * total x) law :=
    (integrable_const a).add (htot.const_mul b)
  unfold piecewiseLinearPrice
  rw [integral_add ha (integrable_finsetSum _ fun j _ => hw j),
    integral_add (integrable_const a) (htot.const_mul b), integral_const_mul,
    integral_total hQ hlaw, integral_finsetSum _ (fun j _ => hw j)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, call]

theorem simultaneous_piecewiseLinear {Q : Family n} (hQ : rankInput Q)
    (hs : simultaneous Q (cutObjective Q)) :
    ∃ law : Measure (Vec n), couples Q law ∧
      ∀ (m : ℕ) (a b : ℝ) (weight strike : Vec m), (∀ j, 0 ≤ weight j) →
        ∀ other : Measure (Vec n), couples Q other →
          piecewiseLinearPrice law a b weight strike ≤
            piecewiseLinearPrice other a b weight strike := by
  obtain ⟨law, hlaw, hexact⟩ := hs
  refine ⟨law, hlaw, ?_⟩
  intro m a b weight strike hw other hother
  rw [piecewiseLinearPrice_eq hQ hlaw, piecewiseLinearPrice_eq hQ hother]
  exact add_le_add_right (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ((hexact (strike j)).choose_spec.2.2.2 other hother) (hw j)) _

end Basket
