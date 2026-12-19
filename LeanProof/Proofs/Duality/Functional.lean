import LeanProof.Definitions
import LeanProof.Proofs.Ranks.RankLaws
import LeanProof.Proofs.Finance.PutCallParity

/-! The functional maximisation for arbitrary signed holdings. The real variable
d is a lower bound on the hyperplane cost. This formulation also handles families
whose hyperplane infimum is minus infinity. -/

noncomputable section
open scoped Classical
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

theorem unitSlope_abs {a : ℝ → ℝ} (ha : unitSlope a) (x y : ℝ) :
    |a x - a y| ≤ |x - y| := by
  simpa [Real.dist_eq] using ha.2.2.dist_le_mul x y

theorem unitSlope_bound {a : ℝ → ℝ} (ha : unitSlope a) (x : ℝ) :
    |a x| ≤ |x| := by
  simpa [ha.1] using unitSlope_abs ha x 0

theorem unitSlope_integrable {a f : ℝ → ℝ} (ha : unitSlope a)
    (hf : Measurable f) (hi : Integrable f uniform01) :
    Integrable (fun u => a (f u)) uniform01 :=
  hi.mono (ha.2.2.continuous.measurable.comp hf).aestronglyMeasurable
    (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using unitSlope_bound ha (f u))

/-- The pointwise inequality behind the functional lower bound. -/
theorem functional_pointwise (hn : 0 < n) {K d : ℝ} {a : Family n}
    (ha : functionalFeasible K a d) (x : Vec n) :
    d - (∑ i, a i (x i)) ≤ max (K - total x) 0 := by
  let t := (K - total x) / (n : ℝ)
  let y : Vec n := fun i => x i + t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : total y = K := by
    simp only [total, y, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change (∑ i, x i) + (n : ℝ) * ((K - total x) / (n : ℝ)) = K
    unfold total
    field_simp
    <;> ring
  have hd := ha.2 y hsum
  by_cases hx : total x ≤ K
  · have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hn'.le
    have hi (i : Fin n) : a i (y i) ≤ a i (x i) + t := by
      have h := unitSlope_abs (ha.1 i) (y i) (x i)
      have he : y i - x i = t := by dsimp [y]; ring
      rw [he, abs_of_nonneg ht] at h
      linarith [le_abs_self (a i (y i) - a i (x i))]
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    have hnt : (n : ℝ) * t = K - total x := by dsimp [t]; field_simp
    rw [hnt] at h
    rw [max_eq_left (sub_nonneg.mpr hx)]
    linarith
  · have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hn'.le
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      (ha.1 i).2.1 (show y i ≤ x i by dsimp [y]; linarith))
    rw [max_eq_right (by linarith)]
    linarith

/-- The functional expression bounds every coupling, without a convexity assumption. -/
theorem functionalCallValue_le_call (hn : 0 < n) {Q : Family n} (hQ : rankInput Q)
    {law : Measure (Vec n)} (hlaw : couples Q law) {K d : ℝ} {a : Family n}
    (ha : functionalFeasible K a d) : functionalCallValue Q K a d ≤ call law K := by
  let := hlaw.1
  have hi (i : Fin n) : Integrable (fun x : Vec n => a i (x i)) law :=
    (integrable_holding hQ hlaw i).mono
      ((ha.1 i).2.2.continuous.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using unitSlope_bound (ha.1 i) (x i))
  have hp : Integrable (fun x : Vec n => max (K - total x) 0) law :=
    ((integrable_const K).sub (integrable_finsetSum _ fun i _ => integrable_holding hQ hlaw i)).sup
      (integrable_const 0)
  have hm (i : Fin n) : (∫ x, a i (x i) ∂law) = ∫ u, a i (Q i u) ∂uniform01 := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (ha.1 i).2.2.continuous.measurable.aestronglyMeasurable, hlaw.2 i,
      integral_map (hQ i).1.aemeasurable (ha.1 i).2.2.continuous.measurable.aestronglyMeasurable]
  have h := integral_mono ((integrable_const d).sub (integrable_finsetSum _ fun i _ => hi i))
    hp (functional_pointwise hn ha)
  change (∫ x : Vec n, d - ∑ i, a i (x i) ∂law) ≤
    (∫ x : Vec n, max (K - total x) 0 ∂law) at h
  rw [integral_sub (integrable_const d) (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hi i)] at h
  rw [show (∫ x, d ∂law) = d by simp] at h
  simp_rw [hm] at h
  change functionalPutValue Q a d ≤ put law K at h
  rw [put_call_parity hQ hlaw] at h
  unfold functionalCallValue
  linarith

/-- Expected values of the normalised functions vary at most by marginal L¹ distance. -/
theorem abs_functionalPutValue_sub_le {Q R a : Family n}
    (hQ : ∀ i, Measurable (Q i)) (hQi : ∀ i, Integrable (Q i) uniform01)
    (hR : ∀ i, Measurable (R i)) (hRi : ∀ i, Integrable (R i) uniform01)
    (ha : ∀ i, unitSlope (a i)) (d : ℝ) :
    |functionalPutValue Q a d - functionalPutValue R a d| ≤ l1Distance Q R := by
  unfold functionalPutValue l1Distance
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_sub (unitSlope_integrable (ha i) (hQ i) (hQi i))
    (unitSlope_integrable (ha i) (hR i) (hRi i))]
  exact abs_integral_le_integral_abs.trans
    (integral_mono ((unitSlope_integrable (ha i) (hQ i) (hQi i)).sub
      (unitSlope_integrable (ha i) (hR i) (hRi i))).abs
      ((hQi i).sub (hRi i)).abs fun u => unitSlope_abs (ha i) (Q i u) (R i u))

end Basket
