import LeanProof.Proofs.Attainment.CriticalCut.Average
import LeanProof.Proofs.Attainment.Tails.ScoreInterpolation

/-! The initial tail vector agrees with the interior middle cuts. -/

noncomputable section
open Filter Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

private theorem cutGap_derivative_sum (Q : Family n) (p d : Vec n) (a : ℝ) :
    (∑ j, (upperCut Q p j * (-d j) - lowerCut Q p j * lowerRank d j)) + a * total d =
      ∑ j, (a - tailLevel Q p j) * d j := by
  unfold lowerRank tailLevel total
  have hflip :
      (∑ j, lowerCut Q p j * ∑ i ∈ Finset.univ.erase j, d i) =
        ∑ i, (∑ j ∈ Finset.univ.erase i, lowerCut Q p j) * d i := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), mul_sub, sub_mul,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, hflip]
  simp only [Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, sub_mul, Finset.mul_sum,
    add_mul, Finset.sum_add_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem hasDerivAt_cutGap {Q : Family n} (hQ : rankInput Q)
    (hcont : ∀ i, ContinuousOn (Q i) (Ioo 0 1)) (hn : 2 ≤ n)
    {p : ℝ → Vec n} {t : ℝ} {d : Vec n}
    (hp : interiorCuts (p t)) (hd : ∀ i, HasDerivAt (fun u => p u i) (d i) t) (a : ℝ) :
    HasDerivAt (fun u => middleMass Q (p u) - a * (1 - total (p u)))
      (∑ j, (a - tailLevel Q (p t) j) * d j) t := by
  have hc : ContinuousAt p t := continuousAt_pi.2 fun i => (hd i).continuousAt
  have hmem : ∀ᶠ u in 𝓝 t, interiorCuts (p u) :=
    hc.eventually_mem ((isOpen_interiorCuts n).mem_nhds hp)
  have hl (i : Fin n) : HasDerivAt (fun u => lowerRank (p u) i) (lowerRank d i) t :=
    HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j _ => hd j
  have hP : HasDerivAt (fun u => total (p u)) (total d) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd j
  have hf (i : Fin n) :
      HasDerivAt (fun u => rankPrimitive Q i (1 - p u i) - rankPrimitive Q i (lowerRank (p u) i))
        (upperCut Q (p t) i * (-d i) - lowerCut Q (p t) i * lowerRank d i) t := by
    have hr := interiorCuts_rank_bounds hn hp i
    exact ((hasDerivAt_rankPrimitive hQ hcont i hr.2).comp t ((hd i).const_sub 1)).sub
      ((hasDerivAt_rankPrimitive hQ hcont i hr.1).comp t (hl i))
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hf i
  have hDiff := hSum.sub ((hP.const_sub 1).const_mul a)
  have hDiff' :
      HasDerivAt (fun u => (∑ i, (rankPrimitive Q i (1 - p u i) - rankPrimitive Q i (lowerRank (p u) i))) -
        a * (1 - total (p u))) (∑ j, (a - tailLevel Q (p t) j) * d j) t := by
    convert hDiff using 1
    simp only [mul_neg, sub_neg_eq_add]
    simpa only [mul_neg] using (cutGap_derivative_sum Q (p t) d a).symm
  apply hDiff'.congr_of_eventuallyEq
  filter_upwards [hmem] with u hu
  rw [middleMass_eq_primitive hQ (interiorCuts_feasible hu)]

private def scoreSlope (p q : Vec n) (t : ℝ) : Vec n := fun i =>
  phi ((1 - t) * Z (p i) + t * Z (q i)) * (Z (q i) - Z (p i))

set_option maxHeartbeats 400000 in
private theorem hasDerivAt_interpolateRanks (p q : Vec n) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun u => interpolateRanks p q u i) (scoreSlope p q t i) t := by
  have h := (((hasDerivAt_id t).const_sub 1).mul_const (Z (p i))).add
    ((hasDerivAt_id t).mul_const (Z (q i)))
  have he : (-(1 : ℝ)) * Z (p i) + (1 : ℝ) * Z (q i) = Z (q i) - Z (p i) := by ring
  rw [he] at h
  exact (hasDerivAt_Phi ((1 - t) * Z (p i) + t * Z (q i))).comp t h

private theorem scoreSlope_nonneg {top p q : Vec n} (htop : total top < 1)
    (hp : p ∈ tailBox top) (hq : q ∈ tailBox top)
    (hpq : p ≤ q) (t : ℝ) (i : Fin n) : 0 ≤ scoreSlope p q t i := by
  have hr {x : Vec n} (hx : x ∈ tailBox top) : x i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox hx htop i).1]⟩
  exact mul_nonneg (phi_pos _).le
    (sub_nonneg.mpr (strictMonoOn_Z.monotoneOn (hr hp) (hr hq) (hpq i)))

private theorem scoreSlope_pos {top p q : Vec n} (htop : total top < 1)
    (hp : p ∈ tailBox top) (hq : q ∈ tailBox top)
    (t : ℝ) (i : Fin n) (hpq : p i < q i) : 0 < scoreSlope p q t i := by
  have hr {x : Vec n} (hx : x ∈ tailBox top) : x i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox hx htop i).1]⟩
  exact mul_pos (phi_pos _) (sub_pos.mpr (strictMonoOn_Z (hr hp) (hr hq) hpq))

/-- At an interior global minimizer of the middle average, the critical-level sublevel set is a singleton. -/
theorem eq_critical_of_tailFeasible {Q : Family n} (hQ : rankInput Q)
    (hcont : ∀ i, ContinuousOn (Q i) (Ioo 0 1))
    (hstrict : ∀ i, StrictConvexOn ℝ univ (fun z => Q i (Phi z))) (hn : 3 ≤ n)
    {top : Vec n} (htop : interiorCuts top)
    (hmin : ∀ q, feasible q → total q < 1 → middleAverage Q top ≤ middleAverage Q q)
    (htopval : ∀ i, tailLevel Q top i = middleAverage Q top)
    {p : Vec n} (hp : p ∈ tailFeasible (tailLevel Q) top (middleAverage Q top)) : p = top := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, p i < top i := by
    by_contra! hnlt
    exact hne (le_antisymm hp.1.2 hnlt)
  let a := middleAverage Q top
  let r := interpolateRanks p top
  let f := fun t => middleMass Q (r t) - a * (1 - total (r t))
  have htbox : top ∈ tailBox top := ⟨htop.1, le_rfl⟩
  have hbox (t : ℝ) (ht : t ∈ Icc 0 1) : r t ∈ tailBox top :=
    interpolateRanks_mem_tailBox htop.2 hp.1 htbox ht
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) : interiorCuts (r t) :=
    ⟨(hbox t ht).1, (Finset.sum_le_sum (fun i _ => (hbox t ht).2 i)).trans_lt htop.2⟩
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt f (∑ j, (a - tailLevel Q (r t) j) * scoreSlope p top t j) t :=
    hasDerivAt_cutGap hQ hcont (by omega) (hb t ht) (hasDerivAt_interpolateRanks p top t) a
  have hmono : StrictMonoOn f (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [(hD t ht').deriv]
    have htlev (j : Fin n) : tailLevel Q (r t) j ≤ a := by
      have h := tailLevel_le_interpolateRanks (fun i => (hstrict i).convexOn)
        (fun i => (hQ i).2.1) (by omega) htop.2 hp.1 htbox ht' j
      rw [htopval] at h
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left (hp.2 j) (sub_nonneg.mpr ht.2.le)])
    have hti : tailLevel Q (r t) i < a := by
      have h := tailLevel_lt_interpolateRanks hstrict (fun i => (hQ i).2.1)
        hn htop.2 hp.1 htbox ht i hi.ne
      rw [htopval] at h
      exact h.trans_le (by nlinarith [mul_le_mul_of_nonneg_left (hp.2 i) (sub_nonneg.mpr ht.2.le)])
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hti) (scoreSlope_pos htop.2 hp.1 htbox t i hi))
      (Finset.single_le_sum (fun j _ => mul_nonneg (sub_nonneg.mpr (htlev j))
        (scoreSlope_nonneg htop.2 hp.1 htbox hp.1.2 t j)) (Finset.mem_univ i))
  have hr₁ : r 1 = top := by
    ext i
    have hti : top i ∈ Ioo (0 : ℝ) 1 :=
      ⟨htop.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox htbox htop.2 i).1]⟩
    simp [r, interpolateRanks, Phi_Z hti]
  have hzero : f 1 = 0 := by
    unfold f a
    rw [hr₁, middleAverage, div_mul_cancel₀ _ (sub_pos.mpr htop.2).ne', sub_self]
  have hnonneg : 0 ≤ f 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
    have h := hmin _ (interiorCuts_feasible (hb 0 h0)) (hb 0 h0).2
    exact sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr (hb 0 h0).2)).mp h)
  have hlt := hmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) zero_lt_one
  exact hlt.not_ge (by rw [hzero]; exact hnonneg)

/-- Objective certificate between ordered interior cuts. If the branch levels
at both endpoints are at most K+e, normal-score convexity bounds the
increase of the strike-K objective by e times the increase in total cut mass. -/
theorem objective_le_of_ordered_tailLevels {Q : Family n} (hQ : rankInput Q)
    (hconv : scoreConvex Q) (hn : 2 ≤ n)
    {p q : Vec n} (hp : interiorCuts p) (hq : interiorCuts q) (hpq : p ≤ q)
    {K e : ℝ} (hpLevel : ∀ i, tailLevel Q p i ≤ K+e)
    (hqLevel : ∀ i, tailLevel Q q i ≤ K+e) :
    cutObjective Q K q ≤ cutObjective Q K p + e * (total q - total p) := by
  have hcont (i : Fin n) : ContinuousOn (Q i) (Ioo 0 1) := by
    have hG : Continuous (fun z => Q i (Phi z)) :=
      continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ (hconv i))
    exact (hG.comp_continuousOn fun u hu => (continuousAt_Z hu).continuousWithinAt).congr
      fun u hu => congrArg (Q i) (Phi_Z hu).symm
  let r := interpolateRanks p q
  let F := fun t => middleMass Q (r t) - (K+e)*(1-total (r t))
  have hpbox : p ∈ tailBox q := ⟨hp.1, hpq⟩
  have hqbox : q ∈ tailBox q := ⟨hq.1, le_rfl⟩
  have hbox (t : ℝ) (ht : t ∈ Icc 0 1) : r t ∈ tailBox q :=
    interpolateRanks_mem_tailBox hq.2 hpbox hqbox ht
  have hi (t : ℝ) (ht : t ∈ Icc 0 1) : interiorCuts (r t) :=
    ⟨(hbox t ht).1, (Finset.sum_le_sum fun i _ => (hbox t ht).2 i).trans_lt hq.2⟩
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt F (∑ j, (K+e-tailLevel Q (r t) j)*scoreSlope p q t j) t :=
    hasDerivAt_cutGap hQ hcont (by omega) (hi t ht)
      (hasDerivAt_interpolateRanks p q t) (K+e)
  have hmon : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hD t ht').deriv]
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_
      (scoreSlope_nonneg hq.2 hpbox hqbox hpq t j)
    have hlevel := tailLevel_le_interpolateRanks hconv (fun i => (hQ i).2.1)
      hn hq.2 hpbox hqbox ht' j
    have hbound := add_le_add (mul_le_mul_of_nonneg_left (hpLevel j) (sub_nonneg.mpr ht'.2))
      (mul_le_mul_of_nonneg_left (hqLevel j) ht'.1)
    have h := hlevel.trans hbound
    linarith
  have hp01 (i : Fin n) : p i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hp.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox hpbox hq.2 i).1]⟩
  have hq01 (i : Fin n) : q i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hq.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox hqbox hq.2 i).1]⟩
  have h0 : r 0 = p := interpolateRanks_zero hp01 q
  have h1 : r 1 = q := by
    funext i
    simp [r, interpolateRanks, Phi_Z (hq01 i)]
  have h := hmon (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) zero_le_one
  dsimp only [F] at h
  rw [h0, h1] at h
  unfold middleMass at h
  simp_rw [lowerRank_eq_total_sub] at h
  unfold cutObjective
  nlinarith

end Basket
