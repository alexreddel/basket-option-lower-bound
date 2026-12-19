import LeanProof.Proofs.Attainment.Tails.FeasibleCuts
import LeanProof.Proofs.Gaussian.FiniteAddition

/-! Convex interpolation of the branch levels in Gaussian score coordinates. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

/-- Coordinatewise Gaussian interpolation of two rank vectors. -/
def interpolateRanks (p q : Vec n) (t : ℝ) : Vec n :=
  fun i => Phi ((1 - t) * Z (p i) + t * Z (q i))

theorem interpolateRanks_mem_tailBox {top p q : Vec n} (htop : total top < 1)
    (hp : p ∈ tailBox top) (hq : q ∈ tailBox top) {t : ℝ} (ht : t ∈ Icc 0 1) :
    interpolateRanks p q t ∈ tailBox top := by
  refine ⟨fun i => Phi_pos _, fun i => ?_⟩
  have htop' : top ∈ tailBox top := ⟨fun i => (hp.1 i).trans_le (hp.2 i), le_rfl⟩
  have hr {x : Vec n} (hx : x ∈ tailBox top) (i : Fin n) : x i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox hx htop i).1]⟩
  have hpi := strictMonoOn_Z.monotoneOn (hr hp i) (hr htop' i) (hp.2 i)
  have hqi := strictMonoOn_Z.monotoneOn (hr hq i) (hr htop' i) (hq.2 i)
  conv_rhs => rw [← Phi_Z (hr htop' i)]
  apply strictMono_Phi.monotone
  change (1 - t) * Z (p i) + t * Z (q i) ≤ Z (top i)
  nlinarith [mul_le_mul_of_nonneg_left hpi (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hqi ht.1]

theorem continuous_interpolateRanks (p q : Vec n) : Continuous (interpolateRanks p q) := by
  apply continuous_pi fun i => ?_
  refine continuous_Phi.comp ?_
  change Continuous (fun t : ℝ => (1 - t) * Z (p i) + t * Z (q i))
  fun_prop

theorem interpolateRanks_zero {p : Vec n} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (q : Vec n) :
    interpolateRanks p q 0 = p := by
  ext i
  simp [interpolateRanks, Phi_Z (hp i)]

private theorem lowerRank_score_convex
    (hn : 2 ≤ n) {top p q : Vec n} (htop : total top < 1)
    (hp : p ∈ tailBox top) (hq : q ∈ tailBox top) {t : ℝ} (ht : t ∈ Icc 0 1) (j : Fin n) :
    Z (lowerRank (interpolateRanks p q t) j) ≤
      (1 - t) * Z (lowerRank p j) + t * Z (lowerRank q j) := by
  let A := Finset.univ.erase j
  let e := (Fintype.equivFin (↥A)).symm
  let v (r : Vec n) : Vec (Fintype.card (↥A)) := fun i => Z (r (e i))
  have hc : Fintype.card (↥A) = n - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  have hvec (r : Vec n) : (∑ i, r (e i)) = lowerRank r j := by
    have h := e.sum_comp (fun k => r k.1)
    rw [h]
    exact Finset.sum_attach _ _
  have hr {r : Vec n} (hr : r ∈ tailBox top) (i : Fin n) : r i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hr.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox hr htop i).1]⟩
  have hsum (r : Vec n) (hr' : r ∈ tailBox top) : (∑ i, Phi (v r i)) = lowerRank r j := by
    simp only [v, Phi_Z (hr hr' _)]
    exact hvec r
  have hdom (r : Vec n) (hr : r ∈ tailBox top) : v r ∈ gaussianDomain (Fintype.card (↥A)) := by
    change (∑ i, Phi (v r i)) < 1
    rw [hsum r hr]
    exact (lowerRank_mem_Ioo_of_tailBox (by omega) hr htop j).2
  have h := (gaussianAddition_convex _ (by omega)).2 (hdom p hp) (hdom q hq)
    (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
  have hright (r : Vec n) (hr : r ∈ tailBox top) : gaussianSum (v r) = Z (lowerRank r j) := by
    rw [gaussianSum, hsum r hr]
  have hleft : gaussianSum ((1 - t) • v p + t • v q) = Z (lowerRank (interpolateRanks p q t) j) := by
    rw [gaussianSum, ← hvec]
    rfl
  rwa [hleft, hright p hp, hright q hq] at h

theorem tailLevel_le_interpolateRanks {Q : Family n}
    (hconv : scoreConvex Q) (hmono : ∀ i, MonotoneOn (Q i) (Ioo 0 1))
    (hn : 2 ≤ n) {top p q : Vec n} (htop : total top < 1)
    (hp : p ∈ tailBox top) (hq : q ∈ tailBox top) {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin n) :
    tailLevel Q (interpolateRanks p q t) i ≤ (1 - t) * tailLevel Q p i + t * tailLevel Q q i := by
  let G (j : Fin n) (z : ℝ) := Q j (Phi z)
  have hGmono (j : Fin n) : Monotone (G j) :=
    fun x y h => hmono j (Phi_mem_Ioo x) (Phi_mem_Ioo y) (strictMono_Phi.monotone h)
  let r := interpolateRanks p q t
  have hbox : r ∈ tailBox top := interpolateRanks_mem_tailBox htop hp hq ht
  have hr {x : Vec n} (hx : x ∈ tailBox top) (i : Fin n) : x i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox hx htop i).1]⟩
  have hl (x : Vec n) (hx : x ∈ tailBox top) (j : Fin n) :
      lowerCut Q x j = G j (Z (lowerRank x j)) := by
    unfold lowerCut G
    rw [Phi_Z (lowerRank_mem_Ioo_of_tailBox (by omega) hx htop j)]
  have hlow (j : Fin n) :
      lowerCut Q r j ≤ (1 - t) * lowerCut Q p j + t * lowerCut Q q j := by
    rw [hl r hbox, hl p hp, hl q hq]
    refine (hGmono j (lowerRank_score_convex hn htop hp hq ht j)).trans ?_
    exact (hconv j).2 trivial trivial (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hu (x : Vec n) (hx : x ∈ tailBox top) :
      upperCut Q x i = G i (-Z (x i)) := by
    unfold upperCut G
    rw [Phi_neg, Phi_Z (hr hx i)]
  have hhigh : upperCut Q r i ≤ (1 - t) * upperCut Q p i + t * upperCut Q q i := by
    rw [hu r hbox, hu p hp, hu q hq]
    have he : -Z (r i) = (1 - t) * (-Z (p i)) + t * (-Z (q i)) := by
      simp [r, interpolateRanks]
      ring
    rw [he]
    exact (hconv i).2 trivial trivial (sub_nonneg.mpr ht.2) ht.1 (by ring)
  unfold tailLevel
  calc
    _ ≤ (1 - t) * upperCut Q p i + t * upperCut Q q i +
        ∑ j ∈ Finset.univ.erase i, ((1 - t) * lowerCut Q p j + t * lowerCut Q q j) :=
      add_le_add hhigh (Finset.sum_le_sum fun j _ => hlow j)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring


theorem tailLevel_lt_interpolateRanks {Q : Family n}
    (hstrict : ∀ i, StrictConvexOn ℝ univ (fun z => Q i (Phi z))) (hmono : ∀ i, MonotoneOn (Q i) (Ioo 0 1))
    (hn : 3 ≤ n) {top p q : Vec n} (htop : total top < 1)
    (hp : p ∈ tailBox top) (hq : q ∈ tailBox top) {t : ℝ} (ht : t ∈ Ioo 0 1) (i : Fin n) (hi : p i ≠ q i) :
    tailLevel Q (interpolateRanks p q t) i < (1 - t) * tailLevel Q p i + t * tailLevel Q q i := by
  have hconv : scoreConvex Q := fun j => (hstrict j).convexOn
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  let G (j : Fin n) (z : ℝ) := Q j (Phi z)
  have hGmono (j : Fin n) : Monotone (G j) :=
    fun x y h => hmono j (Phi_mem_Ioo x) (Phi_mem_Ioo y) (strictMono_Phi.monotone h)
  let r := interpolateRanks p q t
  have hbox : r ∈ tailBox top := interpolateRanks_mem_tailBox htop hp hq ht'
  have hr {x : Vec n} (hx : x ∈ tailBox top) (i : Fin n) : x i ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx.1 i, by linarith [(upperRank_mem_Ioo_of_tailBox hx htop i).1]⟩
  have hl (x : Vec n) (hx : x ∈ tailBox top) (j : Fin n) :
      lowerCut Q x j = G j (Z (lowerRank x j)) := by
    unfold lowerCut G
    rw [Phi_Z (lowerRank_mem_Ioo_of_tailBox (by omega) hx htop j)]
  have hlow (j : Fin n) :
      lowerCut Q r j ≤ (1 - t) * lowerCut Q p j + t * lowerCut Q q j := by
    rw [hl r hbox, hl p hp, hl q hq]
    refine (hGmono j (lowerRank_score_convex (by omega) htop hp hq ht' j)).trans ?_
    exact (hconv j).2 trivial trivial (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hu (x : Vec n) (hx : x ∈ tailBox top) :
      upperCut Q x i = G i (-Z (x i)) := by
    unfold upperCut G
    rw [Phi_neg, Phi_Z (hr hx i)]
  have hhigh : upperCut Q r i < (1 - t) * upperCut Q p i + t * upperCut Q q i := by
    rw [hu r hbox, hu p hp, hu q hq]
    have he : -Z (r i) = (1 - t) * (-Z (p i)) + t * (-Z (q i)) := by
      simp [r, interpolateRanks]
      ring
    rw [he]
    have hne : -Z (p i) ≠ -Z (q i) := by
      intro h
      exact hi (strictMonoOn_Z.injOn (hr hp i) (hr hq i) (neg_injective h))
    exact (hstrict i).2 trivial trivial hne (sub_pos.mpr ht.2) ht.1 (by ring)
  unfold tailLevel
  calc
    _ < (1 - t) * upperCut Q p i + t * upperCut Q q i +
        ∑ j ∈ Finset.univ.erase i, ((1 - t) * lowerCut Q p j + t * lowerCut Q q j) :=
      add_lt_add_of_lt_of_le hhigh (Finset.sum_le_sum fun j _ => hlow j)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

theorem continuousWithinAt_tail_left_of_scoreConvex {Q : Family n}
    (hconv : scoreConvex Q) (hmono : ∀ i, MonotoneOn (Q i) (Ioo 0 1))
    (hn : 3 ≤ n) {top : Vec n} (htop : total top < 1)
    {a : ℝ} (ha : top ∈ tailFeasible (tailLevel Q) top a)
    {p : ℝ → Vec n} (hp : ∀ s ∈ Ici a, IsLeast (tailFeasible (tailLevel Q) top s) (p s))
    {s : ℝ} (hs : a < s) : ContinuousWithinAt p (Iio s) s := by
  apply continuousWithinAt_tail_left hp hs
  intro i k hk
  have hps := (hp s hs.le).1
  have hpi (j : Fin n) : p s j ∈ Ioo (0 : ℝ) 1 :=
    ⟨hps.1.1 j, by linarith [(upperRank_mem_Ioo_of_tailBox hps.1 htop j).1]⟩
  have h₀ : interpolateRanks (p s) top 0 = p s := interpolateRanks_zero hpi top
  have hct : Continuous (fun t => interpolateRanks (p s) top t i) :=
    (continuous_apply i).comp (continuous_interpolateRanks (p s) top)
  have htend : Tendsto (fun t => interpolateRanks (p s) top t i) (𝓝[>] (0 : ℝ)) (𝓝 (p s i)) := by
    have ht : ContinuousWithinAt (fun t => interpolateRanks (p s) top t i)
        (Ioi 0) 0 := hct.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, h₀] using ht
  have htI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hti⟩ := (htI.and (htend.eventually_lt_const hk)).exists
  let u := (1 - t) * s + t * a
  have hsu : u ∈ Ico a s := by
    change a ≤ (1 - t) * s + t * a ∧ (1 - t) * s + t * a < s
    constructor
    · nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hs)]
    · nlinarith [mul_pos ht.1 (sub_pos.mpr hs)]
  refine ⟨u, hsu, interpolateRanks (p s) top t, ?_, hti⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  refine ⟨interpolateRanks_mem_tailBox htop hps.1 ha.1 ht', fun j => ?_⟩
  exact (tailLevel_le_interpolateRanks hconv hmono (by omega) htop hps.1 ha.1 ht' j).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hps.2 j) (sub_nonneg.mpr ht.2.le))
      (mul_le_mul_of_nonneg_left (ha.2 j) ht.1.le))

/-- The least-feasible curve is continuous, runs down to zero, and has tight branch levels. -/
theorem exists_continuous_tailCurve {Q : Family n} {top : Vec n} (hn : 3 ≤ n)
    (htotal : total top < 1)
    (hcont : ∀ i, ContinuousOn (Q i) (Ioo 0 1)) (hconv : scoreConvex Q)
    (hmono : ∀ i, MonotoneOn (Q i) (Ioo 0 1))
    (B : Vec n) (hB : ∀ i u, u ∈ Ioo 0 1 → B i ≤ Q i u)
    (hdiv : ∀ i (K : ℝ), ∃ δ > 0, ∀ u ∈ Ioo 0 δ, K < Q i (1 - u))
    {a : ℝ} (ha : top ∈ tailFeasible (tailLevel Q) top a) :
    ∃ p : ℝ → Vec n, (∀ s ∈ Ici a, IsLeast (tailFeasible (tailLevel Q) top s) (p s)) ∧
      ContinuousOn p (Ici a) ∧ Tendsto p atTop (𝓝 0) ∧
      (∀ s ∈ Ici a, ∀ i, tailLevel Q (p s) i = s) ∧
      (∀ i, StrictAntiOn (fun s => p s i) (Ici a)) := by
  classical
  have hcompact (s : ℝ) : IsCompact (tailFeasible (tailLevel Q) top s) :=
    isCompact_tailFeasible (by omega) htotal hcont B hB hdiv s
  have hcross := tailLevel_crossMonotone (by omega : 2 ≤ n) htotal hmono
  have hct := tailLevel_continuousOn (by omega : 2 ≤ n) htotal hcont
  have hex (s : ℝ) (hs : s ∈ Ici a) : ∃ p, IsLeast (tailFeasible (tailLevel Q) top s) p :=
    exists_isLeast_tailFeasible hcross (hcompact s) ⟨top, tailFeasible_mono _ _ hs ha⟩
  let p : ℝ → Vec n := fun s => if hs : s ∈ Ici a then (hex s hs).choose else top
  have hp (s : ℝ) (hs : s ∈ Ici a) : IsLeast (tailFeasible (tailLevel Q) top s) (p s) := by
    simp only [p, dite_eq_left hs]
    exact (hex s hs).choose_spec
  refine ⟨p, hp, ?_, tendsto_tail_atTop_zero ha.1.1 hp,
    fun s hs i => tailLevel_eq_of_isLeast hcross hct (hp s hs) i,
    fun i s hs u hu hsu => tail_strict_of_isLeast hcross hct (hp s hs) (hp u hu) hsu i⟩
  intro s hs
  have hright := continuousWithinAt_tail_right (fun s _ => hcompact s) hp hs
  rcases (show a ≤ s from hs).eq_or_lt with h | h
  · subst s
    exact continuousWithinAt_Ioi_iff_Ici.1 hright
  · have hleft := continuousWithinAt_tail_left_of_scoreConvex hconv hmono hn htotal ha hp h
    exact (continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hright⟩).continuousWithinAt

end Basket
