import LeanProof.Proofs.CentralCoupling.ActiveConstraints.Direction
import LeanProof.Proofs.CentralCoupling.ActiveConstraints.LevelSets

/-! Bounds for lengths along the two moving ends. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Basket

variable {n : ℕ}

private theorem survivalLength_nonneg (s : ℝ → ℝ) (v : ℝ) : 0 ≤ survivalLength s v := by
  unfold survivalLength
  exact ENNReal.toReal_nonneg

private theorem interval_length_le_survivalLength {s : ℝ → ℝ} {v x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hs : ∀ y ∈ Ioo 0 x, v < s y) :
    x ≤ survivalLength s v := by
  have hle : uniform01 (Ioo 0 x) ≤ uniform01 {y | v < s y} := measure_mono hs
  have hfinite : uniform01 {y | v < s y} ≠ ∞ := by
    apply ne_of_lt
    apply (measure_mono (subset_univ _)).trans_lt
    rw [uniform01, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have heq : uniform01 (Ioo 0 x) = ENNReal.ofReal x := by
    rw [uniform01, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hx.2), Real.volume_Ioo, sub_zero]
  rw [heq] at hle
  rw [survivalLength, measureReal_def]
  simpa only [ENNReal.toReal_ofReal hx.1] using ENNReal.toReal_mono hfinite hle

/-- The right supporting slope controls the length at a moving lower rank. -/
theorem survivalLength_upper_motion {z : ℝ → ℝ} {b c t : ℝ}
    (hb : 0 < b) (hc : c ≤ 1) (ht : 0 ≤ t)
    (hline : ∀ x ∈ Icc 0 1, z x ≤ z 1 - b * (1 - x)) :
    1 - (1 - c) * t ≤ survivalLength (fun x => Phi (-(z x)))
      (Phi (-(z 1) + t * (b * (1 - c)))) := by
  let x := 1 - (1 - c) * t
  by_cases h : x ≤ 0
  · exact h.trans (survivalLength_nonneg _ _)
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_ge h,
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr hc) ht)⟩
  apply interval_length_le_survivalLength hx
  intro y hy
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans hx.2⟩
  have hz := hline y hy'
  apply strictMono_Phi
  have hy'': y < 1 - (1 - c) * t := hy.2
  nlinarith [mul_pos hb (sub_pos.mpr hy'')]

/-- A strict gap below the moving upper threshold gives an interval of level-set
length strictly greater than the proposed boundary location. -/
theorem lt_survivalLength_of_score_gap {z : ℝ → ℝ} {x score : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hc : ContinuousOn z (Icc 0 1))
    (hm : MonotoneOn z (Icc 0 1)) (hgap : z x < score) :
    x < survivalLength (fun y => Phi (-(z y))) (Phi (-score)) := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hmem : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x 1 := Ioo_mem_nhdsGT hx.2
  have hwithin : 𝓝[>] x ≤ 𝓝[Icc (0 : ℝ) 1] x := by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.2
    exact hmem.mono fun y hy => ⟨hx.1.trans hy.1.le, hy.2.le⟩
  have hbelow : ∀ᶠ y in 𝓝[>] x, z y < score :=
    ((hc x hx').tendsto.mono_left hwithin).eventually_lt_const hgap
  obtain ⟨y, hy, hybelow⟩ := (hmem.and hbelow).exists
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1.le, hy.2.le⟩
  apply hy.1.trans_le
  apply interval_length_le_survivalLength hy'
  intro w hw
  apply strictMono_Phi
  exact neg_lt_neg ((hm ⟨hw.1.le, hw.2.le.trans hy'.2⟩ hy' hw.2.le).trans_lt hybelow)


/-- A moving coordinate supplies the upper-end contribution to the weighted length inequality. -/
theorem survivalLength_directionPath_upper {z : Family n} {c b : Vec n} (i : Fin n)
    (hci : c i ≤ 1) (hbi : 0 < b i)
    (hline : ∀ x ∈ Icc 0 1, z i x ≤ z i 1 - b i * (1 - x)) {t : ℝ} (ht : 0 ≤ t) :
    1 - (1 - c i) * t ≤ survivalLength (survival z i)
      (directionPath (endpoint z) (fun j => phi (z j 1) * b j * (1 - c j)) t i) := by
  have hz : Z (endpoint z i) = -(z i 1) := Z_Phi _
  have hφ := (phi_pos (z i 1)).ne'
  have hdiv : phi (z i 1) * b i * (1 - c i) / phi (z i 1) = b i * (1 - c i) := by
    field_simp
  rw [directionPath, hz, phi_neg, hdiv]
  exact survivalLength_upper_motion hbi hci ht hline

/-- A moving complementary Gaussian score forces strict gain at the lower-rank end. -/
theorem survivalLength_directionPath_lower {z : Family n} {u : Vec n} {j : Fin n}
    (hn : 3 ≤ n) (hc : ContinuousOn (z j) (Icc 0 1))
    (hm : MonotoneOn (z j) (Icc 0 1))
    (hactive : survival z j 0 + lowerRank (endpoint z) j = 1)
    (hu : ∀ i, 0 ≤ u i) {d c t : ℝ} (hd : 0 < d) (hcpos : 0 < c) (ht : 0 < t)
    (htotal : total (directionPath (endpoint z) u t) < 1)
    (hline : ∀ x ∈ Icc 0 1, z j x ≤ z j 0 + d * x)
    (hmoves : c * d * phi (z j 0) ≤ lowerRank u j) :
    t * c < survivalLength (survival z j)
      (1 - lowerRank (directionPath (endpoint z) u t) j) := by
  let p := endpoint z
  let q (s : ℝ) := lowerRank (directionPath p u s) j
  let g (s : ℝ) := Z (q s)
  have hp (i : Fin n) : p i ∈ Ioo (0 : ℝ) 1 := Phi_mem_Ioo _
  have hq0 : lowerRank p j = Phi (z j 0) := by
    change Phi (-(z j 0)) + lowerRank p j = 1 at hactive
    rw [Phi_neg] at hactive
    linarith
  have hzero : q 0 = Phi (z j 0) := by
    unfold q
    rw [directionPath_zero hp, hq0]
  have hg0 : g 0 = z j 0 := by
    change Z (q 0) = z j 0
    rw [hzero, Z_Phi]
  have hqt : q t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lowerRank_pos (by omega) (fun _ => Phi_pos _) _, ?_⟩
    exact (lowerRank_lt_upperRank htotal j).trans
      (sub_lt_self 1 (Phi_pos _))
  have hmoving : ∃ i ≠ j, u i ≠ 0 := by
    by_contra! hnz
    have hzero : lowerRank u j = 0 :=
      Finset.sum_eq_zero fun i hi => hnz i (Finset.ne_of_mem_erase hi)
    have hpos := mul_pos (mul_pos hcpos hd) (phi_pos (z j 0))
    linarith
  have hG : StrictConvexOn ℝ {s : ℝ | q s < 1} g :=
    strictConvexOn_directionLowerScore hn p u j hmoving
  have hq₀ : lowerRank p j ∈ Ioo (0 : ℝ) 1 := hq0 ▸ Phi_mem_Ioo _
  have hderiv : HasDerivAt g (lowerRank u j / phi (z j 0)) 0 := by
    have h := hasDerivAt_directionLowerScore_zero (u := u) hp j hq₀
    rwa [hq0, Z_Phi] at h
  have hsecant := hG.lt_slope_of_hasDerivAt
    (show 0 ∈ {s : ℝ | q s < 1} by rw [mem_ofPred_eq, hzero]; exact Phi_lt_one _)
    (show t ∈ {s : ℝ | q s < 1} from hqt.2) ht hderiv
  have hsecant' : lowerRank u j / phi (z j 0) < (g t - g 0) / t := by
    simpa only [slope_def_field, sub_zero] using hsecant
  have hta : z j 0 + d * (t * c) < g t := by
    have hcD : c * d ≤ lowerRank u j / phi (z j 0) :=
      (le_div_iff₀ (phi_pos _)).2 hmoves
    have hlt := (lt_div_iff₀ ht).1 (hcD.trans_lt hsecant')
    rw [hg0] at hlt
    linarith
  have hgt : g t < z j 1 := by
    have hpt := directionPath_mono p hu ht.le j
    rw [directionPath_zero hp] at hpt
    apply strictMono_Phi.lt_iff_lt.1
    have hcomp := (lowerRank_lt_upperRank htotal j).trans_le (sub_le_sub_left hpt 1)
    change q t < 1 - Phi (-(z j 1)) at hcomp
    rw [Phi_neg] at hcomp
    simpa only [g, Phi_Z hqt, sub_sub_cancel] using hcomp
  have htx : t * c < 1 := by
    by_contra! hnc
    have hline' := hline 1 (by norm_num)
    have hle := mul_le_mul_of_nonneg_left hnc hd.le
    linarith
  have htx' : t * c ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg ht.le hcpos.le, htx⟩
  have hzt : z j (t * c) < g t :=
    (hline _ ⟨htx'.1, htx'.2.le⟩).trans_lt hta
  have hr : Phi (-g t) = 1 - q t := by
    change Phi (-Z (q t)) = 1 - q t
    rw [Phi_neg, Phi_Z hqt]
  rw [← hr]
  exact lt_survivalLength_of_score_gap htx' hc hm hzt

end Basket
