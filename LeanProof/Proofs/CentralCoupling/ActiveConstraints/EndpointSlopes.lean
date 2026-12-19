import LeanProof.Proofs.Gaussian.NormalDistribution

/-! One-sided supporting slopes for the score profiles at the central interval endpoints. -/

noncomputable section

open Filter Set
open scoped Topology

namespace Basket

theorem exists_rightSupportingSlope {z : ℝ → ℝ}
    (hmono : MonotoneOn z (Icc 0 1)) (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) z) :
    ∃ b ≥ 0, HasDerivWithinAt z b (Iio 1) 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, z x ≤ z 1 - b * (1 - x) := by
  let D := Ioo (0 : ℝ) 1
  let b := sInf (slope z 1 '' D)
  have hanti : AntitoneOn (slope z 1) (Ico (0 : ℝ) 1) :=
    (hconc.antitoneOn_slope_lt (by norm_num)).mono (fun _ hx => ⟨⟨hx.1, hx.2.le⟩, hx.2⟩)
  have hne : D.Nonempty := nonempty_Ioo.mpr zero_lt_one
  have hzero (y : ℝ) (hy : y ∈ slope z 1 '' D) : 0 ≤ y := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [slope_comm z, slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono (Ioo_subset_Icc_self hx) (by norm_num) hx.2.le))
      (sub_nonneg.mpr hx.2.le)
  have hbound : BddBelow (slope z 1 '' D) := ⟨0, hzero⟩
  have hnonneg : 0 ≤ b := le_csInf (hne.image _) hzero
  have hlim : Tendsto (slope z 1) (𝓝[<] (1 : ℝ)) (𝓝 b) :=
    (hanti.mono Ioo_subset_Ico_self).tendsto_nhdsWithin_Ioo_left hne hbound
  have hderiv : HasDerivWithinAt z b (Iio 1) 1 :=
    (hasDerivWithinAt_iff_tendsto_slope' (show (1 : ℝ) ∉ Iio 1 by simp)).2 hlim
  refine ⟨b, hnonneg, hderiv, fun x hx => ?_⟩
  rcases hx.2.eq_or_lt with rfl | hlt
  · simp
  · have hle : b ≤ slope z 1 x := by
      obtain ⟨y, hxy, hy⟩ := exists_between hlt
      exact (csInf_le hbound (mem_image_of_mem _ ⟨hx.1.trans_lt hxy, hy⟩)).trans
        (hanti ⟨hx.1, hlt⟩ ⟨hx.1.trans hxy.le, hy⟩ hxy.le)
    rw [slope_comm z, slope_def_field] at hle
    have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).1 hle
    linarith

theorem exists_leftSupportingSlope {z : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) z)
    (hbound : BddAbove (slope z 0 '' Ioo (0 : ℝ) 1)) (hpos : z 0 < z 1) :
    ∃ l > 0, HasDerivWithinAt z l (Ioi 0) 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, z x ≤ z 0 + l * x := by
  let l := sSup (slope z 0 '' Ioo (0 : ℝ) 1)
  have hanti : AntitoneOn (slope z 0) (Ioc (0 : ℝ) 1) :=
    (hconc.antitoneOn_slope_gt (by norm_num)).mono (fun _ hx => ⟨⟨hx.1.le, hx.2⟩, hx.1⟩)
  have hne : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.mpr zero_lt_one
  have hlim : Tendsto (slope z 0) (𝓝[>] (0 : ℝ)) (𝓝 l) :=
    (hanti.mono Ioo_subset_Ioc_self).tendsto_nhdsWithin_Ioo_right hne hbound
  have hderiv : HasDerivWithinAt z l (Ioi 0) 0 :=
    (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).2 hlim
  have hle (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : slope z 0 x ≤ l := by
    obtain ⟨y, hy, hyx⟩ := exists_between hx.1
    exact (hanti ⟨hy, hyx.le.trans hx.2⟩ hx hyx.le).trans
      (le_csSup hbound (mem_image_of_mem _ ⟨hy, hyx.trans_le hx.2⟩))
  have h₁ := hle 1 (by norm_num)
  rw [slope_def_field, sub_zero, div_one] at h₁
  refine ⟨l, (sub_pos.mpr hpos).trans_le h₁, hderiv, fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, mul_zero, add_zero]
  · have hle' := hle x ⟨h, hx.2⟩
    rw [slope_def_field, sub_zero] at hle'
    linarith [(div_le_iff₀ h).1 hle']

/-- An unbounded initial supporting slope diverges along the open side of zero. -/
theorem tendsto_unbounded_leftSlope {z : ℝ → ℝ} (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) z)
    (hunbounded : ¬ BddAbove (slope z 0 '' Ioo (0 : ℝ) 1)) :
    Tendsto (slope z 0) (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.2
  intro K
  have hanti : AntitoneOn (slope z 0) (Ioc (0 : ℝ) 1) :=
    (hconc.antitoneOn_slope_gt (by norm_num)).mono (fun _ hx => ⟨⟨hx.1.le, hx.2⟩, hx.1⟩)
  have hex : ∃ x ∈ Ioo (0 : ℝ) 1, K < slope z 0 x := by
    by_contra! h
    exact hunbounded ⟨K, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  obtain ⟨x, hx, hxK⟩ := hex
  have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 x := Ioo_mem_nhdsGT hx.1
  exact hnear.mono fun y hy => hxK.le.trans
    (hanti ⟨hy.1, hy.2.le.trans hx.2.le⟩ ⟨hx.1, hx.2.le⟩ hy.2.le)

end Basket
