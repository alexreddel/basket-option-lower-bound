import LeanProof.Proofs.CentralCoupling.Compactness.MarginalCompactness

/-! The right-continuous representative of a bounded concave score limit. -/

noncomputable section

open Filter Function Set
open scoped Topology

namespace Basket

private def scoreClamp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (Set.projIcc (0 : ℝ) 1 zero_le_one x)

private theorem scoreClamp_of_mem (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scoreClamp f x = f x := by
  simp [scoreClamp, projIcc_of_mem zero_le_one hx]

private theorem monotone_scoreClamp {f : ℝ → ℝ} (hm : MonotoneOn f (Icc (0 : ℝ) 1)) :
    Monotone (scoreClamp f) := by
  intro x y hxy
  exact hm (Set.projIcc (0 : ℝ) 1 zero_le_one x).prop
    (Set.projIcc (0 : ℝ) 1 zero_le_one y).prop (monotone_projIcc zero_le_one hxy)

/-- Replace the value at zero by its right limit. A bounded concave increasing score
keeps the same interior values and the same value at one. -/
theorem exists_continuous_score_of_monotone_concave {f : ℝ → ℝ}
    (hm : MonotoneOn f (Icc (0 : ℝ) 1)) (hc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) :
    ∃ g, ContinuousOn g (Icc (0 : ℝ) 1) ∧ MonotoneOn g (Icc (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) g ∧ (∀ x ∈ Ioc (0 : ℝ) 1, g x = f x) ∧ f 0 ≤ g 0 := by
  let g := rightLim (scoreClamp f)
  have hmC := monotone_scoreClamp hm
  have h0 : f 0 ≤ g 0 := by
    rw [← scoreClamp_of_mem f unitInterval.zero_mem]
    exact hmC.le_rightLim le_rfl
  have h1 : g 1 = f 1 := by
    have hr : Tendsto (scoreClamp f) (𝓝[>] (1 : ℝ)) (𝓝 (f 1)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      change f 1 = f (Set.projIcc (0 : ℝ) 1 zero_le_one x)
      simp only [projIcc_of_right_le zero_le_one (show 1 < x from hx).le, Subtype.coe_mk]
    exact tendsto_nhds_unique (hmC.tendsto_rightLim _) hr
  have hAway (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : g x = f x := by
    rcases hx.2.eq_or_lt with rfl | hlt
    · exact h1
    have hC := continuousOn_Ioc_of_monotone_concave hm hc x hx
    have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] x := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
      exact ⟨hx.1.trans hy.1, hy.2.le⟩
    have ht : Tendsto (scoreClamp f) (𝓝[>] x) (𝓝 (f x)) := by
      apply (hC.mono_of_mem_nhdsWithin hIoc).tendsto.congr'
      filter_upwards [hIoc] with y hy
      exact (scoreClamp_of_mem f ⟨hy.1.le, hy.2⟩).symm
    exact tendsto_nhds_unique (hmC.tendsto_rightLim _) ht
  have hgC : ContinuousOn g (Icc (0 : ℝ) 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · exact (continuousWithinAt_rightLim_Ici (hmC.tendsto_rightLim 0)).mono Icc_subset_Ici_self
    · have hxIoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx0, hx.2⟩
      have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] x := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hx0)] with y hy hpos
        exact ⟨hpos, hy.2⟩
      apply ((continuousOn_Ioc_of_monotone_concave hm hc x hxIoc).mono_of_mem_nhdsWithin hIoc).congr_of_eventuallyEq
      · filter_upwards [hIoc] with y hy using hAway y hy
      · exact hAway x hxIoc
  refine ⟨g, hgC, hmC.rightLim.monotoneOn _, ?_, hAway, h0⟩
  let T (t x : ℝ) := t + (1 - t) * x
  have hMap {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
      T t x ∈ Icc (0 : ℝ) 1 := by
    have hLo := mul_nonneg (sub_nonneg.mpr ht.2.le) hx.1
    have hHi := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2.le)
    exact ⟨add_nonneg ht.1.le hLo, by dsimp [T]; linarith⟩
  have hApprox (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun t => f (T t x)) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
    rcases hx.2.eq_or_lt with rfl | hlt
    · simp_rw [show ∀ t, T t 1 = 1 by intro t; unfold T; ring, h1]
      exact tendsto_const_nhds
    have hCont : Continuous fun t => T t x := by unfold T; fun_prop
    have hRaw : Tendsto (fun t => T t x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa [T] using (hCont.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    have hRight : Tendsto (fun t => T t x) (𝓝[>] (0 : ℝ)) (𝓝[>] x) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hRaw
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hmul := mul_pos (show 0 < t from ht) (sub_pos.mpr hlt)
      change x < T t x
      dsimp [T]
      linarith
    apply ((hmC.tendsto_rightLim x).comp hRight).congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact scoreClamp_of_mem f (hMap ht hx)
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  apply le_of_tendsto_of_tendsto (((hApprox x hx).const_mul a).add ((hApprox y hy).const_mul b))
    (hApprox _ hxy)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hh := hc.2 (hMap ht hx) (hMap ht hy) ha hb hab
  have hMv : T t (a • x + b • y) = a • T t x + b • T t y := by
    simp only [T, smul_eq_mul]
    linear_combination -t * hab
  rw [← hMv] at hh
  exact hh

end Basket
