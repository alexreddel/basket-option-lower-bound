import LeanProof.Proofs.CentralCoupling.Compactness.SmallDimensions

/-! Quantitative correction of the total mean by a common shift. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

/-- The total survival integral at a common vertical score shift. -/
def shiftedSurvivalMean (z : Family n) (h : ℝ) : ℝ :=
  ∑ i, ∫ x, Phi (-(z i x + h)) ∂uniform01

private theorem integrable_shiftedSurvival {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (h : ℝ) :
    Integrable (fun x => Phi (-(f x + h))) uniform01 :=
  (continuous_Phi.comp_continuousOn (hf.add continuousOn_const).neg).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

theorem continuous_shiftedSurvivalMean {z : Family n}
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1)) : Continuous (shiftedSurvivalMean z) := by
  unfold shiftedSurvivalMean
  apply continuous_finsetSum
  intro i _
  apply continuous_iff_continuousAt.mpr
  intro h
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun a => (integrable_shiftedSurvival (hz i) a).aestronglyMeasurable
  · exact Eventually.of_forall fun a => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Phi_pos _).le]
      exact (Phi_lt_one (-(z i x + a))).le
  · exact integrable_const _
  · exact Eventually.of_forall fun x => (continuous_Phi.comp
      ((continuous_const (y := z i x)).add continuous_id).neg).continuousAt

private theorem survival_shift_bounds {a b L U c C : ℝ} (hab : a ≤ b)
    (ha : L ≤ -b) (hb : -a ≤ U)
    (hDensity : ∀ x ∈ Icc L U, c ≤ phi x ∧ phi x ≤ C) :
    c * (b - a) ≤ Phi (-a) - Phi (-b) ∧ Phi (-a) - Phi (-b) ≤ C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hNeg : -b < -a := neg_lt_neg hlt
  obtain ⟨ξ, hξ, hSlope⟩ := exists_hasDerivAt_eq_slope Phi phi hNeg continuous_Phi.continuousOn
    (fun x _ => hasDerivAt_Phi x)
  have hDen : 0 < -a - (-b) := sub_pos.mpr hNeg
  have hSlope' : Phi (-a) - Phi (-b) = phi ξ * (b - a) := by
    rw [hSlope, ← show -a - (-b) = b - a by ring, div_mul_cancel₀ _ hDen.ne']
  have hBounds := hDensity ξ ⟨ha.trans hξ.1.le, hξ.2.le.trans hb⟩
  rw [hSlope']
  exact ⟨mul_le_mul_of_nonneg_right hBounds.1 (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_right hBounds.2 (sub_nonneg.mpr hab)⟩

private theorem phi_le_phi_zero (x : ℝ) : phi x ≤ phi 0 := by
  unfold phi
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg x]

theorem shiftedSurvivalMean_drop {z : Family n}
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1)) {L U c : ℝ}
    (hBounds : ∀ i x, x ∈ Icc (0 : ℝ) 1 → -(z i x) ∈ Icc (L + 1) (U - 1))
    (hDensity : ∀ x ∈ Icc L U, c ≤ phi x) {a b : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) (hab : a ≤ b) :
    (n : ℝ) * c * (b - a) ≤ shiftedSurvivalMean z a - shiftedSurvivalMean z b := by
  have hCoord (i : Fin n) : c * (b - a) ≤
      (∫ x, Phi (-(z i x + a)) ∂uniform01) - ∫ x, Phi (-(z i x + b)) ∂uniform01 := by
    rw [← integral_sub (integrable_shiftedSurvival (hz i) a) (integrable_shiftedSurvival (hz i) b)]
    have hAE : ∀ᵐ x ∂uniform01, c * (b - a) ≤ Phi (-(z i x + a)) - Phi (-(z i x + b)) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      have hX := hBounds i x (Ioo_subset_Icc_self hx)
      have hSlope := survival_shift_bounds (a := z i x + a) (b := z i x + b)
        (L := L) (U := U) (C := phi 0) (by linarith) (by linarith [hX.1, hb.2])
        (by linarith [hX.2, ha.1]) (fun y hy => ⟨hDensity y hy, phi_le_phi_zero y⟩)
      simpa only [add_sub_add_left_eq_sub] using hSlope.1
    have hInt := integral_mono_ae (integrable_const _) ((integrable_shiftedSurvival (hz i) a).sub
      (integrable_shiftedSurvival (hz i) b)) hAE
    simpa [uniform01, measureReal_def, Real.volume_Ioo] using hInt
  calc
    _ = ∑ _ : Fin n, c * (b - a) := by simp [mul_assoc]
    _ ≤ _ := by
      unfold shiftedSurvivalMean
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => hCoord i

/-- A small mean error can be corrected by a common shift no larger than the error
divided by the uniform lower slope of the total survival mean. -/
theorem exists_shiftedSurvivalMean_eq_one {z : Family n} (hn : 0 < n)
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1)) {L U c : ℝ} (hc : 0 < c)
    (hBounds : ∀ i x, x ∈ Icc (0 : ℝ) 1 → -(z i x) ∈ Icc (L + 1) (U - 1))
    (hDensity : ∀ x ∈ Icc L U, c ≤ phi x)
    (hErr : |shiftedSurvivalMean z 0 - 1| ≤ (n : ℝ) * c) :
    ∃ h, shiftedSurvivalMean z h = 1 ∧ |h| ≤ |shiftedSurvivalMean z 0 - 1| / ((n : ℝ) * c) := by
  have hSlope : 0 < (n : ℝ) * c := mul_pos (by exact_mod_cast hn) hc
  let δ := |shiftedSurvivalMean z 0 - 1| / ((n : ℝ) * c)
  have hδ0 : 0 ≤ δ := div_nonneg (abs_nonneg _) hSlope.le
  have hδ1 : δ ≤ 1 := (div_le_one hSlope).mpr hErr
  have hδn : -δ ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hδ1, by linarith⟩
  have hδp : δ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hδ1⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hLo := shiftedSurvivalMean_drop hz hBounds hDensity hδn h0 (neg_nonpos.mpr hδ0)
  have hHi := shiftedSurvivalMean_drop hz hBounds hDensity h0 hδp hδ0
  have hEq : (n : ℝ) * c * δ = |shiftedSurvivalMean z 0 - 1| :=
    mul_div_cancel₀ _ hSlope.ne'
  have hOne : (1 : ℝ) ∈ Icc (shiftedSurvivalMean z δ) (shiftedSurvivalMean z (-δ)) := by
    simp only [sub_zero, zero_sub, neg_neg, hEq] at hLo hHi
    exact ⟨by linarith [le_abs_self (shiftedSurvivalMean z 0 - 1)],
      by linarith [neg_abs_le (shiftedSurvivalMean z 0 - 1)]⟩
  obtain ⟨h, hh, hMean⟩ := intermediate_value_Icc' (by linarith : -δ ≤ δ)
    (continuous_shiftedSurvivalMean hz).continuousOn hOne
  exact ⟨h, hMean, abs_le.mpr hh⟩

/-- A common score shift has a uniform Lipschitz effect on each survival value. -/
theorem abs_survival_shift_sub_le (a h : ℝ) :
    |Phi (-(a + h)) - Phi (-a)| ≤ phi 0 * |h| := by
  rcases le_total 0 h with hh | hh
  · have hab : a ≤ a + h := by linarith
    have hBound := survival_shift_bounds (a := a) (b := a + h)
      (L := -(a + h)) (U := -a) (c := 0) (C := phi 0) hab le_rfl le_rfl
      (fun y _ => ⟨(phi_pos y).le, phi_le_phi_zero y⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr (strictMono_Phi.monotone (neg_le_neg hab))), abs_of_nonneg hh]
    linarith [hBound.2]
  · have hab : a + h ≤ a := by linarith
    have hBound := survival_shift_bounds (a := a + h) (b := a)
      (L := -a) (U := -(a + h)) (c := 0) (C := phi 0) hab le_rfl le_rfl
      (fun y _ => ⟨(phi_pos y).le, phi_le_phi_zero y⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr (strictMono_Phi.monotone (neg_le_neg hab))), abs_of_nonpos hh]
    linarith [hBound.2]

/-- On a bounded score interval the mean correction may use the Gaussian density at the
right endpoint of its one-unit enlargement as a positive lower slope. -/
theorem exists_shiftedSurvivalMean_eq_one_of_abs_le {z : Family n} (hn : 0 < n)
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1)) {B : ℝ} (_hB : 0 ≤ B)
    (hBounds : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |z i x| ≤ B)
    (hErr : |shiftedSurvivalMean z 0 - 1| ≤ (n : ℝ) * phi (B + 1)) :
    ∃ h, shiftedSurvivalMean z h = 1 ∧
      |h| ≤ |shiftedSurvivalMean z 0 - 1| / ((n : ℝ) * phi (B + 1)) := by
  apply exists_shiftedSurvivalMean_eq_one hn hz (L := -(B + 1)) (U := B + 1)
    (phi_pos _) _ _ hErr
  · intro i x hx
    have hAbs := abs_le.mp (hBounds i x hx)
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    unfold phi
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    have hSq : x ^ 2 ≤ (B + 1) ^ 2 := sq_le_sq' hx.1 hx.2
    nlinarith

end Basket
