import LeanProof.Proofs.CentralCoupling.ActiveConstraints.EndpointSlopes

/-! Survival changes under endpoint motion, including an infinite initial score slope. -/

noncomputable section

open Filter Set
open scoped Topology

namespace Basket

/-- Initial-survival loss per unit contraction time. -/
def initialSurvivalRate (z : ℝ → ℝ) (c t : ℝ) : ℝ :=
  (Phi (-(z 0)) - Phi (-(z (t * c)))) / t

/-- Terminal-survival gain per unit contraction time. -/
def terminalSurvivalRate (z : ℝ → ℝ) (c t : ℝ) : ℝ :=
  (Phi (-(z (1 - t * (1 - c)))) - Phi (-(z 1))) / t

theorem tendsto_initialSurvivalRate {z : ℝ → ℝ} {c l : ℝ} (hc : 0 < c)
    (h : HasDerivWithinAt z l (Ioi 0) 0) :
    Tendsto (initialSurvivalRate z c) (𝓝[>] (0 : ℝ)) (𝓝 (phi (z 0) * l * c)) := by
  have hinner : HasDerivWithinAt (fun t : ℝ => t * c) c (Ioi 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).hasDerivWithinAt (s := Ioi 0)
  have hz : HasDerivWithinAt (fun t => z (t * c)) (l * c) (Ioi 0) 0 := by
    have hmaps : MapsTo (fun t : ℝ => t * c) (Ioi 0) (Ioi 0) :=
      fun _ ht => mul_pos ht hc
    exact h.comp_of_eq 0 hinner hmaps (zero_mul c).symm
  have hPhi : HasDerivWithinAt (fun t => Phi (-(z (t * c)))) (phi (-(z 0)) * (-(l * c))) (Ioi 0) 0 :=
    (hasDerivAt_Phi (-(z 0))).comp_hasDerivWithinAt_of_eq 0 hz.neg (by simp)
  have hrate := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).1 hPhi
  have hneg := hrate.neg
  change Tendsto (fun t => (Phi (-(z 0)) - Phi (-(z (t * c)))) / t)
    (𝓝[>] 0) (𝓝 (phi (z 0) * l * c))
  simpa only [slope_fun_def_field, zero_mul, sub_zero, Pi.neg_apply,
    phi_neg, mul_neg, neg_neg, ← neg_div, neg_sub, mul_assoc] using hneg

theorem tendsto_terminalSurvivalRate {z : ℝ → ℝ} {c b : ℝ} (hc : c ≤ 1)
    (h : HasDerivWithinAt z b (Iio 1) 1) :
    Tendsto (terminalSurvivalRate z c) (𝓝[>] (0 : ℝ)) (𝓝 (phi (z 1) * b * (1 - c))) := by
  rcases hc.eq_or_lt with rfl | hlt
  · have he : terminalSurvivalRate z 1 = fun _ => 0 := by
      ext t
      simp [terminalSurvivalRate]
    simpa only [he, sub_self, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
  · have hinner : HasDerivWithinAt (fun t : ℝ => 1 - t * (1 - c)) (-(1 - c)) (Ioi 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (1 - c)).const_sub 1).hasDerivWithinAt (s := Ioi 0)
    have hz : HasDerivWithinAt (fun t => z (1 - t * (1 - c))) (b * (-(1 - c))) (Ioi 0) 0 := by
      have hmaps : MapsTo (fun t : ℝ => 1 - t * (1 - c)) (Ioi 0) (Iio 1) :=
        fun _ ht => sub_lt_self _ (mul_pos ht (sub_pos.mpr hlt))
      exact h.comp_of_eq 0 hinner hmaps (by simp)
    have hPhi : HasDerivWithinAt (fun t => Phi (-(z (1 - t * (1 - c)))))
        (phi (-(z 1)) * (-(b * (-(1 - c))))) (Ioi 0) 0 :=
      (hasDerivAt_Phi (-(z 1))).comp_hasDerivWithinAt_of_eq 0 hz.neg (by simp)
    have hrate := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).1 hPhi
    change Tendsto (fun t => (Phi (-(z (1 - t * (1 - c)))) - Phi (-(z 1))) / t)
      (𝓝[>] 0) (𝓝 (phi (z 1) * b * (1 - c)))
    simpa only [slope_fun_def_field, zero_mul, sub_zero,
      phi_neg, mul_neg, neg_neg, mul_assoc] using hrate

theorem tendsto_initialSurvivalRate_of_unbounded {z : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hm : MonotoneOn z (Icc 0 1)) (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) z)
    (hunbounded : ¬ BddAbove (slope z 0 '' Ioo (0 : ℝ) 1)) :
    Tendsto (initialSurvivalRate z c) (𝓝[>] (0 : ℝ)) atTop := by
  have hz01 := hm (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hz01) continuous_phi.continuousOn
  have hlower {y : ℝ} (hy : y ∈ Icc (z 0) (z 1)) : phi x * (y - z 0) ≤ Phi y - Phi (z 0) := by
    apply (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv continuous_Phi.continuousOn
      (fun v hv => (hasDerivAt_Phi v).differentiableAt.differentiableWithinAt) ?_
      _ ⟨le_rfl, hz01⟩ _ hy hy.1
    intro v hv
    rw [(hasDerivAt_Phi v).deriv]
    exact hmin (interior_subset hv)
  have hinner : Tendsto (fun t : ℝ => t * c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have ha : Continuous (fun t : ℝ => t * c) := continuous_id.mul continuous_const
      have hat : ContinuousWithinAt (fun t : ℝ => t * c) (Ioi 0) 0 :=
        ha.continuousAt.continuousWithinAt
      simpa only [ContinuousWithinAt, zero_mul] using hat
    · have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
      exact hmem.mono fun t ht => mul_pos ht hc
  have hSlope : Tendsto (fun t : ℝ => slope z 0 (t * c)) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_unbounded_leftSlope hconc hunbounded).comp hinner
  have hscaled := hSlope.const_mul_atTop (mul_pos (phi_pos x) hc)
  apply tendsto_atTop_mono' _ ?_ hscaled
  have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hIoo] with t ht
  have htc : t * c ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1.le hc.le, (mul_le_of_le_one_right ht.1.le hc₁).trans ht.2.le⟩
  have hzm : z (t * c) ∈ Icc (z 0) (z 1) :=
    ⟨hm (by norm_num) htc htc.1, hm htc (by norm_num) htc.2⟩
  have hineq := hlower hzm
  have ht₀ : 0 < t := ht.1
  change phi x * c * slope z 0 (t * c) ≤ initialSurvivalRate z c t
  rw [initialSurvivalRate, Phi_neg, Phi_neg, slope_def_field, sub_zero]
  rw [show 1 - Phi (z 0) - (1 - Phi (z (t * c))) = Phi (z (t * c)) - Phi (z 0) by ring]
  have heq : phi x * c * ((z (t * c) - z 0) / (t * c)) =
      phi x * (z (t * c) - z 0) / t := by field_simp [hc.ne', ht₀.ne']
  rw [heq]
  exact div_le_div_of_nonneg_right hineq ht₀.le

end Basket
