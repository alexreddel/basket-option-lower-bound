import LeanProof.Proofs.Gaussian.NormalDistribution

/-! Gaussian addition on the domain where the sum of the input ranks is below one. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Basket

/-- The negative score divided by the density, as a function of rank. -/
def normalCurvature (u : ℝ) : ℝ := -Z u / phi (Z u)

private theorem gaussianTail_rescale {x : ℝ} (hx : 0 < x) :
    x * Phi (-x) / phi x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t - t ^ 2 / (2 * x ^ 2)) := by
  let f : ℝ → ℝ := fun t => x + t / x
  have himage : f '' Ioi 0 = Ioi x := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact lt_add_of_pos_right x (div_pos ht hx)
    · intro hy
      refine ⟨(y - x) * x, mul_pos (sub_pos.mpr hy) hx, ?_⟩
      dsimp [f]
      field_simp
      ring
  have hderiv (t : ℝ) : HasDerivAt f (1 / x) t :=
    ((hasDerivAt_id t).div_const x).const_add x
  have hinj : Function.Injective f := by
    intro t v h
    dsimp [f] at h
    exact (div_left_inj₀ hx.ne').1 (add_left_cancel h)
  have hs := integral_image_eq_integral_abs_deriv_smul (f := f) (s := Ioi 0) measurableSet_Ioi
    (fun t _ => (hderiv t).hasDerivWithinAt) hinj.injOn phi
  rw [himage] at hs
  have hp : Phi (-x) = ∫ t in Ioi x, phi t := by
    unfold Phi
    simpa only [phi_neg] using (integral_comp_neg_Ioi x phi).symm
  rw [hp, hs]
  simp only [abs_of_pos (div_pos one_pos hx), smul_eq_mul, integral_const_mul]
  rw [← mul_assoc, mul_one_div_cancel hx.ne', one_mul, div_eq_mul_inv, mul_comm, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← div_eq_inv_mul]
  unfold f phi
  have hd : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ hd, ← Real.exp_sub]
  congr 1
  field_simp
  ring

private theorem gaussianTail_integrable (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t - t ^ 2 / (2 * x ^ 2))) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
  · fun_prop
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t _ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

theorem strictMonoOn_gaussianTail :
    StrictMonoOn (fun x => x * Phi (-x) / phi x) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  change x * Phi (-x) / phi x < y * Phi (-y) / phi y
  rw [gaussianTail_rescale hx, gaussianTail_rescale hy]
  let f : ℝ → ℝ := fun t => Real.exp (-t - t ^ 2 / (2 * x ^ 2))
  let g : ℝ → ℝ := fun t => Real.exp (-t - t ^ 2 / (2 * y ^ 2))
  have hlt (t : ℝ) (ht : t ∈ Ioi 0) : f t < g t := by
    apply Real.exp_lt_exp.mpr
    have hden : 2 * x ^ 2 < 2 * y ^ 2 := by nlinarith [show 0 < x from hx]
    have h := div_lt_div_of_pos_left (pow_pos ht 2) (mul_pos (by norm_num : 0 < (2 : ℝ)) (pow_pos hx 2)) hden
    linarith
  have heq : Function.support (fun t => g t - f t) ∩ Ioi 0 = Ioi 0 := by
    refine inter_eq_right.mpr fun t ht => ?_
    exact sub_ne_zero.mpr (hlt t ht).ne'
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] fun t => g t - f t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (sub_pos.mpr (hlt t ht)).le
  have hpos := (integral_pos_iff_support_of_nonneg_ae hnonneg
    ((gaussianTail_integrable y).sub (gaussianTail_integrable x))).2
    (by
      have hmeas : Measurable (fun t => g t - f t) := by dsimp [f, g]; fun_prop
      have hsupport : MeasurableSet (Function.support (fun t => g t - f t)) :=
        hmeas (measurableSet_singleton 0).compl
      rw [Measure.restrict_apply hsupport, heq, Real.volume_Ioi]
      exact ENNReal.zero_lt_top)
  rwa [integral_sub (gaussianTail_integrable y) (gaussianTail_integrable x),
    sub_pos] at hpos

theorem normalCurvature_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    normalCurvature (1 - u) = -normalCurvature u := by
  unfold normalCurvature
  rw [Z_one_sub hu, phi_neg, neg_div]

theorem normalCurvature_half : normalCurvature (1 / 2) = 0 := by
  rw [normalCurvature, Z_half, neg_zero, zero_div]

private theorem normalCurvature_pos {u : ℝ} (hu : 0 < u) (hh : u < 1 / 2) :
    0 < normalCurvature u := by
  have h := strictMonoOn_Z (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu, by linarith⟩)
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) hh
  rw [Z_half] at h
  exact div_pos (neg_pos.mpr h) (phi_pos _)

private theorem normalCurvature_nonneg {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2) :
    0 ≤ normalCurvature u := by
  rcases hh.lt_or_eq with h | rfl
  · exact (normalCurvature_pos hu h).le
  · rw [normalCurvature_half]

theorem strictAntiOn_rank_mul_normalCurvature :
    StrictAntiOn (fun u => u * normalCurvature u) (Ioo (0 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hza := strictMonoOn_Z ha' hhalf ha.2
  have hzb := strictMonoOn_Z hb' hhalf hb.2
  rw [Z_half] at hza hzb
  have h := strictMonoOn_gaussianTail (show -Z b ∈ Ioi 0 from neg_pos.mpr hzb)
    (show -Z a ∈ Ioi 0 from neg_pos.mpr hza) (neg_lt_neg (strictMonoOn_Z ha' hb' hab))
  simp only [neg_neg, phi_neg, Phi_Z ha', Phi_Z hb'] at h
  change b * (-Z b / phi (Z b)) < a * (-Z a / phi (Z a))
  have eq (z : ℝ) : z * (-Z z / phi (Z z)) = -Z z * z / phi (Z z) := by ring
  rw [eq a, eq b]
  exact h

private theorem weighted_square_pos {a b k u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : k * (a + b) < a * b)
    (huv : u ≠ 0 ∨ v ≠ 0) : 0 < a * u ^ 2 + b * v ^ 2 - k * (u + v) ^ 2 := by
  by_cases hzero : u + v = 0
  · rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    rcases huv with hu | hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero hu)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hb (sq_pos_of_ne_zero hv))
  · have h : 0 < (a * b - k * (a + b)) * (u + v) ^ 2 :=
      mul_pos (sub_pos.mpr hk) (sq_pos_of_ne_zero hzero)
    have hid : (a + b) * (a * u ^ 2 + b * v ^ 2 - k * (u + v) ^ 2) =
        (a * u - b * v) ^ 2 + (a * b - k * (a + b)) * (u + v) ^ 2 := by ring
    apply pos_of_mul_pos_left _ (add_nonneg ha.le hb.le)
    rw [mul_comm, hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) h

private theorem normalCurvature_sum_pos_of_large {a b c u v w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a + b + c = 1) (hc : 1 / 2 < c)
    (hvel : u + v + w = 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < normalCurvature a * u ^ 2 + normalCurvature b * v ^ 2 +
      normalCurvature c * w ^ 2 := by
  have ha' : a ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ha, by linarith⟩
  have hb' : b ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hb, by linarith⟩
  have hab' : a + b ∈ Ioo (0 : ℝ) (1 / 2) := ⟨add_pos ha hb, by linarith⟩
  let A := normalCurvature a
  let B := normalCurvature b
  let K := normalCurvature (a + b)
  have hA : 0 < A := normalCurvature_pos ha ha'.2
  have hB : 0 < B := normalCurvature_pos hb hb'.2
  have hAa : (a + b) * K < a * A :=
    strictAntiOn_rank_mul_normalCurvature ha' hab' (lt_add_of_pos_right a hb)
  have hBb : (a + b) * K < b * B :=
    strictAntiOn_rank_mul_normalCurvature hb' hab' (lt_add_of_pos_left b ha)
  have hAB : K * (A + B) < A * B := by
    apply lt_of_mul_lt_mul_left (a := a + b) _ (add_nonneg ha.le hb.le)
    nlinarith only [mul_lt_mul_of_pos_right hAa hB, mul_lt_mul_of_pos_right hBb hA]
  have hc' : c = 1 - (a + b) := by linarith
  have hcK : normalCurvature c = -K := by
    rw [hc', normalCurvature_one_sub ⟨hab'.1, by linarith [hab'.2]⟩]
  have hw : w = -(u + v) := by linarith
  rw [hcK, hw, neg_sq, neg_mul, ← sub_eq_add_neg]
  exact weighted_square_pos hA hB hAB huv

theorem normalCurvature_sum_pos {a b c u v w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = 1)
    (hvel : u + v + w = 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < normalCurvature a * u ^ 2 + normalCurvature b * v ^ 2 +
      normalCurvature c * w ^ 2 := by
  by_cases h₁ : 1 / 2 < a
  · have hvw : v ≠ 0 ∨ w ≠ 0 := by
      by_contra! h
      have h₀ : u = 0 := by linarith [h.1, h.2]
      exact huv.elim (fun h => h h₀) (fun hn => hn h.1)
    have h := normalCurvature_sum_pos_of_large (u := v) (v := w) (w := u) hb hc (by linarith) h₁
      (by linarith) hvw
    linarith
  by_cases h₂ : 1 / 2 < b
  · have huw : u ≠ 0 ∨ w ≠ 0 := by
      by_contra! h
      have h₀ : v = 0 := by linarith [h.1, h.2]
      exact huv.elim (fun hn => hn h.1) (fun hn => hn h₀)
    have h := normalCurvature_sum_pos_of_large (u := u) (v := w) (w := v) ha hc (by linarith) h₂
      (by linarith) huw
    linarith
  by_cases h₃ : 1 / 2 < c
  · exact normalCurvature_sum_pos_of_large ha hb hs h₃ hvel huv
  · by_contra! h
    have hna := mul_nonneg (normalCurvature_nonneg ha (le_of_not_gt h₁)) (sq_nonneg u)
    have hnb := mul_nonneg (normalCurvature_nonneg hb (le_of_not_gt h₂)) (sq_nonneg v)
    have hnc := mul_nonneg (normalCurvature_nonneg hc (le_of_not_gt h₃)) (sq_nonneg w)
    have ez (x t : ℝ) (hx : 0 < x) (hzero : normalCurvature x * t ^ 2 = 0)
        (ht : t ≠ 0) : 1 / 2 ≤ x := by
      by_contra! hhalf
      have hp := mul_pos (normalCurvature_pos hx hhalf) (sq_pos_of_ne_zero ht)
      rw [hzero] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    by_cases hu : u = 0
    · have hv : v ≠ 0 := huv.resolve_left (not_not_intro hu)
      have hw : w ≠ 0 := by intro hw; apply hv; linarith
      linarith [ez b v hb (by linarith) hv, ez c w hc (by linarith) hw]
    · have hp := ez a u ha (by linarith) hu
      by_cases hv : v = 0
      · have hw : w ≠ 0 := by intro hw; apply hu; linarith
        linarith [ez c w hc (by linarith) hw]
      · linarith [ez b v hb (by linarith) hv]

theorem Phi_pair_lt_one_iff (x y : ℝ) :
    Phi x + Phi y < 1 ↔ x + y < 0 := by
  have h : Phi x + Phi y < 1 ↔ Phi x < Phi (-y) := by rw [Phi_neg]; constructor <;> intro h <;> linarith
  rw [h, strictMono_Phi.lt_iff_lt]
  constructor <;> intro h <;> linarith

private theorem gaussianLine_strictConvex (x y dx dy : ℝ) (hdir : dx ≠ 0 ∨ dy ≠ 0) :
    StrictConvexOn ℝ {t : ℝ | (x + t * dx) + (y + t * dy) < 0}
      (fun t => Z (Phi (x + t * dx) + Phi (y + t * dy))) := by
  let D : Set ℝ := {t | (x + t * dx) + (y + t * dy) < 0}
  let X : ℝ → ℝ := fun t => x + t * dx
  let Y : ℝ → ℝ := fun t => y + t * dy
  let P : ℝ → ℝ := fun t => Phi (X t) + Phi (Y t)
  let T : ℝ → ℝ := fun t => Z (P t)
  let v₁ : ℝ → ℝ := fun t => phi (X t) * dx
  let v₂ : ℝ → ℝ := fun t => phi (Y t) * dy
  let V : ℝ → ℝ := fun t => v₁ t + v₂ t
  let U : ℝ → ℝ := fun t => V t / phi (T t)
  have hD : Convex ℝ D := by
    intro s hs t ht a b ha hb hab
    change X s + Y s < 0 at hs
    change X t + Y t < 0 at ht
    change X (a * s + b * t) + Y (a * s + b * t) < 0
    have h : X (a * s + b * t) + Y (a * s + b * t) =
        a * (X s + Y s) + b * (X t + Y t) := by
      dsimp [X, Y]
      linear_combination -(x + y) * hab
    rw [h]
    rcases ha.eq_or_lt with rfl | ha
    · have hb' : b = 1 := by linarith
      simp [hb', ht]
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hs) (mul_nonpos_of_nonneg_of_nonpos hb ht.le)
  have hop : IsOpen D := isOpen_lt (by dsimp [X, Y]; fun_prop : Continuous (fun t => X t + Y t))
    continuous_const
  have hP (t : ℝ) (ht : t ∈ D) : P t ∈ Ioo (0 : ℝ) 1 :=
    ⟨add_pos (Phi_pos _) (Phi_pos _), (Phi_pair_lt_one_iff _ _).2 ht⟩
  have hX (t : ℝ) : HasDerivAt X dx t := by
    simpa [X] using (((hasDerivAt_id t).mul_const dx).const_add x)
  have hY (t : ℝ) : HasDerivAt Y dy t := by
    simpa [Y] using (((hasDerivAt_id t).mul_const dy).const_add y)
  have hT (t : ℝ) (ht : t ∈ D) : HasDerivAt T (U t) t := by
    have hp := ((hasDerivAt_Phi (X t)).comp t (hX t)).add
      ((hasDerivAt_Phi (Y t)).comp t (hY t))
    simpa [T, P, U, V, v₁, v₂, div_eq_mul_inv, mul_comm, Function.comp_def] using
      (hasDerivAt_Z (hP t ht)).comp t hp
  have hT₂ (t : ℝ) (ht : t ∈ D) :
      HasDerivAt U ((-X t * v₁ t ^ 2 / phi (X t) - Y t * v₂ t ^ 2 / phi (Y t) +
        T t * V t ^ 2 / phi (T t)) / phi (T t)) t := by
    have hv₁ := ((hasDerivAt_phi (X t)).comp t (hX t)).mul_const dx
    have hv₂ := ((hasDerivAt_phi (Y t)).comp t (hY t)).mul_const dy
    have hden := (hasDerivAt_phi (T t)).comp t (hT t ht)
    have h := (hv₁.add hv₂).div hden (phi_pos _).ne'
    convert h using 1
    · rfl
    · dsimp [U, V, v₁, v₂]
      field_simp [(phi_pos (X t)).ne', (phi_pos (Y t)).ne', (phi_pos (T t)).ne']
      ring
  have hpos (t : ℝ) (ht : t ∈ D) :
      0 < -X t * v₁ t ^ 2 / phi (X t) - Y t * v₂ t ^ 2 / phi (Y t) +
        T t * V t ^ 2 / phi (T t) := by
    let a := Phi (X t)
    let b := Phi (Y t)
    let c := 1 - P t
    have hc : 0 < c := sub_pos.mpr (hP t ht).2
    have hv : v₁ t ≠ 0 ∨ v₂ t ≠ 0 := hdir.imp
      (fun h => mul_ne_zero (phi_pos _).ne' h) (fun h => mul_ne_zero (phi_pos _).ne' h)
    have h := normalCurvature_sum_pos (a := a) (b := b) (c := c)
      (u := v₁ t) (v := v₂ t) (w := -V t) (Phi_pos _) (Phi_pos _) hc
      (by dsimp [a, b, c, P]; ring) (by dsimp [V]; ring) hv
    have hcurv : normalCurvature c = T t / phi (T t) := by
      rw [normalCurvature_one_sub (hP t ht)]
      simp only [normalCurvature, T, neg_div, neg_neg]
    rw [hcurv, neg_sq] at h
    simp only [a, b, normalCurvature, Z_Phi, div_eq_mul_inv] at h ⊢
    linarith only [h]
  apply strictConvexOn_of_deriv2_pos' hD
  · exact fun t ht => (hT t ht).continuousAt.continuousWithinAt
  · intro t ht
    have hmem : ∀ᶠ s in 𝓝 t, s ∈ D := hop.mem_nhds ht
    have he : deriv T =ᶠ[𝓝 t] U := hmem.mono fun s hs => (hT s hs).deriv
    change 0 < deriv (deriv T) t
    rw [Filter.EventuallyEq.deriv_eq he, (hT₂ t ht).deriv]
    exact div_pos (hpos t ht) (phi_pos _)

theorem gaussianAddition : GaussianAddition := by
  unfold GaussianAddition
  constructor
  · intro x hx y hy a b ha hb hab
    have hx' : x.1 + x.2 < 0 := hx
    have hy' : y.1 + y.2 < 0 := hy
    change (a * x.1 + b * y.1) + (a * x.2 + b * y.2) < 0
    rw [show (a * x.1 + b * y.1) + (a * x.2 + b * y.2) =
      a * (x.1 + x.2) + b * (y.1 + y.2) by ring]
    rcases ha.eq_or_lt with rfl | ha
    · have hb' : b = 1 := by linarith
      simp [hb', hy']
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hx')
        (mul_nonpos_of_nonneg_of_nonpos hb hy'.le)
  · intro x hx y hy hxy a b ha hb hab
    have hdir : y.1 - x.1 ≠ 0 ∨ y.2 - x.2 ≠ 0 := by
      by_contra! h
      exact hxy (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
    have hline := gaussianLine_strictConvex x.1 x.2 (y.1 - x.1) (y.2 - x.2) hdir
    have h₀ : (0 : ℝ) ∈ {t : ℝ | (x.1 + t * (y.1 - x.1)) + (x.2 + t * (y.2 - x.2)) < 0} := by
      simpa using hx
    have h₁ : (1 : ℝ) ∈ {t : ℝ | (x.1 + t * (y.1 - x.1)) + (x.2 + t * (y.2 - x.2)) < 0} := by
      change x.1 + 1 * (y.1 - x.1) + (x.2 + 1 * (y.2 - x.2)) < 0
      change y.1 + y.2 < 0 at hy
      linarith
    have h := hline.2 h₀ h₁ zero_ne_one ha hb hab
    simp [smul_eq_mul, add_sub_cancel] at h
    change Z (Phi (a * x.1 + b * y.1) + Phi (a * x.2 + b * y.2)) < _
    have hfirst : x.1 + b * (y.1 - x.1) = a * x.1 + b * y.1 := by
      linear_combination -x.1 * hab
    have hsecond : x.2 + b * (y.2 - x.2) = a * x.2 + b * y.2 := by
      linear_combination -x.2 * hab
    rwa [hfirst, hsecond] at h

end Basket
