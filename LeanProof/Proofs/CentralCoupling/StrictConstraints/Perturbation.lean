import LeanProof.Proofs.Gaussian.NormalDistribution

/-! The second-order score perturbation at a strictly slack maximum. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace Basket

def survivalScore (u : ℝ) : ℝ := Phi (-u)

theorem contDiff_phi : ContDiff ℝ ∞ phi := by
  unfold phi
  fun_prop

theorem contDiff_Phi : ContDiff ℝ ∞ Phi := by
  rw [contDiff_infty_iff_deriv,
    show deriv Phi = phi from funext fun x => (hasDerivAt_Phi x).deriv]
  exact ⟨fun x => (hasDerivAt_Phi x).differentiableAt, contDiff_phi⟩

theorem contDiff_survivalScore : ContDiff ℝ ∞ survivalScore :=
  contDiff_Phi.comp contDiff_id.neg

theorem hasDerivAt_survivalScore (u : ℝ) :
    HasDerivAt survivalScore (-phi u) u := by
  have h := (hasDerivAt_Phi (-u)).comp u (hasDerivAt_neg u)
  change HasDerivAt survivalScore (phi (-u) * (-1)) u at h
  simpa only [phi_neg, mul_neg, mul_one] using h

theorem deriv_survivalScore : deriv survivalScore = fun u => -phi u :=
  funext fun u => (hasDerivAt_survivalScore u).deriv

theorem deriv2_survivalScore (u : ℝ) :
    iteratedDeriv 2 survivalScore u = u * phi u := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ,
    iteratedDeriv_one, deriv_survivalScore]
  simpa using (hasDerivAt_phi u).neg.deriv

def slackDirection (B ε u : ℝ) : ℝ := B * (1 - ε * u)

def slackEta (κ u : ℝ) : ℝ := (κ - survivalScore u) / phi u

def slackQuadratic (κ B ε u : ℝ) : ℝ :=
  u * slackDirection B ε u ^ 2 / 2 + slackEta κ u

def slackTransform (κ B ε t u : ℝ) : ℝ :=
  u + t * slackDirection B ε u + t ^ 2 * slackQuadratic κ B ε u

theorem contDiff_slackEta (κ : ℝ) : ContDiff ℝ ∞ (slackEta κ) := by
  exact (contDiff_const.sub contDiff_survivalScore).div contDiff_phi (fun _ => (phi_pos _).ne')

theorem contDiff_slackQuadratic (κ B ε : ℝ) : ContDiff ℝ ∞ (slackQuadratic κ B ε) := by
  unfold slackQuadratic slackDirection
  exact (show ContDiff ℝ ∞ (fun u : ℝ => u * (B * (1 - ε * u)) ^ 2 / 2) by fun_prop).add
    (contDiff_slackEta κ)

theorem slackTaylor_coefficient (κ B ε u : ℝ) :
    -phi u * slackQuadratic κ B ε u + u * phi u * slackDirection B ε u ^ 2 / 2 =
      survivalScore u - κ := by
  unfold slackQuadratic slackEta
  field_simp [(phi_pos u).ne']
  ring

/-- A uniform second-order Taylor formula on any compact score interval. -/
theorem exists_survivalScore_taylorBound (L U : ℝ) :
    ∃ C ≥ 0, ∀ u ∈ Icc L U, ∀ v ∈ Icc L U,
      |survivalScore v - (survivalScore u - phi u * (v - u) +
        u * phi u * (v - u) ^ 2 / 2)| ≤ C * |v - u| ^ 3 := by
  have hc := (contDiff_survivalScore.continuous_iteratedDeriv 3 (by simp)).abs
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := L) (b := U)).image hc).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun u hu v hv => ?_⟩
  by_cases h : u = v
  · subst v
    simp
  have hsub : uIcc u v ⊆ Icc L U := by
    intro x hx
    exact ⟨(le_min hu.1 hv.1).trans hx.1, hx.2.trans (max_le hu.2 hv.2)⟩
  have hd : ContDiffOn ℝ (2 + 1 : ℕ) survivalScore (uIcc u v) :=
    (contDiff_survivalScore.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).contDiffOn
  obtain ⟨x, hx, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h hd
  have hpoly :
      taylorWithinEval survivalScore 2 (uIcc u v) u v =
        survivalScore u - phi u * (v - u) + u * phi u * (v - u) ^ 2 / 2 := by
    have hw (k : ℕ) : iteratedDerivWithin k survivalScore (uIcc u v) u =
        iteratedDeriv k survivalScore u :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
        (contDiff_survivalScore.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt left_mem_uIcc
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hw, iteratedDeriv_one, deriv_survivalScore,
      deriv2_survivalScore, smul_eq_mul]
    ring
  rw [hpoly] at he
  rw [he]
  have hBound : |iteratedDeriv 3 survivalScore x| ≤ max C 0 :=
    (hC ⟨x, hsub (uIoo_subset_uIcc_self hx), rfl⟩).trans (le_max_left _ _)
  rw [abs_div, abs_mul, abs_pow]
  norm_num
  exact (div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hBound (pow_nonneg (abs_nonneg _) _))

private theorem hasDerivAt_slackCubic (B ε u : ℝ) :
    HasDerivAt (fun x => x * slackDirection B ε x ^ 2 / 2)
      (B ^ 2 * (1 / 2 - 2 * ε * u + 3 * ε ^ 2 * u ^ 2 / 2)) u := by
  have hu := hasDerivAt_id u
  have h := (hu.mul ((((hu.const_mul ε).const_sub 1).const_mul B).pow 2)).div_const 2
  convert h using 1
  · rfl
  · simp [id]
    ring

theorem deriv2_slackQuadratic (κ B ε u : ℝ) :
    iteratedDeriv 2 (slackQuadratic κ B ε) u =
      B ^ 2 * (-2 * ε + 3 * ε ^ 2 * u) + iteratedDeriv 2 (slackEta κ) u := by
  have hderiv (v : ℝ) :
      deriv (slackQuadratic κ B ε) v =
        B ^ 2 * (1 / 2 - 2 * ε * v + 3 * ε ^ 2 * v ^ 2 / 2) + deriv (slackEta κ) v :=
    ((hasDerivAt_slackCubic B ε v).add
      (((contDiff_slackEta κ).differentiable (by simp) v).hasDerivAt)).deriv
  have hu := hasDerivAt_id u
  have hp := ((((hu.const_mul (2 * ε)).const_sub (1 / 2)).add
    (((hu.pow 2).const_mul (3 * ε ^ 2)).div_const 2)).const_mul (B ^ 2))
  have hEta : DifferentiableAt ℝ (deriv (slackEta κ)) u :=
    ((contDiff_infty_iff_deriv.mp (contDiff_slackEta κ)).2.differentiable (by simp)) u
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one,
    iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [funext hderiv]
  convert (hp.add hEta.hasDerivAt).deriv using 1
  · rfl
  · simp [id]
    <;> ring
    <;> simp

/-- Scaling a nonzero coefficient makes the quadratic correction concave
on any fixed compact score interval where the polynomial curvature is negative. -/
theorem exists_slackQuadratic_concave (κ B ε L U η : ℝ) (hB : B ≠ 0) (hη : 0 < η)
    (hCurv : ∀ u ∈ Icc L U, -2 * ε + 3 * ε ^ 2 * u ≤ -η) :
    ∃ R ≥ 1, ∀ c ≥ R, ConcaveOn ℝ (Icc L U) (slackQuadratic κ (c * B) ε) := by
  have hc := (contDiff_slackEta κ).continuous_iteratedDeriv 2 (by simp)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := L) (b := U)).image hc).bddAbove
  let scale := B ^ 2 * η
  have hScale : 0 < scale := mul_pos (sq_pos_of_ne_zero hB) hη
  let R := max 1 (max M 0 / scale)
  refine ⟨R, le_max_left _ _, fun c hc' => ?_⟩
  have hcone : 1 ≤ c := (le_max_left _ _).trans hc'
  have hbound : M ≤ c ^ 2 * scale := by
    have hmc := (div_le_iff₀ hScale).mp ((le_max_right 1 _).trans hc')
    have hcsq : c ≤ c ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hcone) (show 0 ≤ c by linarith)]
    exact (le_max_left _ _).trans (hmc.trans (mul_le_mul_of_nonneg_right hcsq hScale.le))
  have hs := contDiff_slackQuadratic κ (c * B) ε
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) hs.continuous.continuousOn
    (hs.differentiable (by simp)).differentiableOn
    ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp)).differentiableOn ?_
  intro u hu
  rw [← iteratedDeriv_eq_iterate, deriv2_slackQuadratic]
  have h₁ := hM ⟨u, interior_subset hu, rfl⟩
  have h₂ := mul_le_mul_of_nonneg_left (hCurv u (interior_subset hu)) (sq_nonneg (c * B))
  change M ≤ c ^ 2 * (B ^ 2 * η) at hbound
  nlinarith


/-- An affine first-order perturbation preserves concavity after adding a
nonnegative multiple of the concave correction. -/
theorem slackTransform_concave {κ B ε L U : ℝ} (t : ℝ)
    (h : ConcaveOn ℝ (Icc L U) (slackQuadratic κ B ε)) :
    ConcaveOn ℝ (Icc L U) (slackTransform κ B ε t) := by
  refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
  have he := h.2 hx hy ha hb hab
  simp only [smul_eq_mul] at he ⊢
  unfold slackTransform slackDirection
  have e : a * (x + t * (B * (1 - ε * x)) + t ^ 2 * slackQuadratic κ B ε x) +
      b * (y + t * (B * (1 - ε * y)) + t ^ 2 * slackQuadratic κ B ε y) =
      (a * x + b * y) + t * (B * (1 - ε * (a * x + b * y))) +
        t ^ 2 * (a * slackQuadratic κ B ε x + b * slackQuadratic κ B ε y) := by
    linear_combination (t * B) * hab
  rw [e]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (sq_nonneg t)) _

theorem slackTransform_eventually_monotone (κ B ε L U : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, MonotoneOn (slackTransform κ B ε t) (Icc L U) := by
  let e := slackQuadratic κ B ε
  have hD : Continuous (fun u => |deriv e u|) :=
    ((contDiff_slackQuadratic κ B ε).continuous_deriv (by simp)).abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := L) (b := U)).image hD).bddAbove
  have hDeriv (t u : ℝ) :
      HasDerivAt (slackTransform κ B ε t) (1 - t * B * ε + t ^ 2 * deriv e u) u := by
    have hu := hasDerivAt_id u
    have hlin := (((hu.const_mul ε).const_sub 1).const_mul B).const_mul t
    have hquad := (((contDiff_slackQuadratic κ B ε).differentiable (by simp) u).hasDerivAt).const_mul (t ^ 2)
    convert ((hu.add hlin).add hquad) using 1
    · rfl
    · simp [id]
      ring
  have hCont : Continuous (fun t : ℝ => |t * B * ε| + t ^ 2 * max M 0) := by fun_prop
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, |t * B * ε| + t ^ 2 * max M 0 < 1 :=
    hCont.continuousAt.eventually_lt (continuous_const.continuousAt) (by norm_num)
  filter_upwards [hSmall] with t ht
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuous_iff_continuousAt.2 fun u => (hDeriv t u).continuousAt).continuousOn
    (fun u _ => (hDeriv t u).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  rw [(hDeriv t u).deriv]
  have hB : |deriv e u| ≤ max M 0 :=
    (hM ⟨u, interior_subset hu, rfl⟩).trans (le_max_left _ _)
  have hBound : -(max M 0) ≤ deriv e u := (neg_le_neg hB).trans (neg_abs_le _)
  have hBound' := mul_le_mul_of_nonneg_left hBound (sq_nonneg t)
  linarith [le_abs_self (t * B * ε)]


/-- Taylor's expansion of the perturbed survival with one cubic error bound on
the entire score range, for either sign of the perturbation. -/
theorem exists_slackTaylor_uniform (κ B ε L U : ℝ) :
    ∃ C ≥ 0, ∀ t u : ℝ, |t| ≤ 1 → u ∈ Icc L U →
      |survivalScore (slackTransform κ B ε t u) -
        (survivalScore u - t * phi u * slackDirection B ε u +
          t ^ 2 * (survivalScore u - κ))| ≤ C * |t| ^ 3 := by
  let d := slackDirection B ε
  let e := slackQuadratic κ B ε
  let m (u : ℝ) := |d u| + |e u| + |u * phi u / 2|
  have hc : Continuous m := by
    have hd : Continuous d := by unfold d slackDirection; fun_prop
    have he : Continuous e := (contDiff_slackQuadratic κ B ε).continuous
    have hf : Continuous (fun u : ℝ => u * phi u / 2) :=
      (continuous_id.mul continuous_phi).div_const _
    exact (hd.abs.add he.abs).add hf.abs
  obtain ⟨M', hM'⟩ := ((isCompact_Icc (a := L) (b := U)).image hc).bddAbove
  let M := max M' 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨D, hD, hTaylor⟩ := exists_survivalScore_taylorBound (L - M) (U + M)
  refine ⟨D * M ^ 3 + 3 * M ^ 3, by positivity, fun t u ht hu => ?_⟩
  have hbound : m u ≤ M := (hM' ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  have hd : |d u| ≤ M := by unfold m at hbound; linarith [abs_nonneg (e u), abs_nonneg (u * phi u / 2)]
  have he : |e u| ≤ M := by unfold m at hbound; linarith [abs_nonneg (d u), abs_nonneg (u * phi u / 2)]
  have hf : |u * phi u / 2| ≤ M := by unfold m at hbound; linarith [abs_nonneg (d u), abs_nonneg (e u)]
  let Δ := slackTransform κ B ε t u - u
  have hΔ : Δ = t * d u + t ^ 2 * e u := by unfold Δ slackTransform d e; ring
  have hDelta : |Δ| ≤ M * |t| := by
    rw [hΔ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have hh := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
    have he' := mul_le_mul_of_nonneg_left hh (abs_nonneg (e u))
    unfold m at hbound
    nlinarith [mul_le_mul_of_nonneg_right hbound (abs_nonneg t),
      mul_nonneg (abs_nonneg t) (abs_nonneg (u * phi u / 2))]
  have hv : slackTransform κ B ε t u ∈ Icc (L - M) (U + M) := by
    have h := abs_le.mp (hDelta.trans (mul_le_of_le_one_right hM ht))
    dsimp [Δ] at h
    exact ⟨by linarith [hu.1, h.1], by linarith [hu.2, h.2]⟩
  have hbase := hTaylor u ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ hv
  have hbase' : |survivalScore (slackTransform κ B ε t u) -
      (survivalScore u - phi u * Δ + u * phi u * Δ ^ 2 / 2)| ≤ D * M ^ 3 * |t| ^ 3 := by
    refine hbase.trans ?_
    change D * |Δ| ^ 3 ≤ _
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hDelta 3) hD
  have hdiff :
      (survivalScore u - phi u * Δ + u * phi u * Δ ^ 2 / 2) -
        (survivalScore u - t * phi u * d u + t ^ 2 * (survivalScore u - κ)) =
      (u * phi u / 2) * t ^ 3 * (2 * d u * e u + t * e u ^ 2) := by
    rw [hΔ]
    exact by
      have hc := slackTaylor_coefficient κ B ε u
      change -phi u * e u + u * phi u * d u ^ 2 / 2 = survivalScore u - κ at hc
      linear_combination t ^ 2 * hc
  have hInner : |2 * d u * e u + t * e u ^ 2| ≤ 3 * M ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h₁ := mul_le_mul hd he (abs_nonneg _) hM
    have h₂ := mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) he 2) (sq_nonneg _) zero_le_one
    nlinarith
  have hterm : |(u * phi u / 2) * t ^ 3 * (2 * d u * e u + t * e u ^ 2)| ≤
      3 * M ^ 3 * |t| ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hf (pow_nonneg (abs_nonneg t) 3))
      hInner (abs_nonneg _) (mul_nonneg hM (pow_nonneg (abs_nonneg t) 3))
    convert hh using 1 <;> ring
  refine (abs_sub_le _ (survivalScore u - phi u * Δ + u * phi u * Δ ^ 2 / 2) _).trans ?_
  rw [hdiff]
  nlinarith

end Basket
