import LeanProof.Proofs.CentralCoupling.StrictConstraints.Directions
import LeanProof.Proofs.CentralCoupling.StrictConstraints.Maximum
import LeanProof.Proofs.CentralCoupling.MeanCorrection

/-! Correct the two signed smooth perturbations to mean one for strict endpoint inequalities. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Basket

variable {n : ℕ}

private def signedScore (z : Family n) (κ : ℝ) (B : Vec n) (ε t : ℝ) : Family n :=
  fun i x => slackTransform κ (B i) ε t (z i x)

private theorem continuous_slackTransform' (κ B ε t : ℝ) :
    Continuous (slackTransform κ B ε t) := by
  have hE := (contDiff_slackQuadratic κ B ε).continuous
  unfold slackTransform slackDirection
  fun_prop

private theorem continuous_signedScore_t (z : Family n) (κ : ℝ) (B : Vec n) (ε : ℝ)
    (i : Fin n) (x : ℝ) : Continuous (fun t => signedScore z κ B ε t i x) := by
  unfold signedScore slackTransform
  fun_prop

@[simp] private theorem signedScore_zero (z : Family n) (κ : ℝ) (B : Vec n) (ε : ℝ) :
    signedScore z κ B ε 0 = z := by
  funext i x
  simp [signedScore, slackTransform]

private theorem exists_centralScore_abs_bound {z : Family n} (hz : centralInput z) :
    ∃ M ≥ 0, ∀ i x, x ∈ Icc (0 : ℝ) 1 → |z i x| ≤ M := by
  let M := ∑ i, max |z i 0| |z i 1|
  refine ⟨M, Finset.sum_nonneg fun i _ => (abs_nonneg (z i 0)).trans (le_max_left _ _),
    fun i x hx => le_trans ?_ (Finset.single_le_sum (fun j _ =>
      (abs_nonneg (z j 0)).trans (le_max_left _ _)) (Finset.mem_univ i))⟩
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le (z i 0)).trans ((hz.1 i).2.1 unitInterval.zero_mem hx hx.1)),
    ((hz.1 i).2.1 hx unitInterval.one_mem hx.2).trans
      ((le_abs_self (z i 1)).trans (le_max_right _ _))⟩

private theorem exists_signedScore_abs_bound {z : Family n} (κ : ℝ) (B : Vec n) (ε : ℝ)
    {M : ℝ} (hM : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |z i x| ≤ M) :
    ∃ R ≥ 0, ∀ t : ℝ, |t| ≤ 1 → ∀ i x, x ∈ Icc (0 : ℝ) 1 →
      |signedScore z κ B ε t i x| ≤ R := by
  have hCont (i : Fin n) : Continuous fun y : ℝ × ℝ =>
      |slackTransform κ (B i) ε y.1 y.2| := by
    have hE := (contDiff_slackQuadratic κ (B i) ε).continuous
    unfold slackTransform slackDirection
    fun_prop
  have hbd (i : Fin n) :
      ∃ R : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-M) M, |slackTransform κ (B i) ε y.1 y.2| ≤ R := by
    obtain ⟨R, hR⟩ := ((isCompact_Icc.prod isCompact_Icc).image (hCont i)).bddAbove
    exact ⟨R, fun y hy => hR ⟨y, hy, rfl⟩⟩
  choose RR hRR using hbd
  let R := ∑ i, max (RR i) 0
  refine ⟨R, Finset.sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
  intro t ht i x hx
  have h := hRR i (t, z i x) ⟨abs_le.mp ht, abs_le.mp (hM i x hx)⟩
  exact h.trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_right (RR j) 0) (Finset.mem_univ i)))

private theorem signedScore_shapes {z : Family n} (hz : centralInput z)
    (κ : ℝ) (B : Vec n) (ε : ℝ) {M : ℝ}
    (hM : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |z i x| ≤ M)
    (hcv : ∀ i, ConcaveOn ℝ (Icc (-M) M) (slackQuadratic κ (B i) ε)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
      ContinuousOn (signedScore z κ B ε t i) (Icc (0 : ℝ) 1) ∧
      MonotoneOn (signedScore z κ B ε t i) (Icc (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (signedScore z κ B ε t i) := by
  filter_upwards [Filter.eventually_all.2 (fun i : Fin n =>
    slackTransform_eventually_monotone κ (B i) ε (-M) M)] with t ht
  intro i
  have hmap : MapsTo (z i) (Icc (0 : ℝ) 1) (Icc (-M) M) :=
    fun x hx => abs_le.mp (hM i x hx)
  refine ⟨(continuous_slackTransform' κ (B i) ε t).comp_continuousOn (hz.1 i).1,
    fun _ hx _ hy hxy => ht i (hmap hx) (hmap hy) ((hz.1 i).2.1 hx hy hxy), ?_⟩
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hv := (slackTransform_concave t (hcv i)).2 (hmap hx) (hmap hy) ha hb hab
  exact hv.trans (ht i ((convex_Icc (-M) M) (hmap hx) (hmap hy) ha hb hab)
    (hmap ((convex_Icc (0 : ℝ) 1) hx hy ha hb hab)) ((hz.1 i).2.2.2 hx hy ha hb hab))

private theorem positive_integral_of_ae_pos {f : ℝ → ℝ}
    (hI : Integrable f uniform01) (hpos : ∀ᵐ x ∂uniform01, 0 < f x) :
    0 < ∫ x, f x ∂uniform01 := by
  have hn : 0 ≤ᵐ[uniform01] f := hpos.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun heq => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hI).mp heq.symm
  have hfalse : ∀ᵐ x ∂uniform01, False := by
    filter_upwards [hpos, hz] with x hx hzero
    exact hx.ne' hzero
  exact hfalse.exists.choose_spec

private theorem signedScore_mean_error {z w : Family n} (hz : centralInput z)
    (hn : 0 < n) (hw : ∀ i, ContinuousOn (w i) (Icc (0 : ℝ) 1))
    (d : Family n) (hd : ∀ i, Integrable (d i) uniform01)
    (hbal : (∑ i, ∫ x, d i x ∂uniform01) = 0) (t C : ℝ)
    (hT : ∀ i x, x ∈ Icc (0 : ℝ) 1 →
      |survival w i x - (survival z i x - t * d i x +
        t ^ 2 * (survival z i x - 1 / (n : ℝ)))| ≤ C * |t| ^ 3) :
    |shiftedSurvivalMean w 0 - 1| ≤ (n : ℝ) * C * |t| ^ 3 := by
  let κ := 1 / (n : ℝ)
  let f (i : Fin n) (x : ℝ) := survival z i x - t * d i x + t ^ 2 * (survival z i x - κ)
  have hzi (i : Fin n) : Integrable (survival z i) uniform01 :=
    (continuousOn_survival hz i).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hwi (i : Fin n) : Integrable (survival w i) uniform01 :=
    ((continuous_Phi.comp_continuousOn (hw i).neg).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hf (i : Fin n) : Integrable (f i) uniform01 :=
    ((hzi i).sub ((hd i).const_mul t)).add (((hzi i).sub (integrable_const κ)).const_mul _)
  have hfi (i : Fin n) :
      (∫ x, f i x ∂uniform01) = (∫ x, survival z i x ∂uniform01) -
        t * (∫ x, d i x ∂uniform01) + t ^ 2 * ((∫ x, survival z i x ∂uniform01) - κ) := by
    have hsub : Integrable (fun x => survival z i x - t * d i x) uniform01 :=
      (hzi i).sub ((hd i).const_mul _)
    have hquad : Integrable (fun x => t ^ 2 * (survival z i x - κ)) uniform01 :=
      ((hzi i).sub (integrable_const κ)).const_mul _
    have hscaled : Integrable (fun x => t * d i x) uniform01 := (hd i).const_mul _
    unfold f
    rw [integral_add hsub hquad, integral_sub (hzi i) hscaled, integral_const_mul,
      integral_const_mul, integral_sub (hzi i) (integrable_const κ)]
    simp
  have hfs : (∑ i, ∫ x, f i x ∂uniform01) = 1 := by
    have hNne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hnκ : (n : ℝ) * κ = 1 := mul_div_cancel₀ 1 hNne
    simp_rw [hfi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hbal, hz.2.2.2]
    simp [Finset.sum_const, nsmul_eq_mul, hnκ]
  simp only [shiftedSurvivalMean, add_zero]
  change |(∑ i, ∫ x, survival w i x ∂uniform01) - 1| ≤ _
  rw [← hfs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (i : Fin n) : |(∫ x, survival w i x ∂uniform01) - ∫ x, f i x ∂uniform01| ≤ C * |t| ^ 3 := by
    rw [← integral_sub (hwi i) (hf i)]
    refine (abs_integral_le_integral_abs).trans ?_
    have h := integral_mono_ae ((hwi i).sub (hf i)).abs (integrable_const (C * |t| ^ 3))
      (ae_rank_mem.mono fun x hx => hT i x (Ioo_subset_Icc_self hx))
    simpa using h
  calc
    _ ≤ ∑ _ : Fin n, C * |t| ^ 3 := Finset.sum_le_sum fun i _ => he i
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

private def slackSum (z : Family n) (i : Fin n) : ℝ :=
  survival z i 0 + (total (endpoint z) - endpoint z i)

private theorem continuous_signedSlackSum (z : Family n) (κ : ℝ) (B : Vec n) (ε : ℝ) (i : Fin n) :
    Continuous (fun t => slackSum (signedScore z κ B ε t) i) := by
  have h (j : Fin n) (x : ℝ) : Continuous (fun t => survival (signedScore z κ B ε t) j x) :=
    (contDiff_survivalScore.continuous.comp (continuous_signedScore_t z κ B ε j x))
  exact (h i 0).add ((continuous_finsetSum _ fun j _ => h j 1).sub (h i 1))

private theorem slackSum_shift_bound (z : Family n) (h : ℝ) (i : Fin n) :
    let w : Family n := fun j x => z j x + h
    slackSum w i - slackSum z i ≤ ((n : ℝ) + 2) * phi 0 * |h| := by
  intro w
  have he (j : Fin n) : |endpoint w j - endpoint z j| ≤ phi 0 * |h| :=
    abs_survival_shift_sub_le (z j 1) h
  have hsum : total (endpoint w) - total (endpoint z) ≤ (n : ℝ) * (phi 0 * |h|) := by
    unfold total
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ : Fin n, phi 0 * |h| :=
        Finset.sum_le_sum (fun j _ => (le_abs_self _).trans (he j))
      _ = _ := by simp [nsmul_eq_mul]
  have h0 := (le_abs_self (survival w i 0 - survival z i 0)).trans
    (abs_survival_shift_sub_le (z i 0) h)
  have h1 := (neg_le_neg (he i)).trans (neg_abs_le _)
  unfold slackSum
  linarith

/-- At a strict-slack score family the signed quadratic perturbations can be
corrected to the exact mean with a correction of cubic order. -/
theorem exists_centralInput_signed_expansion {z : Family n} (hz : centralInput z)
    (hn : 2 ≤ n)
    (hslack : ∀ i, survival z i 0 + (total (endpoint z) - endpoint z i) < 1) :
    ∃ (d : Family n) (C : ℝ), 0 ≤ C ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∃ (w : Family n) (_ : centralInput w),
        ∀ i x, x ∈ Icc (0 : ℝ) 1 →
          |survival w i x -
            (survival z i x - t * d i x + t ^ 2 * (survival z i x - 1 / (n : ℝ)))| ≤
              C * |t| ^ 3 := by
  have hn₀ : 0 < n := by omega
  let j : Fin n := ⟨0, hn₀⟩
  let κ := 1 / (n : ℝ)
  obtain ⟨M, hM₀, hM⟩ := exists_centralScore_abs_bound hz
  obtain ⟨ε, hε, hεpos, hεcv⟩ := exists_slack_epsilon M hM₀
  let b (i : Fin n) (x : ℝ) := (1 - ε * z i x) * phi (z i x)
  have hbi (i : Fin n) : Integrable (b i) uniform01 := by
    have hc : ContinuousOn (b i) (Icc (0 : ℝ) 1) :=
      (continuousOn_const.sub ((hz.1 i).1.const_mul ε)).mul
        (continuous_phi.comp_continuousOn (hz.1 i).1)
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hbpos (i : Fin n) : ∀ᵐ x ∂uniform01, 0 < b i x := by
    filter_upwards [ae_rank_mem] with x hx
    have h₁ := hεpos _ (abs_le.mp (hM i x (Ioo_subset_Icc_self hx)))
    exact mul_pos (lt_of_lt_of_le (by norm_num) h₁) (phi_pos _)
  obtain ⟨B, hBalance, hConc⟩ :=
    exists_balanced_concave_slackQuadratic (fun i => positive_integral_of_ae_pos (hbi i) (hbpos i))
      hn κ ε (-M) M ε hε hεcv
  let d (i : Fin n) (x : ℝ) := phi (z i x) * slackDirection (B i) ε (z i x)
  have hdEq (i : Fin n) (x : ℝ) : d i x = B i * b i x := by
    unfold d b slackDirection
    ring
  have hdi (i : Fin n) : Integrable (d i) uniform01 := by
    rw [show d i = (fun x => B i * b i x) from funext (hdEq i)]
    exact (hbi i).const_mul (B i)
  have hBalance' : (∑ i, ∫ x, d i x ∂uniform01) = 0 := by
    simpa only [hdEq, integral_const_mul] using hBalance
  choose Ci hCi hTc using fun i : Fin n => exists_slackTaylor_uniform κ (B i) ε (-M) M
  let C := ∑ i, Ci i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hCi i
  let g (t : ℝ) := signedScore z κ B ε t
  have hTc' (t : ℝ) (ht : |t| ≤ 1) (i : Fin n) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      |survival (g t) i x - (survival z i x - t * d i x +
        t ^ 2 * (survival z i x - κ))| ≤ C * |t| ^ 3 := by
    have h := (hTc i t (z i x) ht (abs_le.mp (hM i x hx))).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => hCi k)
        (Finset.mem_univ i)) (pow_nonneg (abs_nonneg t) _))
    simpa only [g, d, survival, survivalScore, signedScore, C, mul_assoc] using h
  obtain ⟨R, hR₀, hR⟩ := exists_signedScore_abs_bound κ B ε hM
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn₀
  let a := N * phi (R + 1)
  let D := N * C / a
  have ha : 0 < a := mul_pos hN (phi_pos _)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hN.le hC) ha.le
  have hL : 0 ≤ phi 0 * D + C := add_nonneg (mul_nonneg (phi_pos 0).le hD) hC
  refine ⟨d, phi 0 * D + C, hL, ?_⟩
  have hTsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    have hc : Continuous (fun t : ℝ => |t|) := continuous_abs
    exact (hc.continuousAt.eventually_lt continuous_const.continuousAt (by norm_num)).mono
      fun _ h => h.le
  have hEsmall : ∀ᶠ t : ℝ in 𝓝 0, N * C * |t| ^ 3 ≤ a := by
    have hc : Continuous (fun t : ℝ => N * C * |t| ^ 3) := by fun_prop
    exact (hc.continuousAt.eventually_lt continuous_const.continuousAt (by simpa using ha)).mono
      fun _ h => h.le
  have hSlackNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, slackSum (g t) i < (slackSum z i + 1) / 2 := by
    apply Filter.eventually_all.2
    intro i
    have he : slackSum (g 0) i < (slackSum z i + 1) / 2 := by
      dsimp only [g]
      rw [signedScore_zero]
      have hi := hslack i
      change slackSum z i < 1 at hi
      linarith
    exact (continuous_signedSlackSum z κ B ε i).continuousAt.eventually_lt
      continuous_const.continuousAt he
  have hShiftSmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
      (N + 2) * phi 0 * (D * |t| ^ 3) ≤ (1 - slackSum z i) / 2 := by
    apply Filter.eventually_all.2
    intro i
    have hc : Continuous (fun t : ℝ => (N + 2) * phi 0 * (D * |t| ^ 3)) := by fun_prop
    have he : (N + 2) * phi 0 * (D * |(0 : ℝ)| ^ 3) < (1 - slackSum z i) / 2 := by
      have hi := hslack i
      change slackSum z i < 1 at hi
      simp only [abs_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero]
      linarith
    exact (hc.continuousAt.eventually_lt continuous_const.continuousAt he).mono fun _ h => h.le
  filter_upwards [hTsmall, hEsmall, signedScore_shapes hz κ B ε hM hConc, hSlackNear, hShiftSmall]
    with t ht heBound htShape hRawSlack hShiftSmall
  have hMeanRaw := signedScore_mean_error hz hn₀ (fun i => (htShape i).1) d hdi hBalance' t C
    (hTc' t ht)
  obtain ⟨h, hMean, hh⟩ := exists_shiftedSurvivalMean_eq_one_of_abs_le hn₀
    (fun i => (htShape i).1) hR₀ (hR t ht) (hMeanRaw.trans heBound)
  have hBound : |h| ≤ D * |t| ^ 3 := by
    have he := hh.trans (div_le_div_of_nonneg_right hMeanRaw ha.le)
    convert he using 1
    dsimp [D, N]
    ring
  let w : Family n := fun i x => g t i x + h
  have hwShape (i : Fin n) :
      ContinuousOn (w i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (w i) (Icc (0 : ℝ) 1) ∧
        ConcaveOn ℝ (Icc (0 : ℝ) 1) (w i) :=
    ⟨(htShape i).1.add continuousOn_const,
      fun _ hx _ hy hxy => add_le_add_left ((htShape i).2.1 hx hy hxy) h,
      (htShape i).2.2.add (concaveOn_const _ (convex_Icc _ _))⟩
  have hwSlack (i : Fin n) : slackSum w i < 1 := by
    have h₁ := slackSum_shift_bound (g t) h i
    change slackSum w i - slackSum (g t) i ≤ (N + 2) * phi 0 * |h| at h₁
    have hN2 : 0 ≤ N + 2 := by linarith [hN]
    have h₂ := mul_le_mul_of_nonneg_left hBound (mul_nonneg hN2 (phi_pos 0).le)
    linarith [hRawSlack i, hShiftSmall i]
  have hwP : total (endpoint w) < 1 := by
    have hUpper : endpoint w j ≤ survival w j 0 :=
      strictMono_Phi.monotone (neg_le_neg ((hwShape j).2.1 unitInterval.zero_mem unitInterval.one_mem zero_le_one))
    have hj := hwSlack j
    unfold slackSum at hj
    linarith
  have hw : centralInput w := ⟨hwShape, hwP, fun i => (hwSlack i).le, hMean⟩
  refine ⟨w, hw, fun i x hx => ?_⟩
  have hpoint : |survival w i x - survival (g t) i x| ≤ phi 0 * |h| :=
    abs_survival_shift_sub_le (g t i x) h
  calc
    _ ≤ |survival w i x - survival (g t) i x| +
        |survival (g t) i x - (survival z i x - t * d i x + t ^ 2 * (survival z i x - κ))| :=
      abs_sub_le _ _ _
    _ ≤ phi 0 * (D * |t| ^ 3) + C * |t| ^ 3 :=
      add_le_add (hpoint.trans (mul_le_mul_of_nonneg_left hBound (phi_pos _).le)) (hTc' t ht i x hx)
    _ = _ := by ring

/-- The central put cost at a strict-slack maximizer is zero. -/
theorem centralError_eq_zero_of_strict_slack_max {z : Family n} (hz : centralInput z)
    (hn : 2 ≤ n)
    (hslack : ∀ i, survival z i 0 + (total (endpoint z) - endpoint z i) < 1)
    (hmax : ∀ (w : Family n) (hw : centralInput w),
      centralError (fun i => (centralSurvivalProfile w hw i).unitLaw) ≤
        centralError (fun i => (centralSurvivalProfile z hz i).unitLaw)) :
    centralError (fun i => (centralSurvivalProfile z hz i).unitLaw) = 0 := by
  obtain ⟨d, C, hC, hExpand⟩ := exists_centralInput_signed_expansion hz hn hslack
  exact centralError_eq_zero_of_max_of_expansion hz (by omega) d hC hmax hExpand

end Basket
