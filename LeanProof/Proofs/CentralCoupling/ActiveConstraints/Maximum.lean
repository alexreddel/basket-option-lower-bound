import LeanProof.Proofs.CentralCoupling.ActiveConstraints.ContractionError

/-! An opening contraction precludes a positive maximum of the central put cost. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Basket

variable {n : ℕ}

private theorem abs_cubeMean_sub_one_le_tailDist {z : Family n} (hz : centralInput z)
    (law : ProbabilityMeasure (Cube n)) :
    |(∫ y, total (cubeValues y) ∂(law : Measure (Cube n))) - 1| ≤ contractionTailDist z law := by
  rw [integral_cubeTotal_eq_cubeTail, ← hz.2.2.2, ← Finset.sum_sub_distrib]
  unfold contractionTailDist
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hsi : Integrable (survival z i) uniform01 :=
    (continuousOn_survival hz i).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← integral_sub (integrable_cubeTail law i) hsi]
  exact abs_integral_le_integral_abs

private theorem error_shift_le {z : Family n}
    (hz : ∀ i, ContinuousOn (z i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (z i) (Icc (0 : ℝ) 1))
    (h : ℝ) :
    let z' : Family n := fun i x => z i x + h
    let hz' (i : Fin n) :
        ContinuousOn (z' i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (z' i) (Icc (0 : ℝ) 1) :=
      ⟨(hz i).1.add continuousOn_const, fun _ hx _ hy hxy =>
        add_le_add_left ((hz i).2 hx hy hxy) h⟩
    centralError (fun i => (scoreProfile hz i).unitLaw) ≤
      centralError (fun i => (scoreProfile hz' i).unitLaw) + (n : ℝ) * phi 0 * |h| := by
  dsimp only
  have hL := abs_centralError_sub_le (scoreProfile hz) (scoreProfile
    (z := fun i x => z i x + h) (fun i => ⟨(hz i).1.add continuousOn_const,
      fun _ hx _ hy hxy => add_le_add_left ((hz i).2 hx hy hxy) h⟩))
  have hint (i : Fin n) : (∫ x, |survival z i x - Phi (-(z i x + h))| ∂uniform01) ≤ phi 0 * |h| := by
    have hi' : ContinuousOn (fun x => Phi (-(z i x + h))) (Icc (0 : ℝ) 1) :=
      continuous_Phi.comp_continuousOn ((hz i).1.add continuousOn_const).neg
    have hi : Integrable (survival z i) uniform01 :=
      (scoreProfile hz i).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hj : Integrable (fun x => Phi (-(z i x + h))) uniform01 :=
      hi'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hh := integral_mono ((hi.sub hj).abs) (integrable_const (phi 0 * |h|))
      (fun x => by
        change |Phi (-(z i x)) - Phi (-(z i x + h))| ≤ _
        rw [abs_sub_comm]
        exact abs_survival_shift_sub_le (z i x) h)
    simpa using hh
  have hs : (∑ i, ∫ x, |survival z i x - Phi (-(z i x + h))| ∂uniform01) ≤
      (n : ℝ) * phi 0 * |h| := by
    simpa [nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hint i)
  dsimp only [scoreProfile] at hL ⊢
  linarith only [(le_abs_self _).trans (hL.trans hs)]

private theorem shift_slack_change {z : Family n} (h : ℝ) (i : Fin n) :
    let z' : Family n := fun j x => z j x + h
    (survival z' i 0 + (total (endpoint z') - endpoint z' i)) -
      (survival z i 0 + (total (endpoint z) - endpoint z i)) ≤ ((n : ℝ) + 2) * phi 0 * |h| := by
  intro z'
  have h0 := (le_abs_self (survival z' i 0 - survival z i 0)).trans
    (abs_survival_shift_sub_le (z i 0) h)
  have hp (j : Fin n) : |endpoint z' j - endpoint z j| ≤ phi 0 * |h| :=
    abs_survival_shift_sub_le (z j 1) h
  have hP : total (endpoint z') - total (endpoint z) ≤ (n : ℝ) * (phi 0 * |h|) := by
    unfold total
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ : Fin n, phi 0 * |h| :=
        Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hp j)
      _ = _ := by simp [nsmul_eq_mul]
  have hi' : -(phi 0 * |h|) ≤ endpoint z' i - endpoint z i :=
    (neg_le_neg (hp i)).trans (neg_abs_le _)
  linarith

/-- H's conditional conclusion: an opening contraction is incompatible with a
positive global maximum of the central put minimum. -/
theorem centralError_nonpos_of_max_of_opening {z : Family n} (hz : centralInput z)
    (hn : 0 < n) {c : Cube n} (hc : ContractOpening z c)
    (hmax : ∀ (z' : Family n) (hz' : centralInput z'),
      centralError (fun i => (centralSurvivalProfile z' hz' i).unitLaw) ≤
        centralError (fun i => (centralSurvivalProfile z hz i).unitLaw)) :
    centralError (fun i => (centralSurvivalProfile z hz i).unitLaw) ≤ 0 := by
  let E := centralError (fun i => (centralSurvivalProfile z hz i).unitLaw)
  by_contra! hE
  change 0 < E at hE
  obtain ⟨hcSum, hcZero, δ, hδ, hOpen⟩ := hc
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; positivity
  let B := ∑ i, max |z i 0| |z i 1|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => (abs_nonneg (z i 0)).trans (le_max_left _ _)
  have hBound (i : Fin n) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |z i x| ≤ B := by
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => (abs_nonneg (z j 0)).trans (le_max_left _ _))
      (Finset.mem_univ i))
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le (z i 0)).trans ((hz.1 i).2.1 unitInterval.zero_mem hx hx.1)),
      ((hz.1 i).2.1 hx unitInterval.one_mem hx.2).trans
        ((le_abs_self (z i 1)).trans (le_max_right _ _))⟩
  let A := N * phi (B + 1)
  have hA : 0 < A := mul_pos hN (phi_pos _)
  let C := 1 + (N + 2) * phi 0 * 2 / A
  have hfrac : 0 ≤ (N + 2) * phi 0 * 2 / A :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (phi_pos 0).le) (by norm_num)) hA.le
  have hC : 0 < C := by dsimp [C]; linarith
  let ε := min A (min (δ / (2 * C)) (E / (2 * C)))
  have hε : 0 < ε := lt_min hA (lt_min (div_pos hδ (by positivity)) (div_pos hE (by positivity)))
  have hεA : ε ≤ A := min_le_left _ _
  have hεδ : ε * C ≤ δ / 2 := by
    have h := (min_le_right A _).trans (min_le_left (δ / (2 * C)) (E / (2 * C)))
    have hd := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp h
    linarith
  have hεE : ε * C ≤ E / 2 := by
    have h := (min_le_right A _).trans (min_le_right (δ / (2 * C)) (E / (2 * C)))
    have hd := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp h
    linarith
  have htSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨t, hT, hop, hhalf⟩ := ((eventually_contractionTailDist_le hz hn hcZero hε).and
    (hOpen.and htSmall)).exists
  obtain ⟨ht, hdist⟩ := hT
  let w := contractedScore z c t
  let hw := contractedScore_shape hz.1 c (Ioo_subset_Icc_self ht)
  have hpOpen (i : Fin n) : survival w i 0 + (total (endpoint w) - endpoint w i) < 1 := by
    have h := hop i
    change δ * t ≤ 1 - survival w i 0 - (total (endpoint w) - endpoint w i) at h
    linarith [mul_pos hδ ht.1]
  let j : Fin n := ⟨0, hn⟩
  have hsurvP (i : Fin n) : endpoint w i ≤ survival w i 0 :=
    strictMono_Phi.monotone (neg_le_neg ((hw i).2.1 unitInterval.zero_mem unitInterval.one_mem zero_le_one))
  have hwP : total (endpoint w) < 1 := by linarith [hpOpen j, hsurvP j]
  obtain ⟨law, hCost, hMean, hTail⟩ :=
    exists_contracted_mixture hz.1 hcSum ht hwP (fun i => (hpOpen i).le)
  have hSmallDist := hdist law hTail
  have hMeanApprox := abs_cubeMean_sub_one_le_tailDist hz law
  rw [hMean] at hMeanApprox
  have hErr : |shiftedSurvivalMean w 0 - 1| ≤ 2 * ε * t := by
    have hh := hMeanApprox.trans hSmallDist
    have he : t + (1 - t) * shiftedSurvivalMean w 0 - 1 =
        (1 - t) * (shiftedSurvivalMean w 0 - 1) := by ring
    rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hh
    have hm := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - t by linarith)
      (abs_nonneg (shiftedSurvivalMean w 0 - 1))
    linarith
  have hErrA : |shiftedSurvivalMean w 0 - 1| ≤ A := by
    have hle := mul_le_mul_of_nonneg_left hhalf.le (show 0 ≤ 2 * ε by positivity)
    linarith
  obtain ⟨h, hCorr, hh⟩ := exists_shiftedSurvivalMean_eq_one_of_abs_le hn
    (fun i => (hw i).1) hB (fun i x hx =>
      hBound i _ (contractAt_mem (Ioo_subset_Icc_self ht) i hx)) hErrA
  have hh' : |h| ≤ 2 * ε * t / A :=
    hh.trans (div_le_div_of_nonneg_right hErr hA.le)
  have hCshift : (N + 2) * phi 0 * |h| ≤ (C - 1) * ε * t := by
    have hm := mul_le_mul_of_nonneg_left hh'
      (mul_nonneg (show 0 ≤ N + 2 by linarith) (phi_pos 0).le)
    convert hm using 1
    dsimp [C]
    ring
  let v : Family n := fun i x => w i x + h
  have hvShape (i : Fin n) :
      ContinuousOn (v i) (Icc (0 : ℝ) 1) ∧ MonotoneOn (v i) (Icc (0 : ℝ) 1) ∧
        ConcaveOn ℝ (Icc (0 : ℝ) 1) (v i) :=
    ⟨(hw i).1.add continuousOn_const,
      fun _ h₀ _ h₁ hxy => add_le_add_left ((hw i).2.1 h₀ h₁ hxy) h,
      (hw i).2.2.add (concaveOn_const _ (convex_Icc _ _))⟩
  have hvSlack (i : Fin n) : survival v i 0 + (total (endpoint v) - endpoint v i) < 1 := by
    have hmargin := hop i
    change δ * t ≤ 1 - survival w i 0 - (total (endpoint w) - endpoint w i) at hmargin
    have hshift := shift_slack_change (z := w) h i
    change (survival v i 0 + (total (endpoint v) - endpoint v i)) -
      (survival w i 0 + (total (endpoint w) - endpoint w i)) ≤ (N + 2) * phi 0 * |h| at hshift
    have heps := mul_le_mul_of_nonneg_right hεδ ht.1.le
    have hδ' := mul_pos hδ ht.1
    have hs := mul_pos hε ht.1
    nlinarith
  have hvP : total (endpoint v) < 1 := by
    have hh : endpoint v j ≤ survival v j 0 :=
      strictMono_Phi.monotone (neg_le_neg ((hvShape j).2.1 unitInterval.zero_mem unitInterval.one_mem zero_le_one))
    linarith [hvSlack j]
  have hv : centralInput v := ⟨hvShape, hvP, fun i => (hvSlack i).le, hCorr⟩
  let raw := centralError (fun i => (scoreProfile (z := w) (fun i => ⟨(hw i).1, (hw i).2.1⟩) i).unitLaw)
  have heq : E ≤ (1 - t) * raw + ε * t := by
    have h := centralError_le_cubePut_add_tailDist (fun i => centralSurvivalProfile z hz i) law
    change E ≤ _ + contractionTailDist z law at h
    rw [hCost] at h
    exact h.trans (add_le_add_right hSmallDist _)
  have hraw : raw ≤ E + N * phi 0 * |h| := by
    have h := error_shift_le (z := w) (fun i => ⟨(hw i).1, (hw i).2.1⟩) h
    have hm := hmax v hv
    change centralError (fun i => (centralSurvivalProfile v hv i).unitLaw) ≤ E at hm
    exact h.trans (add_le_add_left hm _)
  have hkle : N * phi 0 * |h| ≤ (C - 1) * ε * t := by
    have hcoef : N * phi 0 * |h| ≤ (N + 2) * phi 0 * |h| := by
      have := mul_nonneg (phi_pos 0).le (abs_nonneg h)
      nlinarith
    exact hcoef.trans hCshift
  have hraw' := hraw.trans (add_le_add_right hkle _)
  have hstep := mul_le_mul_of_nonneg_left hraw' (sub_nonneg.mpr ht.2.le)
  have hCsub : 0 ≤ C - 1 := by
    rw [show C - 1 = (N + 2) * phi 0 * 2 / A by dsimp [C]; ring]
    exact hfrac
  have hdrop := mul_le_of_le_one_left (mul_nonneg (mul_nonneg hCsub hε.le) ht.1.le)
    (by linarith [ht.1] : 1 - t ≤ 1)
  have htotal := mul_le_mul_of_nonneg_right hεE ht.1.le
  nlinarith [mul_pos ht.1 hE]

end Basket
