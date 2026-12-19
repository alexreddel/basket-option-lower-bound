import LeanProof.Proofs.CentralCoupling.Compactness.DropCoordinates
import LeanProof.Proofs.CentralCoupling.Compactness.Limit
import LeanProof.Proofs.CentralCoupling.Compactness.Vanishing

/-! Attainment of a positive supremum for the central put problem. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

private theorem tendsto_single_centralError_zero {m : ℕ} (hm : m = 1)
    (s : ℕ → Fin m → SurvivalProfile)
    (hMean : Tendsto (fun k => ∑ i, ∫ x, (s k i).value x ∂uniform01) atTop (𝓝 1)) :
    Tendsto (fun k => centralError (fun i => (s k i).unitLaw)) atTop (𝓝 0) := by
  subst m
  have heq (k : ℕ) : centralError (fun i => (s k i).unitLaw) =
      1 - ∫ x, (s k 0).value x ∂uniform01 := by
    have hM : (fun i : Fin 1 => (s k i).unitLaw) = fun _ => (s k 0).unitLaw := by
      funext i
      fin_cases i
      rfl
    rw [hM, centralError_one_eq_one_sub_mean, integral_unitLaw_eq_survival]
  have hM : Tendsto (fun k => ∫ x, (s k 0).value x ∂uniform01) atTop (𝓝 1) := by
    simpa only [Fin.sum_univ_one] using hMean
  have hT := (tendsto_const_nhds (x := (1 : ℝ))).sub hM
  rw [sub_self] at hT
  exact hT.congr' (Eventually.of_forall fun k => (heq k).symm)

set_option maxHeartbeats 1000000 in
/-- A positive limit of the errors of admissible scores is bounded by the error of an
admissible profile in at most the original dimension. -/
theorem exists_centralInput_of_positive_error_limit (z : ℕ → Family n)
    (hz : ∀ k, centralInput (z k)) {e : ℝ} (he : 0 < e)
    (hError : Tendsto (fun k => centralError (fun i => (centralSurvivalProfile (z k) (hz k) i).unitLaw))
      atTop (𝓝 e)) :
    ∃ m ≤ n, ∃ y : Family m, ∃ hy : centralInput y,
      e ≤ centralError (fun i => (centralSurvivalProfile y hy i).unitLaw) := by
  classical
  let s (k : ℕ) (i : Fin n) := centralSurvivalProfile (z k) (hz k) i
  obtain ⟨σ, laws, ends, hσ, _, hEnds, hSurv⟩ := survivalProfiles_subseq s
  let w (k : ℕ) := z (σ k)
  let wS (k : ℕ) := s (σ k)
  have hw (k : ℕ) : centralInput (w k) := hz (σ k)
  have hPos : ∃ i : Fin n, 0 < (ends i : ℝ) := by
    by_contra! hNone
    have hZero (i : Fin n) : (ends i : ℝ) = 0 := (hNone i).antisymm (ends i).prop.1
    have hToZero (i : Fin n) : Tendsto (fun k => endpoint (w k) i) atTop (𝓝 0) := by
      have hh := hEnds i
      rw [hZero] at hh
      exact hh
    obtain ⟨τ, hτ, hVan⟩ := exists_subseq_tendsto_centralError_zero_of_all_endpoints_vanish w hw hToZero
    have hConv := (hError.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop
    exact he.ne' (tendsto_nhds_unique hConv hVan)
  have hn : 0 < n := by obtain ⟨i, _⟩ := hPos; exact Nat.zero_lt_of_lt i.isLt
  let P := {i : Fin n // 0 < (ends i : ℝ)}
  let m := Fintype.card P
  let equiv : Fin m ≃ P := (Fintype.equivFin P).symm
  let j : Fin m ↪ Fin n := ⟨fun i => (equiv i).val, fun i₁ i₂ h => equiv.injective (Subtype.ext h)⟩
  have hJ (i : Fin m) : 0 < (ends (j i) : ℝ) := (equiv i).prop
  have hRange (i : Fin n) (hi : 0 < (ends i : ℝ)) : i ∈ range j := by
    refine ⟨equiv.symm ⟨i, hi⟩, ?_⟩
    change (equiv (equiv.symm ⟨i, hi⟩)).val = i
    simp
  have hDrop (i : Fin n) (hi : i ∉ range j) : (ends i : ℝ) = 0 :=
    (le_of_not_gt (fun hh => hi (hRange i hh))).antisymm (ends i).prop.1
  have hm0 : 0 < m := by
    obtain ⟨i, hi⟩ := hPos
    exact Nat.zero_lt_of_lt (equiv.symm ⟨i, hi⟩).isLt
  have hMeanRet := tendsto_retained_survivalMean_of_vanishing hw j ends hEnds hPos hDrop laws hSurv
  have hCompare (k : ℕ) :
      centralError (fun i => (wS k i).unitLaw) ≤ centralError (fun i => (wS k (j i)).unitLaw) :=
    centralError_le_retained (fun i => (wS k i).unitLaw) j
  have hm2 : 2 ≤ m := by
    by_contra! hLt
    have hm1 : m = 1 := by omega
    have hToZero : Tendsto (fun k => centralError (fun i => (wS k (j i)).unitLaw)) atTop (𝓝 0) :=
      tendsto_single_centralError_zero hm1 (fun k i => wS k (j i)) hMeanRet
    exact he.not_ge (le_of_tendsto_of_tendsto (hError.comp hσ.tendsto_atTop) hToZero
      (Eventually.of_forall hCompare))
  have hTend : Tendsto (fun k => total (endpoint (w k))) atTop (𝓝 (total (cubeValues ends))) := by
    unfold total
    exact tendsto_finsetSum _ fun i _ => hEnds i
  have hResidual : total (cubeValues ends) < 1 := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hTend |>.const_mul (2 : ℝ)
    have hle := le_of_tendsto_of_tendsto (hError.comp hσ.tendsto_atTop) ht
      (Eventually.of_forall fun k => centralError_le_twice_residual hn (hw k))
    linarith
  let p : Vec m := cubeValues ends ∘ j
  let q (i : Fin m) := total p - p i
  have hP (i : Fin m) : 0 < p i := hJ i
  have hQ (i : Fin m) : 0 < q i := by
    let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm2
    obtain ⟨k, hk⟩ := exists_ne i
    have hsum := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
    have hpq : p k ≤ ∑ j ∈ Finset.univ.erase i, p j :=
      Finset.single_le_sum (fun j _ => (hP j).le) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
    exact (hP k).trans_le (hpq.trans_eq (eq_sub_of_add_eq hsum))
  let below (i : Fin m) := min (p i) (q i)
  have univNonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_min_image Finset.univ below univNonempty
  let δ := below i₁ / 2
  have hδ0 : 0 < δ := half_pos (lt_min (hP i₁) (hQ i₁))
  have hBelow1 : below i₁ ≤ 1 := (min_le_left _ _).trans (ends (j i₁)).prop.2
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ0, by dsimp [δ]; linarith⟩
  have hδSmall (i : Fin m) : δ < below i :=
    (half_lt_self (lt_min (hP i₁) (hQ i₁))).trans_le (hi₁ i (Finset.mem_univ i))
  let ε := (1 - total (cubeValues ends)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hResidual)
  have hεSmall : total (cubeValues ends) < 1 - ε := by dsimp [ε]; linarith
  let v (k : ℕ) (i : Fin m) := w k (j i)
  have hPt (i : Fin m) : Tendsto (fun k => endpoint (v k) i) atTop (𝓝 (p i)) := hEnds (j i)
  have hTotRet : Tendsto (fun k => total (endpoint (v k))) atTop (𝓝 (total p)) := by
    unfold total
    exact tendsto_finsetSum _ fun i _ => hPt i
  have hCuts : ∀ᶠ k in (atTop : Filter ℕ), ∀ i, δ ≤ endpoint (v k) i ∧
      δ ≤ total (endpoint (v k)) - endpoint (v k) i := by
    apply eventually_all.2
    intro i
    have hpLt := (hδSmall i).trans_le (min_le_left _ _)
    have hqLt := (hδSmall i).trans_le (min_le_right _ _)
    have hqLim : Tendsto (fun k => total (endpoint (v k)) - endpoint (v k) i) atTop (𝓝 (q i)) :=
      hTotRet.sub (hPt i)
    filter_upwards [(hPt i).eventually (lt_mem_nhds hpLt), hqLim.eventually (lt_mem_nhds hqLt)]
      with k hpk hqk
    exact ⟨(show δ < endpoint (v k) i from hpk).le, (show δ < _ from hqk).le⟩
  have hTotalLe (k : ℕ) : total (endpoint (v k)) ≤ total (endpoint (w k)) := by
    change (∑ i, endpoint (w k) (j i)) ≤ ∑ i, endpoint (w k) i
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (Phi_pos (-(w k i 1))).le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hCuts.and (hTend.eventually (gt_mem_nhds hεSmall)))
  let τ (k : ℕ) := N + k
  have hτ : StrictMono τ := fun a b hab => Nat.add_lt_add_left hab N
  have hτN (k : ℕ) : N ≤ τ k := Nat.le_add_right N k
  obtain ⟨θ, y, hy, hθ, hNew⟩ := centralInput_subseq_of_separated_cuts_mean_limit
    (fun k => v (τ k)) (fun k i => wS (τ k) (j i)) (fun _ _ => rfl)
    (fun k i => ⟨(hw (τ k)).1 (j i) |>.2.1, (hw (τ k)).1 (j i) |>.2.2⟩)
    (fun k i => by
      have h := (hw (τ k)).2.2.1 (j i)
      change survival (w (τ k)) (j i) 0 +
        (total (endpoint (v (τ k))) - endpoint (w (τ k)) (j i)) ≤ 1
      linarith [hTotalLe (τ k)]) (hMeanRet.comp hτ.tendsto_atTop) hδ hε
    (fun k => (hN (τ k) (hτN k)).1)
    (fun k => (hTotalLe (τ k)).trans (show total (endpoint (w (τ k))) < 1 - ε from
      (hN (τ k) (hτN k)).2).le)
  have hDim : m ≤ n := by simpa using Fintype.card_le_of_injective j j.injective
  refine ⟨m, hDim, y, hy, ?_⟩
  have hOld := ((hError.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop).comp hθ.tendsto_atTop
  exact le_of_tendsto_of_tendsto hOld hNew (Eventually.of_forall fun k => hCompare (τ (θ k)))

private def centralCosts (m : ℕ) : Set ℝ :=
  {e | e = 0 ∨ ∃ z : Family m, ∃ h : centralInput z,
    e = centralError (fun i => (centralSurvivalProfile z h i).unitLaw)}

private theorem centralCosts_bddAbove (m : ℕ) : BddAbove (centralCosts m) := by
  refine ⟨1, ?_⟩
  rintro e (rfl | ⟨z, h, rfl⟩)
  · exact zero_le_one
  obtain ⟨law, _, hErr⟩ := exists_centralError (fun i => (centralSurvivalProfile z h i).unitLaw)
  rw [← hErr]
  have hInt : Integrable (cubePut (n := m)) (law : Measure (Cube m)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _
  have hBound (x : Cube m) : cubePut x ≤ 1 := by
    change max (1 - ∑ i, (x i : ℝ)) 0 ≤ 1
    exact max_le (sub_le_self _ (Finset.sum_nonneg fun i _ => (x i).prop.1)) zero_le_one
  have hi := integral_mono hInt (integrable_const (1 : ℝ)) hBound
  simpa using hi

/-- If any admissible scores in dimension at most n have a positive error, then a positive
maximum is attained in that range of dimensions. -/
theorem exists_positive_central_maximum {q : ℕ} {z : Family q} (h : centralInput z)
    (hPos : 0 < centralError (fun i => (centralSurvivalProfile z h i).unitLaw)) :
    ∃ m ≤ q, ∃ y : Family m, ∃ hy : centralInput y,
      0 < centralError (fun i => (centralSurvivalProfile y hy i).unitLaw) ∧
        ∀ d ≤ q, ∀ w : Family d, ∀ hw : centralInput w,
          centralError (fun i => (centralSurvivalProfile w hw i).unitLaw) ≤
            centralError (fun i => (centralSurvivalProfile y hy i).unitLaw) := by
  let V (k : ℕ) := sSup (centralCosts k)
  have hVle {k : ℕ} {x : ℝ} (hx : x ∈ centralCosts k) : x ≤ V k :=
    le_csSup (centralCosts_bddAbove k) hx
  obtain ⟨d, hd, hMax⟩ := Finset.exists_max_image (Finset.range (q + 1)) V
    ⟨q, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have hdq : d ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  have hv : 0 < V d := hPos.trans_le ((hVle (Or.inr ⟨z, h, rfl⟩)).trans
    (hMax q (Finset.mem_range.mpr (Nat.lt_succ_self _))))
  let b (k : ℕ) := V d - V d / ((k : ℝ) + 2)
  have hb0 (k : ℕ) : 0 < b k := by
    have hk : 1 < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp [b]
    exact sub_pos.mpr (div_lt_self hv hk)
  have hbV (k : ℕ) : b k < V d := by
    dsimp [b]
    exact sub_lt_self _ (div_pos hv (by positivity))
  have hApp (k : ℕ) : ∃ x : Family d, ∃ hx : centralInput x,
      b k < centralError (fun i => (centralSurvivalProfile x hx i).unitLaw) := by
    obtain ⟨v, hMem, hvgt⟩ := exists_lt_of_lt_csSup
      (s := centralCosts d) ⟨0, Or.inl rfl⟩ (hbV k)
    rcases hMem with rfl | ⟨x, hx, rfl⟩
    · exact (lt_irrefl _ ((hb0 k).trans hvgt)).elim
    · exact ⟨x, hx, hvgt⟩
  choose xs hx hxClose using hApp
  have hBound (k : ℕ) : centralError (fun i => (centralSurvivalProfile (xs k) (hx k) i).unitLaw) ≤ V d :=
    hVle (Or.inr ⟨xs k, hx k, rfl⟩)
  have hDen : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hDiv : Tendsto (fun k : ℕ => V d / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hDen).const_mul (V d)
  have hB : Tendsto b atTop (𝓝 (V d)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := V d)).sub hDiv
  have hErr : Tendsto (fun k => centralError (fun i => (centralSurvivalProfile (xs k) (hx k) i).unitLaw))
      atTop (𝓝 (V d)) := tendsto_of_tendsto_of_tendsto_of_le_of_le hB tendsto_const_nhds
        (fun k => (hxClose k).le) hBound
  obtain ⟨m, hm, y, hy, hY⟩ := exists_centralInput_of_positive_error_limit xs hx hv hErr
  refine ⟨m, hm.trans hdq, y, hy, hv.trans_le hY, ?_⟩
  intro k hk w hw
  exact ((hVle (Or.inr ⟨w, hw, rfl⟩)).trans (hMax k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))).trans hY

/-- A constant-sum conditional coupling has zero central error, including in the
two-coordinate case used to rule out a low-dimensional positive maximum. -/
theorem centralError_eq_zero_of_centralConclusion {z : Family n} (h : centralInput z)
    (hC : centralConclusion z) :
    centralError (fun i => (centralSurvivalProfile z h i).unitLaw) = 0 := by
  obtain ⟨law, hProb, hSum, hTail⟩ := hC
  let := hProb
  let f (y : Vec n) : Cube n := fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (y i)
  have hf : Measurable f := Measurable.of_eval fun i =>
    continuous_projIcc.measurable.comp (measurable_pi_apply i)
  let push : ProbabilityMeasure (Cube n) := ProbabilityMeasure.map ⟨law, hProb⟩ f
  have hPush : push ∈ cubeCouplings (fun i => (conditionalSurvival z h i).unitLaw) := by
    apply cubeCouplings_of_survival
    intro i x hx
    have hm : Measurable (fun y : Cube n => (y i : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply i)
    change ((Measure.map f law) ((fun y : Cube n => (y i : ℝ)) ⁻¹' Ioi x)).toReal = _
    rw [Measure.map_apply hf (measurableSet_Ioi.preimage hm)]
    have hAe : ∀ᵐ y ∂law,
        y ∈ f ⁻¹' ((fun y : Cube n => (y i : ℝ)) ⁻¹' Ioi x) ↔ y ∈ {y : Vec n | x < y i} := by
      filter_upwards [hSum] with y hy
      change x < (Set.projIcc (0 : ℝ) 1 zero_le_one (y i) : ℝ) ↔ x < y i
      simp [projIcc_of_mem zero_le_one (hy.1 i)]
    rw [measure_congr hAe]
    exact hTail i x hx
  have hCost : (∫ x, cubePut x ∂(push : Measure (Cube n))) = 0 := by
    change (∫ x, cubePut x ∂(Measure.map f law)) = 0
    rw [integral_map hf.aemeasurable cubePut.continuous.aestronglyMeasurable,
      ← integral_zero (Vec n) ℝ (μ := law)]
    apply integral_congr_ae
    filter_upwards [hSum] with y hy
    have hId : cubeValues (f y) = y := by
      funext i
      simp [cubeValues, f, projIcc_of_mem zero_le_one (hy.1 i)]
    change max (1 - total (cubeValues (f y))) 0 = 0
    simp [hId, hy.2]
  have hZero : centralError (fun i => (conditionalSurvival z h i).unitLaw) = 0 :=
    le_antisymm ((centralError_le hPush).trans_eq hCost) (centralError_nonneg _)
  rw [centralError_eq_conditional h, hZero, mul_zero]

/-- C2 and the low-dimensional cases reduce Lemma C to ruling out a positive
central maximum in dimensions at least three. -/
theorem lemmaC_of_nonpositive_central_maxima
    (hNonpos : ∀ (m : ℕ), 3 ≤ m → ∀ (y : Family m) (hy : centralInput y),
      (∀ (w : Family m) (hw : centralInput w),
        centralError (fun i => (centralSurvivalProfile w hw i).unitLaw) ≤
          centralError (fun i => (centralSurvivalProfile y hy i).unitLaw)) →
      centralError (fun i => (centralSurvivalProfile y hy i).unitLaw) ≤ 0) : LemmaC := by
  intro n _ z hz
  apply centralConclusion_of_centralError_zero hz
  by_contra! hNe
  have hPos : 0 < centralError (fun i => (centralSurvivalProfile z hz i).unitLaw) :=
    lt_of_le_of_ne (centralError_nonneg _) hNe.symm
  obtain ⟨m, hm, y, hy, hPosY, hMax⟩ := exists_positive_central_maximum hz hPos
  have hm3 : 3 ≤ m := by
    by_contra! hlt
    have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hCases with rfl | rfl | rfl
    · simpa using hy.2.2.2
    · exact not_centralInput_one y hy
    · exact hPosY.ne' (centralError_eq_zero_of_centralConclusion hy (centralConclusion_two y hy))
  exact hPosY.not_ge (hNonpos m hm3 y hy (hMax m hm))

end Basket
