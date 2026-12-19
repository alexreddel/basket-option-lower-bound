import LeanProof.Proofs.CentralCoupling.Compactness.ScoreLimit
import LeanProof.Proofs.CentralCoupling.Marginals.Lipschitz

/-! Compactness for central scores with uniformly separated endpoint cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

theorem centralInput_subseq_of_separated_cuts_mean_limit (zs : ℕ → Family n)
    (s : ℕ → Fin n → SurvivalProfile)
    (hs : ∀ k i, (s k i).value = survival (zs k) i)
    (hShapes : ∀ k i, MonotoneOn (zs k i) (Icc (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (zs k i))
    (hSlack0 : ∀ k i, survival (zs k) i 0 + (total (endpoint (zs k)) - endpoint (zs k) i) ≤ 1)
    (hMeans0 : Tendsto (fun k => ∑ i, ∫ x, survival (zs k) i x ∂uniform01) atTop (𝓝 1))
    {δ ε : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hCuts : ∀ k i, δ ≤ endpoint (zs k) i ∧ δ ≤ total (endpoint (zs k)) - endpoint (zs k) i)
    (hTotal : ∀ k, total (endpoint (zs k)) ≤ 1 - ε) :
    ∃ (σ : ℕ → ℕ) (z : Family n), ∃ hz : centralInput z, StrictMono σ ∧
      Tendsto (fun k => centralError (fun i => (s (σ k) i).unitLaw))
        atTop (𝓝 (centralError (fun i => (centralSurvivalProfile z hz i).unitLaw))) := by
  obtain ⟨σ, laws, ends, hσ, _, hEnds, hSurv⟩ := survivalProfiles_subseq s
  let L := min (Z δ) (-Z δ)
  let U := max (Z δ) (-Z δ)
  have hBound : ∀ᶠ k in (atTop : Filter ℕ), ∀ i x, x ∈ Icc (0 : ℝ) 1 → zs (σ k) i x ∈ Icc L U :=
    Eventually.of_forall (fun k i x hx => by
      have hLo := (s (σ k) i).antitoneOn hx unitInterval.one_mem hx.2
      have hHi := (s (σ k) i).antitoneOn unitInterval.zero_mem hx hx.1
      rw [hs] at hLo hHi
      have hlo : δ ≤ Phi (-(zs (σ k) i x)) := (hCuts (σ k) i).1.trans hLo
      have hhi : Phi (-(zs (σ k) i x)) ≤ 1 - δ := by
        change survival (zs (σ k)) i x ≤ 1 - δ
        linarith [hSlack0 (σ k) i, (hCuts (σ k) i).2]
      rw [Phi_neg] at hhi
      have hh : δ ≤ Phi (zs (σ k) i x) := by linarith
      rw [← Phi_Z hδ] at hh hlo
      exact ⟨(min_le_left _ _).trans (strictMono_Phi.le_iff_le.mp hh),
        (by linarith [strictMono_Phi.le_iff_le.mp hlo] : zs (σ k) i x ≤ -Z δ).trans (le_max_right _ _)⟩)
  obtain ⟨l, f, hl, hLim, hShape⟩ := exists_pointwise_score_limit
    ((min_le_left _ _).trans (le_max_left _ _)) hBound
    (fun k i => hShapes (σ k) i)
  choose z hzCont hzMono hzConc hzAway hz0 using fun i =>
    exists_continuous_score_of_monotone_concave (hShape i).1 (hShape i).2
  have hPhi (i : Fin n) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun k => survival (zs (σ k)) i x) (l : Filter ℕ) (𝓝 (survival f i x)) :=
    continuous_Phi.continuousAt.tendsto.comp (hLim i x hx).neg
  have hEndSeq (i : Fin n) : Tendsto (fun k => endpoint (zs (σ k)) i) atTop (𝓝 (ends i : ℝ)) := by
    have he := hEnds i
    simp_rw [hs] at he
    exact he
  have hEnd (i : Fin n) : survival f i 1 = (ends i : ℝ) :=
    tendsto_nhds_unique (hPhi i 1 unitInterval.one_mem) ((hEndSeq i).mono_left hl)
  have hEnd' (i : Fin n) : endpoint z i = (ends i : ℝ) := by
    change Phi (-(z i 1)) = _
    rw [hzAway i 1 ⟨zero_lt_one, le_rfl⟩]
    exact hEnd i
  have hEndSum : Tendsto (fun k => total (endpoint (zs (σ k)))) (l : Filter ℕ)
      (𝓝 (total (endpoint z))) := by
    unfold total
    exact tendsto_finsetSum _ fun i _ => by
      rw [hEnd']
      exact (hEndSeq i).mono_left hl
  have hTot : total (endpoint z) < 1 :=
    (le_of_tendsto hEndSum (Eventually.of_forall fun k => hTotal (σ k))).trans_lt (sub_lt_self _ hε)
  have hSlack (i : Fin n) : survival z i 0 + (total (endpoint z) - endpoint z i) ≤ 1 := by
    have hS0 : survival z i 0 ≤ survival f i 0 := strictMono_Phi.monotone (neg_le_neg (hz0 i))
    have hTerm : Tendsto (fun k => endpoint (zs (σ k)) i) (l : Filter ℕ) (𝓝 (endpoint z i)) := by
      rw [hEnd']
      exact (hEndSeq i).mono_left hl
    have hRaw : survival f i 0 + (total (endpoint z) - endpoint z i) ≤ 1 :=
      le_of_tendsto ((hPhi i 0 unitInterval.zero_mem).add (hEndSum.sub hTerm))
        (Eventually.of_forall fun k => hSlack0 (σ k) i)
    linarith
  have hEq (i : Fin n) : unitMeasureSurvival (laws i) =ᵐ[uniform01] survival z i := by
    filter_upwards [hSurv i, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hxI
    have ht := hPhi i x (Ioo_subset_Icc_self hxI)
    simp_rw [hs] at hx
    have heq := tendsto_nhds_unique (hx.mono_left hl) ht
    change unitMeasureSurvival (laws i) x = Phi (-(z i x))
    rw [hzAway i x ⟨hxI.1, hxI.2.le⟩]
    exact heq
  have hL1 (i : Fin n) : Tendsto (fun k => ∫ x, |survival (zs (σ k)) i x - survival z i x| ∂uniform01)
      atTop (𝓝 0) := by
    apply (tendsto_integral_abs_survival_sub_of_ae (fun k => s (σ k) i) (laws i) (hSurv i)).congr'
    apply Eventually.of_forall
    intro k
    apply integral_congr_ae
    filter_upwards [hEq i] with x hx
    change |(s (σ k) i).value x - unitMeasureSurvival (laws i) x| = _
    rw [hs, hx]
  have hL1sum := tendsto_finsetSum Finset.univ (fun i _ => hL1 i)
  simp only [Finset.sum_const_zero] at hL1sum
  have hMean (i : Fin n) : Tendsto (fun k => ∫ x, survival (zs (σ k)) i x ∂uniform01)
      atTop (𝓝 (∫ x, survival z i x ∂uniform01)) := by
    have hNew : Integrable (survival z i) uniform01 :=
      (continuous_Phi.comp_continuousOn (hzCont i).neg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ (hL1 i)
    intro k
    have hOld : Integrable (survival (zs (σ k)) i) uniform01 := by
      rw [← hs]
      exact (s (σ k) i).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [Real.dist_eq, ← integral_sub hOld hNew]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x =>
      survival (zs (σ k)) i x - survival z i x) (μ := uniform01)
  have hMeans := tendsto_finsetSum Finset.univ (fun i _ => hMean i)
  have hMeanEq : (∑ i, ∫ x, survival z i x ∂uniform01) = 1 := by
    apply tendsto_nhds_unique hMeans
    exact hMeans0.comp hσ.tendsto_atTop
  have hz : centralInput z := ⟨fun i => ⟨hzCont i, hzMono i, hzConc i⟩, hTot, hSlack, hMeanEq⟩
  refine ⟨σ, z, hz, hσ, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hL1sum
  intro k
  rw [Real.dist_eq]
  have hLip := abs_centralError_sub_le (s (σ k)) (centralSurvivalProfile z hz)
  simpa only [hs, centralSurvivalProfile] using hLip

theorem centralInput_subseq_of_separated_cuts (zs : ℕ → Family n) (hs : ∀ k, centralInput (zs k))
    {δ ε : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hCuts : ∀ k i, δ ≤ endpoint (zs k) i ∧ δ ≤ total (endpoint (zs k)) - endpoint (zs k) i)
    (hTotal : ∀ k, total (endpoint (zs k)) ≤ 1 - ε) :
    ∃ (σ : ℕ → ℕ) (z : Family n), ∃ hz : centralInput z, StrictMono σ ∧
      Tendsto (fun k => centralError (fun i => (centralSurvivalProfile (zs (σ k)) (hs (σ k)) i).unitLaw))
        atTop (𝓝 (centralError (fun i => (centralSurvivalProfile z hz i).unitLaw))) :=
  centralInput_subseq_of_separated_cuts_mean_limit zs (fun k => centralSurvivalProfile (zs k) (hs k))
    (fun _ _ => rfl) (fun k i => ⟨(hs k).1 i |>.2.1, (hs k).1 i |>.2.2⟩)
    (fun k => (hs k).2.2.1)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hs k).2.2.2.symm))
    hδ hε hCuts hTotal

/-- The central put error goes to zero when the total endpoint mass tends to one. -/
theorem centralError_le_twice_residual {z : Family n} (hn : 0 < n) (h : centralInput z) :
    centralError (fun i => (centralSurvivalProfile z h i).unitLaw) ≤
      2 * (1 - total (endpoint z)) := by
  let s (i : Fin n) := centralSurvivalProfile z h i
  let r := 1 - total (endpoint z)
  let i₀ : Fin n := ⟨0, hn⟩
  let p (i : Fin n) := endpoint z i + if i = i₀ then r else 0
  have hr : 0 ≤ r := sub_nonneg.mpr h.2.1.le
  have hp₀ (i : Fin n) : 0 ≤ p i := add_nonneg (Phi_pos (-(z i 1))).le (by
    split_ifs <;> positivity)
  have hpSum : total p = 1 := by
    unfold total p
    rw [Finset.sum_add_distrib]
    simp [r, total]
  have hp₁ (i : Fin n) : p i ≤ 1 := by
    rw [← hpSum]
    exact Finset.single_le_sum (fun j _ => hp₀ j) (Finset.mem_univ i)
  let t (i : Fin n) : SurvivalProfile :=
    ⟨fun _ => p i, continuousOn_const, fun _ _ _ _ _ => le_rfl,
      fun _ _ => hp₀ i, fun _ _ => hp₁ i⟩
  have hZero : centralError (fun i => (t i).unitLaw) = 0 :=
    centralError_eq_zero_of_constant_survivals t p ⟨hp₀, hpSum.le⟩ hpSum (fun _ _ _ => rfl)
  have hpExtra (i : Fin n) : endpoint z i ≤ p i := by
    dsimp [p]
    split_ifs <;> linarith
  have hInt₁ (i : Fin n) : Integrable ((s i).value) uniform01 :=
    ((s i).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hIntOne (a : ℝ) : (∫ _ : ℝ, a ∂uniform01) = a := by
    simp [uniform01, measureReal_def, Real.volume_Ioo]
  have hBound (i : Fin n) : (∫ x, |(s i).value x - (t i).value x| ∂uniform01) ≤
      ((∫ x, (s i).value x ∂uniform01) - endpoint z i) + (p i - endpoint z i) := by
    have hAE : ∀ᵐ x ∂uniform01,
        |(s i).value x - (t i).value x| ≤ ((s i).value x - endpoint z i) + (p i - endpoint z i) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      have hS : endpoint z i ≤ (s i).value x :=
        antitoneOn_survival h i (Ioo_subset_Icc_self hx) unitInterval.one_mem hx.2.le
      change |(s i).value x - p i| ≤ _
      rw [abs_le]
      constructor <;> linarith [hpExtra i]
    have hIntLeft : Integrable (fun x => |(s i).value x - (t i).value x|) uniform01 :=
      (hInt₁ i |>.sub (integrable_const (p i))).abs
    have hIntRight := ((hInt₁ i).sub (integrable_const (endpoint z i))).add
      (integrable_const (p i - endpoint z i))
    have hi := integral_mono_ae hIntLeft hIntRight hAE
    change (∫ x, |(s i).value x - (t i).value x| ∂uniform01) ≤
      ∫ x, ((s i).value x - endpoint z i) + (p i - endpoint z i) ∂uniform01 at hi
    rw [integral_add (f := fun x => (s i).value x - endpoint z i)
      (g := fun _ => p i - endpoint z i) ((hInt₁ i).sub (integrable_const _)) (integrable_const _),
      integral_sub (f := (s i).value) (g := fun _ => endpoint z i) (hInt₁ i) (integrable_const _),
      hIntOne, hIntOne] at hi
    exact hi
  have hClose := abs_centralError_sub_le s t
  rw [hZero, sub_zero] at hClose
  refine ((le_abs_self _).trans hClose).trans ((Finset.sum_le_sum fun i _ => hBound i).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  change (∑ i, ∫ x, survival z i x ∂uniform01) - total (endpoint z) +
    (total p - total (endpoint z)) = _
  rw [h.2.2.2, hpSum]
  ring

end Basket
