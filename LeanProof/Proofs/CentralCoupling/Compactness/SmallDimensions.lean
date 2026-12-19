import LeanProof.Proofs.CentralCoupling.Marginals.Survival
import LeanProof.Proofs.Gaussian.NormalDistribution

/-! The one- and two-coordinate cases of the central coupling lemma. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

theorem continuousOn_survival {z : Family n} (h : centralInput z) (i : Fin n) :
    ContinuousOn (survival z i) (Icc (0 : ℝ) 1) :=
  continuous_Phi.comp_continuousOn (h.1 i).1.neg

theorem antitoneOn_survival {z : Family n} (h : centralInput z) (i : Fin n) :
    AntitoneOn (survival z i) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact strictMono_Phi.monotone (neg_le_neg ((h.1 i).2.1 hx hy hxy))

/-- The conditional law in Lemma C, described by its survival. -/
def conditionalSurvival (z : Family n) (h : centralInput z) (i : Fin n) : SurvivalProfile where
  value x := (survival z i x - endpoint z i) / (1 - total (endpoint z))
  continuousOn := (continuousOn_survival h i |>.sub continuousOn_const).div_const _
  antitoneOn := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (antitoneOn_survival h i hx hy hxy) _) (sub_nonneg.mpr h.2.1.le)
  nonneg := by
    intro x hx
    exact div_nonneg
      (sub_nonneg.mpr (antitoneOn_survival h i hx unitInterval.one_mem hx.2))
      (sub_nonneg.mpr h.2.1.le)
  le_one := by
    intro x hx
    refine (div_le_one (sub_pos.mpr h.2.1)).mpr ?_
    linarith [antitoneOn_survival h i unitInterval.zero_mem hx hx.1, h.2.2.1 i]

private theorem integrable_uniform_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : Integrable f uniform01 :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem ae_mem_uniform : ∀ᵐ x ∂uniform01, x ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

private theorem integral_uniform_one : (∫ _ : ℝ, (1 : ℝ) ∂uniform01) = 1 := by
  simp [uniform01, integral_const, measureReal_def, Real.volume_Ioo]

private theorem integral_uniform_reflection (f : ℝ → ℝ) :
    (∫ x, f (1 - x) ∂uniform01) = ∫ x, f x ∂uniform01 := by
  unfold uniform01
  simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_sub_left]
  simp

/-- In dimension one the mean condition in the central input is impossible. -/
theorem not_centralInput_one (z : Family 1) : ¬ centralInput z := by
  intro h
  have hCont := continuousOn_survival h 0
  have hInt := integrable_uniform_of_continuousOn hCont
  have hZero : (∫ x, 1 - survival z 0 x ∂uniform01) = 0 := by
    rw [integral_sub (integrable_const _) hInt, integral_uniform_one]
    have hmean := h.2.2.2
    rw [Fin.sum_univ_one] at hmean
    linarith
  have hPos : ∀ x, 0 < 1 - survival z 0 x := fun x =>
    sub_pos.mpr (Phi_lt_one (-(z 0 x)))
  have hEq := (integral_eq_zero_iff_of_nonneg (fun x => (hPos x).le)
    ((integrable_const (1 : ℝ)).sub hInt)).1 hZero
  have hd : ∀ᵐ _ : ℝ ∂uniform01, False := hEq.mono fun x hx => (hPos x).ne' hx
  have hMass : uniform01 univ = 1 := by simp [uniform01, Real.volume_Ioo]
  have hNo : NeBot (ae uniform01) := ae_neBot.mpr (by
    intro heq
    simp [heq] at hMass)
  exact hNo.ne (eventually_false_iff_eq_bot.mp hd)

/-- Concavity bounds the sum of a score and its reflected partner by their two endpoint sums. -/
private theorem concave_reflection_bound {f g : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g)
    (h0 : 0 ≤ f 0 + g 1) (h1 : 0 ≤ f 1 + g 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ f x + g (1 - x) := by
  have hf' := @hf.2 0 unitInterval.zero_mem 1 unitInterval.one_mem
    (1 - x) x (sub_nonneg.mpr hx.2) hx.1 (by ring)
  have hg' := @hg.2 1 unitInterval.one_mem 0 unitInterval.zero_mem
    (1 - x) x (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at hf' hg'
  calc
    0 ≤ (1 - x) * (f 0 + g 1) + x * (f 1 + g 0) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) h0) (mul_nonneg hx.1 h1)
    _ ≤ f x + g (1 - x) := by linarith

private theorem central_two_complement {z : Family 2} (h : centralInput z)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    survival z 0 x + survival z 1 (1 - x) = 1 := by
  have hEnd0 := h.2.2.1 0
  have hEnd1 := h.2.2.1 1
  simp only [total, Fin.sum_univ_two, endpoint, survival] at hEnd0 hEnd1
  have h0 : 0 ≤ z 0 0 + z 1 1 := by
    have hle : Phi (-(z 0 0)) ≤ Phi (z 1 1) := by
      rw [Phi_neg (z 1 1)] at hEnd0
      linarith
    linarith [strictMono_Phi.le_iff_le.mp hle]
  have h1 : 0 ≤ z 0 1 + z 1 0 := by
    have hle : Phi (-(z 1 0)) ≤ Phi (z 0 1) := by
      rw [Phi_neg (z 0 1)] at hEnd1
      linarith
    linarith [strictMono_Phi.le_iff_le.mp hle]
  let f := fun x => survival z 0 x + survival z 1 (1 - x)
  have hBound : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ 1 := by
    intro y hy
    have hy' := concave_reflection_bound (h.1 0).2.2 (h.1 1).2.2 h0 h1 hy
    have hle : Phi (-(z 0 y)) ≤ Phi (z 1 (1 - y)) :=
      strictMono_Phi.monotone (by linarith)
    change Phi (-(z 0 y)) + Phi (-(z 1 (1 - y))) ≤ 1
    rw [Phi_neg (z 1 (1 - y))]
    linarith
  have hRefCont : ContinuousOn (fun x => survival z 1 (1 - x)) (Icc (0 : ℝ) 1) :=
    (continuousOn_survival h 1).comp (continuousOn_const.sub continuousOn_id) fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hfCont : ContinuousOn f (Icc (0 : ℝ) 1) := (continuousOn_survival h 0).add hRefCont
  have hfInt := integrable_uniform_of_continuousOn hfCont
  have hZero : (∫ x, 1 - f x ∂uniform01) = 0 := by
    rw [integral_sub (integrable_const _) hfInt, integral_uniform_one]
    unfold f
    rw [integral_add (integrable_uniform_of_continuousOn (continuousOn_survival h 0))
      (integrable_uniform_of_continuousOn hRefCont), integral_uniform_reflection]
    have hmean := h.2.2.2
    rw [Fin.sum_univ_two] at hmean
    linarith
  have hNonneg : ∀ᵐ x ∂uniform01, 0 ≤ 1 - f x :=
    ae_mem_uniform.mono fun y hy => sub_nonneg.mpr (hBound y (Ioo_subset_Icc_self hy))
  have hAE := (integral_eq_zero_iff_of_nonneg_ae hNonneg
    ((integrable_const (1 : ℝ)).sub hfInt)).1 hZero
  have hEq : f =ᵐ[uniform01] fun _ => 1 :=
    hAE.mono fun y hy => (sub_eq_zero.mp hy).symm
  exact Measure.eqOn_Ioo_of_ae_eq volume hEq (hfCont.mono Ioo_subset_Icc_self)
    continuousOn_const hx

/-- Lemma C for two coordinates, including the claimed law and all strict survival events. -/
theorem centralConclusion_two (z : Family 2) (h : centralInput z) : centralConclusion z := by
  let s := conditionalSurvival z h 0
  let t := conditionalSurvival z h 1
  have hComplement : ∀ x ∈ Ioo (0 : ℝ) 1, s.value x + t.value (1 - x) = 1 := by
    intro x hx
    change (survival z 0 x - endpoint z 0) / (1 - total (endpoint z)) +
      (survival z 1 (1 - x) - endpoint z 1) / (1 - total (endpoint z)) = 1
    rw [← add_div, div_eq_one_iff_eq (sub_ne_zero.mpr h.2.1.ne')]
    unfold total
    rw [Fin.sum_univ_two]
    linarith [central_two_complement h hx]
  obtain ⟨law, hProb, hSum, hTail⟩ := s.exists_reflected_joint t hComplement
  refine ⟨law, hProb, hSum, fun i x hx => ?_⟩
  fin_cases i
  · exact (hTail x hx).1
  · exact (hTail x hx).2

/-- Concavity propagates divergence at the right endpoint to every subsequent point
after any location at which the profiles are eventually bounded below. -/
theorem tendsto_score_atTop_of_endpoint {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ConcaveOn ℝ (Icc (0 : ℝ) 1) (f i))
    (hEnd : Tendsto (fun i => f i 1) l atTop) {a x L : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hax : a < x) (hx : x ≤ 1)
    (hLower : ∀ᶠ i in l, L ≤ f i a) : Tendsto (fun i => f i x) l atTop := by
  let w := (x - a) / (1 - a)
  have hw0 : 0 < w := div_pos (sub_pos.mpr hax) (sub_pos.mpr ha.2)
  have hw1 : w ≤ 1 := (div_le_one (sub_pos.mpr ha.2)).mpr (sub_le_sub_right hx _)
  have hw : (1 - w) * a + w = x := by
    dsimp [w]
    field_simp [sub_ne_zero.mpr ha.2.ne']
    ring
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [hLower, tendsto_atTop.mp hEnd ((B - (1 - w) * L) / w)] with i hi hB
  have hChord := @(hf i).2 a (Ico_subset_Icc_self ha) 1 unitInterval.one_mem
    (1 - w) w (sub_nonneg.mpr hw1) hw0.le (by ring)
  simp only [smul_eq_mul, mul_one, hw] at hChord
  have hLo := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hw1)
  have hHi := (div_le_iff₀ hw0).mp hB
  linarith

theorem tendsto_survival_zero_of_endpoint {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ConcaveOn ℝ (Icc (0 : ℝ) 1) (f i))
    (hEnd : Tendsto (fun i => f i 1) l atTop) {a x L : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hax : a < x) (hx : x ≤ 1)
    (hLower : ∀ᶠ i in l, L ≤ f i a) : Tendsto (fun i => Phi (-(f i x))) l (𝓝 0) :=
  tendsto_Phi_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_score_atTop_of_endpoint hf hEnd ha hax hx hLower))

/-- If the endpoint mass vanishes in the limit, an interior limiting survival below one
forces every later survival to tend to zero. In particular only one interior position
can have a limit strictly between zero and one. -/
theorem tendsto_survival_zero_of_vanishing_endpoint
    {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ConcaveOn ℝ (Icc (0 : ℝ) 1) (f i))
    (hEnd : Tendsto (fun i => Phi (-(f i 1))) l (𝓝 0))
    {a x v : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hax : a < x) (hx : x ≤ 1)
    (hAt : Tendsto (fun i => Phi (-(f i a))) l (𝓝 v)) (hv : v < 1) :
    Tendsto (fun i => Phi (-(f i x))) l (𝓝 0) := by
  have hScore : Tendsto (fun i => f i 1) l atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [hEnd.eventually (gt_mem_nhds (Phi_pos (-B)))] with i hi
    have hb : Phi (-(f i 1)) < Phi (-B) := hi
    have := strictMono_Phi.lt_iff_lt.mp hb
    linarith
  let w := (max v 0 + 1) / 2
  have hw : w ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [w]
      linarith [le_max_right v 0]
    · have : max v 0 < 1 := max_lt hv zero_lt_one
      dsimp [w]
      linarith
  have hvw : v < w := by
    dsimp [w]
    linarith [le_max_left v 0]
  have hLower : ∀ᶠ i in l, -Z w ≤ f i a := by
    filter_upwards [hAt.eventually (gt_mem_nhds hvw)] with i hi
    have hb : Phi (-(f i a)) < w := hi
    rw [← Phi_Z hw] at hb
    have := strictMono_Phi.lt_iff_lt.mp hb
    linarith
  exact tendsto_survival_zero_of_endpoint hf hScore ha hax hx hLower

end Basket
