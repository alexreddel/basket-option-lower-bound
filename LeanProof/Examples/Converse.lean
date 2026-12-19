import LeanProof.Proofs.Ranks.SmallDimension
import LeanProof.Proofs.Ranks.Quantiles
import LeanProof.Proofs.Finance.LognormalMarginals

/-! Scope of the lower-bound formula for pairs. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Basket

private theorem reflect_Ioo (a b : ℝ) :
    (fun u : ℝ => 1 - u) ⁻¹' Ioo a b = Ioo (1 - b) (1 - a) := by
  ext u
  change (a < 1 - u ∧ 1 - u < b) ↔ (1 - b < u ∧ u < 1 - a)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem reflect_uniform : MeasurePreserving (fun u : ℝ => 1 - u) uniform01 uniform01 := by
  have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
  simpa [uniform01, reflect_Ioo] using h

/-- Holdings sampled with opposite ranks. -/
def oppositeHoldings (Q : Family 2) (u : ℝ) : Vec 2 := ![Q 0 u, Q 1 (1 - u)]

/-- The opposite-rank joint law of a pair of quantiles. -/
def oppositeLaw (Q : Family 2) : Measure (Vec 2) := Measure.map (oppositeHoldings Q) uniform01

theorem measurable_oppositeHoldings {Q : Family 2} (hQ : rankInput Q) :
    Measurable (oppositeHoldings Q) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact (hQ 0).1
  · exact (hQ 1).1.comp reflect_uniform.measurable

theorem couples_oppositeLaw {Q : Family 2} (hQ : rankInput Q) : couples Q (oppositeLaw Q) := by
  have hm := measurable_oppositeHoldings hQ
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 uniform01_probability, ?_⟩
  intro i
  rw [oppositeLaw, Measure.map_map (measurable_pi_apply i) hm]
  fin_cases i
  · rfl
  · change Measure.map (Q 1 ∘ fun u : ℝ => 1 - u) uniform01 = _
    rw [← Measure.map_map (hQ 1).1 reflect_uniform.measurable, reflect_uniform.map_eq]
    rfl

private theorem integrable_oppositeSum {Q : Family 2} (hQ : rankInput Q) :
    Integrable (fun u => Q 0 u + Q 1 (1 - u)) uniform01 :=
  (hQ 0).2.2.add (reflect_uniform.integrable_comp_of_integrable (hQ 1).2.2)

theorem call_oppositeLaw {Q : Family 2} (hQ : rankInput Q) (K : ℝ) :
    call (oppositeLaw Q) K = ∫ u, max (Q 0 u + Q 1 (1 - u) - K) 0 ∂uniform01 := by
  unfold call oppositeLaw
  have hm : Measurable (fun x : Vec 2 => max (total x - K) 0) := by unfold total; fun_prop
  rw [integral_map (measurable_oppositeHoldings hQ).aemeasurable hm.aestronglyMeasurable]
  simp [oppositeHoldings, total, Fin.sum_univ_two]

private theorem lintegral_call_eq_intersections (μ : Measure (Vec 2)) [IsProbabilityMeasure μ]
    (K : ℝ) :
    (∫⁻ x, ENNReal.ofReal (max (total x - K) 0) ∂μ) =
      ∫⁻ t : ℝ, μ ({x : Vec 2 | t < x 0} ∩ {x : Vec 2 | K - t < x 1}) := by
  let H (x : Vec 2) (t : ℝ) : ℝ≥0∞ :=
    (Ioo (K - x 1) (x 0)).indicator (fun _ => 1) t
  have hmeas : Measurable (Function.uncurry H) := by
    have hset : MeasurableSet {p : Vec 2 × ℝ | K - p.1 1 < p.2 ∧ p.2 < p.1 0} :=
      (measurableSet_lt (measurable_const.sub ((measurable_pi_apply 1).comp measurable_fst))
        measurable_snd).inter (measurableSet_lt measurable_snd ((measurable_pi_apply 0).comp measurable_fst))
    have hEq : Function.uncurry H =
        ({p : Vec 2 × ℝ | K - p.1 1 < p.2 ∧ p.2 < p.1 0}).indicator (fun _ => 1) := by
      ext p
      simp [Function.uncurry, H, indicator, mem_Ioo]
    rw [hEq]
    exact measurable_const.indicator hset
  have hleft (x : Vec 2) : (∫⁻ t : ℝ, H x t) = ENNReal.ofReal (max (total x - K) 0) := by
    have he : total x - K = x 0 - (K - x 1) := by
      rw [total, Fin.sum_univ_two]
      ring
    rw [he]
    simp [H, lintegral_indicator measurableSet_Ioo, Measure.restrict_apply MeasurableSet.univ,
      Real.volume_Ioo, ENNReal.ofReal_max]
  have hright (t : ℝ) : (∫⁻ x, H x t ∂μ) =
      μ ({x : Vec 2 | t < x 0} ∩ {x : Vec 2 | K - t < x 1}) := by
    let S := {x : Vec 2 | t < x 0} ∩ {x : Vec 2 | K - t < x 1}
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_lt measurable_const (measurable_pi_apply 1))
    have he : (fun x => H x t) = S.indicator (fun _ => 1) := by
      ext x
      have hlt : K - x 1 < t ↔ K - t < x 1 := by constructor <;> intro h <;> linarith
      simp [H, S, indicator, mem_Ioo, hlt, and_comm]
    rw [he, lintegral_indicator hS, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, one_mul]
  simp_rw [← hleft]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  simp_rw [hright]

private theorem call_eq_lintegral_intersections (μ : Measure (Vec 2)) [IsProbabilityMeasure μ]
    (K : ℝ) :
    call μ K = (∫⁻ t : ℝ, μ ({x : Vec 2 | t < x 0} ∩ {x : Vec 2 | K - t < x 1})).toReal := by
  unfold call
  have hm : Measurable (fun x : Vec 2 => max (total x - K) 0) := by unfold total; fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x : Vec 2 => max (total x - K) 0)
    (Eventually.of_forall fun _ => le_max_right _ _) hm.aestronglyMeasurable,
    lintegral_call_eq_intersections]

private theorem oppositeLaw_intersections_le {Q : Family 2} (hQ : rankInput Q)
    {μ : Measure (Vec 2)} (hμ : couples Q μ) (K t : ℝ) :
    oppositeLaw Q ({x : Vec 2 | t < x 0} ∩ {x : Vec 2 | K - t < x 1}) ≤
      μ ({x : Vec 2 | t < x 0} ∩ {x : Vec 2 | K - t < x 1}) := by
  let E := {x : Vec 2 | t < x 0}
  let F := {x : Vec 2 | K - t < x 1}
  let ν := oppositeLaw Q
  let := hμ.1
  let := (couples_oppositeLaw hQ).1
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hF : MeasurableSet F := measurableSet_lt measurable_const (measurable_pi_apply 1)
  have heE : ν E = μ E := by
    have h := ((couples_oppositeLaw hQ).2 0).trans (hμ.2 0).symm
    change ν ((fun x : Vec 2 => x 0) ⁻¹' Ioi t) = μ ((fun x : Vec 2 => x 0) ⁻¹' Ioi t)
    rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi, h,
      Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]
  have heF : ν F = μ F := by
    have h := ((couples_oppositeLaw hQ).2 1).trans (hμ.2 1).symm
    change ν ((fun x : Vec 2 => x 1) ⁻¹' Ioi (K - t)) = μ ((fun x : Vec 2 => x 1) ⁻¹' Ioi (K - t))
    rw [← Measure.map_apply (measurable_pi_apply 1) measurableSet_Ioi, h,
      Measure.map_apply (measurable_pi_apply 1) measurableSet_Ioi]
  let I := Ioo (0 : ℝ) 1
  let X := oppositeHoldings Q
  have hX := measurable_oppositeHoldings hQ
  change ν (E ∩ F) ≤ μ (E ∩ F)
  by_cases hx : (X ⁻¹' (E ∩ F) ∩ I).Nonempty
  · obtain ⟨u, hu, huI⟩ := hx
    have he : X ⁻¹' (E ∪ F) ∩ I = I := by
      refine inter_eq_right.2 fun v hv => ?_
      change (t < Q 0 v) ∨ (K - t < Q 1 (1 - v))
      have hu₁ : t < Q 0 u := hu.1
      have hu₂ : K - t < Q 1 (1 - u) := hu.2
      rcases le_total u v with huv | hvu
      · exact Or.inl (hu₁.trans_le ((hQ 0).2.1 huI hv huv))
      · have huI' : 1 - u ∈ I := ⟨sub_pos.mpr huI.2, by linarith [huI.1]⟩
        have hvI' : 1 - v ∈ I := ⟨sub_pos.mpr hv.2, by linarith [hv.1]⟩
        exact Or.inr (hu₂.trans_le ((hQ 1).2.1 huI' hvI' (sub_le_sub_left hvu 1)))
    have hνU : ν (E ∪ F) = 1 := by
      change Measure.map X uniform01 (E ∪ F) = 1
      rw [Measure.map_apply hX (hE.union hF), uniform01,
        Measure.restrict_apply ((hE.union hF).preimage hX), he, Real.volume_Ioo]
      norm_num
    have hν := measure_union_add_inter (μ := ν) E hF
    have hμ' := measure_union_add_inter (μ := μ) E hF
    rw [hνU, heE, heF, ← hμ'] at hν
    have hle : μ (E ∪ F) ≤ 1 := (measure_mono (subset_univ _)).trans (by simp)
    exact (ENNReal.add_le_add_iff_left (by simp : (1 : ℝ≥0∞) ≠ ∞)).1
      (hν.le.trans (add_le_add_left hle _))
  · have he := Set.not_nonempty_iff_eq_empty.1 hx
    change Measure.map X uniform01 (E ∩ F) ≤ _
    rw [Measure.map_apply hX (hE.inter hF), uniform01,
      Measure.restrict_apply ((hE.inter hF).preimage hX), he, measure_empty]
    exact zero_le

/-- Opposite ranks minimize calls for every integrable pair, without a score-convexity hypothesis. -/
theorem oppositeLaw_minimizes_call {Q : Family 2} (hQ : rankInput Q)
    {μ : Measure (Vec 2)} (hμ : couples Q μ) (K : ℝ) : call (oppositeLaw Q) K ≤ call μ K := by
  let := hμ.1
  let := (couples_oppositeLaw hQ).1
  rw [call_eq_lintegral_intersections, call_eq_lintegral_intersections]
  have hle := lintegral_mono (μ := volume) (oppositeLaw_intersections_le hQ hμ K)
  apply ENNReal.toReal_mono _ hle
  have hi (i : Fin 2) : Integrable (fun x : Vec 2 => x i) μ := by
    apply (integrable_map_measure measurable_id.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1
    rw [hμ.2 i]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (hQ i).1.aemeasurable).2
      (hQ i).2.2
  have htot : Integrable total μ := by
    change Integrable (fun x : Vec 2 => ∑ i, x i) μ
    exact integrable_finsetSum Finset.univ fun i _ => hi i
  have hint : Integrable (fun x : Vec 2 => max (total x - K) 0) μ := by
    exact (htot.sub (integrable_const K)).pos_part
  rw [← lintegral_call_eq_intersections μ K]
  exact hint.lintegral_lt_top.ne


private theorem integral_reflected_Ioo {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    (∫ u in Ioo a b, f (1 - u)) = ∫ u in Ioo (1 - b) (1 - a), f u := by
  have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (s := Ioo (1 - b) (1 - a)) measurableSet_Ioo
  rw [reflect_Ioo, show 1 - (1 - a) = a by ring, show 1 - (1 - b) = b by ring] at h
  rw [← integral_map h.aemeasurable hf.aestronglyMeasurable, h.map_eq]

/-- For two holdings the objective integrates the opposite-rank payoff argument on the two tails. -/
theorem two_objective_eq_indicator {Q : Family 2} (hQ : rankInput Q) {p : Vec 2}
    (hp : feasible p) (K : ℝ) :
    cutObjective Q K p = ∫ u, (Ioo 0 (p 1) ∪ Ioo (1 - p 0) 1).indicator
      (fun u => Q 0 u + Q 1 (1 - u) - K) u ∂uniform01 := by
  let a := p 1
  let b := 1 - p 0
  let A (u : ℝ) := Q 0 u + Q 1 (1 - u)
  have ha : 0 ≤ a := hp.1 1
  have hb : b ≤ 1 := sub_le_self _ (hp.1 0)
  have hab : a ≤ b := by
    have htotal : total p = p 0 + p 1 := Fin.sum_univ_two _
    linarith [hp.2]
  have hA := integrable_oppositeSum hQ
  have hF : Integrable (fun u => A u - K) uniform01 := hA.sub (integrable_const K)
  have hleft : Ioo 0 a ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl (hab.trans hb)
  have hright : Ioo b 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (ha.trans hab) le_rfl
  have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ioo b 1) :=
    Set.disjoint_left.mpr fun x h₁ h₂ => h₁.2.not_ge (hab.trans h₂.1.le)
  have hL : uniform01.restrict (Ioo 0 a) = volume.restrict (Ioo 0 a) :=
    Measure.restrict_restrict_of_subset hleft
  have hR : uniform01.restrict (Ioo b 1) = volume.restrict (Ioo b 1) :=
    Measure.restrict_restrict_of_subset hright
  have hAiL : Integrable A (volume.restrict (Ioo 0 a)) := hL ▸ hA.mono_measure Measure.restrict_le_self
  have hAiR : Integrable A (volume.restrict (Ioo b 1)) := hR ▸ hA.mono_measure Measure.restrict_le_self
  have hLc : IsFiniteMeasure (volume.restrict (Ioo 0 a)) := hL ▸ inferInstanceAs
    (IsFiniteMeasure (uniform01.restrict (Ioo 0 a)))
  have hRc : IsFiniteMeasure (volume.restrict (Ioo b 1)) := hR ▸ inferInstanceAs
    (IsFiniteMeasure (uniform01.restrict (Ioo b 1)))
  change cutObjective Q K p = ∫ u, (Ioo 0 a ∪ Ioo b 1).indicator (fun u => A u - K) u ∂uniform01
  rw [integral_indicator (measurableSet_Ioo.union measurableSet_Ioo)]
  rw [setIntegral_union hdisj measurableSet_Ioo hF.integrableOn hF.integrableOn, hL, hR,
    integral_sub hAiL (integrable_const K), integral_sub hAiR (integrable_const K)]
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
    Real.volume_real_Ioo_of_le ha, Real.volume_real_Ioo_of_le hb, sub_zero]
  have hq₁ := (hQ 1).2.2
  have hq : Integrable (fun u => Q 1 (1 - u)) uniform01 :=
    reflect_uniform.integrable_comp_of_integrable hq₁
  unfold A
  rw [integral_add ((hQ 0).2.2.mono_measure (Measure.restrict_mono hleft le_rfl))
    (hq.mono_measure (Measure.restrict_mono hleft le_rfl)),
    integral_add ((hQ 0).2.2.mono_measure (Measure.restrict_mono hright le_rfl))
    (hq.mono_measure (Measure.restrict_mono hright le_rfl)),
    integral_reflected_Ioo (hQ 1).1, integral_reflected_Ioo (hQ 1).1,
    objective_eq_tails hQ K hp, Fin.sum_univ_two]
  have htotal : total p = p 0 + p 1 := Fin.sum_univ_two _
  rw [htotal]
  simp only [a, b, sub_zero, sub_self, add_sub_cancel_left, add_sub_cancel_right,
    sub_sub_cancel]
  ring

private theorem integral_lt_of_wrong_sign {A : ℝ → ℝ} (hA : Integrable A uniform01)
    {a b K δ l r : ℝ}
    (hδ : 0 < δ) (hI : Ioo l r ⊆ Ioo (0 : ℝ) 1) (hlr : l < r)
    (hwrong : ∀ u ∈ Ioo l r,
      (u ∈ Ioo 0 a ∪ Ioo b 1 ∧ A u ≤ K - δ) ∨
      (u ∉ Ioo 0 a ∪ Ioo b 1 ∧ K + δ ≤ A u)) :
    (∫ u, (Ioo 0 a ∪ Ioo b 1).indicator (fun u => A u - K) u ∂uniform01) <
      ∫ u, max (A u - K) 0 ∂uniform01 := by
  let T := Ioo 0 a ∪ Ioo b 1
  let I := Ioo l r
  let f (u : ℝ) := A u - K
  have hi : Integrable f uniform01 := hA.sub (integrable_const K)
  have ht : MeasurableSet T := measurableSet_Ioo.union measurableSet_Ioo
  have hI₁ : MeasurableSet I := measurableSet_Ioo
  have hpos : 0 < ∫ u, I.indicator (fun _ => δ) u ∂uniform01 := by
    rw [integral_indicator hI₁, integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
      Measure.real, uniform01, Measure.restrict_apply hI₁, inter_eq_left.mpr hI, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlr.le)]
    exact mul_pos (sub_pos.mpr hlr) hδ
  have hm : (fun u => I.indicator (fun _ => δ) u) ≤ fun u => max (f u) 0 - T.indicator f u := by
    intro u
    change I.indicator (fun _ => δ) u ≤ max (f u) 0 - T.indicator f u
    by_cases hu : u ∈ I
    · rcases hwrong u hu with h | h
      · rw [indicator_of_mem hu, indicator_of_mem h.1, max_eq_right (by dsimp [f]; linarith [h.2])]
        dsimp [f]
        linarith [h.2]
      · rw [indicator_of_mem hu, indicator_of_notMem h.1, max_eq_left (by dsimp [f]; linarith [h.2])]
        dsimp [f]
        linarith [h.2]
    · rw [indicator_of_notMem hu]
      by_cases hut : u ∈ T
      · rw [indicator_of_mem hut]
        exact sub_nonneg.mpr (le_max_left _ _)
      · rw [indicator_of_notMem hut, sub_zero]
        exact le_max_right _ _
  have hmax : Integrable (fun u => max (f u) 0) uniform01 := hi.pos_part
  have hti := hi.indicator ht
  have he := integral_mono ((integrable_const δ).indicator hI₁) (hmax.sub hti) hm
  change (∫ u, I.indicator (fun _ => δ) u ∂uniform01) ≤
    ∫ u, max (f u) 0 - T.indicator f u ∂uniform01 at he
  rw [integral_sub hmax hti] at he
  exact sub_pos.mp (hpos.trans_le he)

/-- Three separated sign intervals force strict inequality for every two-tail cut. -/
theorem objective_lt_oppositeLaw_of_three_signs {Q : Family 2} (hQ : rankInput Q)
    {K δ l₀ l₁ m₀ m₁ r₀ r₁ : ℝ}
    (hδ : 0 < δ) (h0 : 0 ≤ l₀) (hl : l₀ < l₁) (hlm : l₁ ≤ m₀)
    (hm : m₀ < m₁) (hmr : m₁ ≤ r₀) (hr : r₀ < r₁) (h1 : r₁ ≤ 1)
    (hleft : ∀ u ∈ Ioo l₀ l₁, Q 0 u + Q 1 (1 - u) ≤ K - δ)
    (hmiddle : ∀ u ∈ Ioo m₀ m₁, K + δ ≤ Q 0 u + Q 1 (1 - u))
    (hright : ∀ u ∈ Ioo r₀ r₁, Q 0 u + Q 1 (1 - u) ≤ K - δ)
    {p : Vec 2} (hp : feasible p) : cutObjective Q K p < call (oppositeLaw Q) K := by
  rw [two_objective_eq_indicator hQ hp, call_oppositeLaw hQ]
  by_cases ha : l₁ ≤ p 1
  · apply integral_lt_of_wrong_sign (integrable_oppositeSum hQ) hδ
      (Ioo_subset_Ioo h0 (hlm.trans (hm.le.trans (hmr.trans (hr.le.trans h1))))) hl
    exact fun u hu => Or.inl ⟨Or.inl ⟨h0.trans_lt hu.1, hu.2.trans_le ha⟩, hleft u hu⟩
  · by_cases hb : 1 - p 0 ≤ r₀
    · apply integral_lt_of_wrong_sign (integrable_oppositeSum hQ) hδ
        (Ioo_subset_Ioo (h0.trans (hl.le.trans (hlm.trans (hm.le.trans hmr)))) h1) hr
      exact fun u hu => Or.inl ⟨Or.inr ⟨hb.trans_lt hu.1, hu.2.trans_le h1⟩, hright u hu⟩
    · apply integral_lt_of_wrong_sign (integrable_oppositeSum hQ) hδ
        (Ioo_subset_Ioo (h0.trans (hl.le.trans hlm)) (hmr.trans (hr.le.trans h1))) hm
      refine fun u hu => Or.inr ⟨?_, hmiddle u hu⟩
      rintro (h | h)
      · exact ha (hlm.trans (hu.1.le.trans h.2.le))
      · exact hb (h.1.le.trans (hu.2.le.trans hmr))


private def expGap (z₁ z : ℝ) (σ : ℝ) : ℝ := Real.exp (-σ * z₁) - Real.exp (-σ * z)

private theorem expGap_pos {z₁ z σ : ℝ} (hz : z₁ < z) (hσ : 0 < σ) :
    0 < expGap z₁ z σ := by
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hz (neg_lt_zero.mpr hσ)))

private theorem tendsto_expGap_div (z₁ z : ℝ) :
    Tendsto (fun σ => expGap z₁ z σ / σ) (𝓝[>] (0 : ℝ)) (𝓝 (z - z₁)) := by
  have hexp (y : ℝ) : HasDerivAt (fun σ : ℝ => Real.exp (-σ * y)) (-y) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg).mul_const y).exp
  have hd : HasDerivAt (expGap z₁ z) (z - z₁) 0 := by
    have he : -z₁ - -z = z - z₁ := by ring
    change HasDerivAt ((fun σ : ℝ => Real.exp (-σ * z₁)) - fun σ => Real.exp (-σ * z))
      (z - z₁) 0
    rw [← he]
    exact (hexp z₁).sub (hexp z)
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).1
    (hd.hasDerivWithinAt (s := Ioi 0))
  have h₀ : expGap z₁ z 0 = 0 := by simp [expGap]
  simpa only [slope_fun_def_field, h₀, sub_zero] using h

/-- A strict chord excess is above both endpoint sums after adding a suitable
oppositely ranked lognormal. The separating strike can be chosen positive. -/
theorem exists_lognormal_chord_obstruction {z₁ z₂ z₃ x₁ x₂ x₃ : ℝ}
    (hz₁₂ : z₁ < z₂) (hz₂₃ : z₂ < z₃) (hx₁₃ : x₁ < x₃)
    (hexcess : x₁ + (x₃ - x₁) * ((z₂ - z₁) / (z₃ - z₁)) < x₂) :
    ∃ σ > 0, ∃ m > 0, ∃ K > 0,
      x₁ + m * Real.exp (-σ * z₁) < K ∧ K < x₂ + m * Real.exp (-σ * z₂) ∧
        x₃ + m * Real.exp (-σ * z₃) < K := by
  let Δ := x₃ - x₁
  let m (σ : ℝ) := Δ / expGap z₁ z₃ σ
  have hz₁₃ : z₁ < z₃ := hz₁₂.trans hz₂₃
  have hΔ : 0 < Δ := sub_pos.mpr hx₁₃
  have hσ : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  have hratio : Tendsto (fun σ => expGap z₁ z₂ σ / expGap z₁ z₃ σ) (𝓝[>] (0 : ℝ))
      (𝓝 ((z₂ - z₁) / (z₃ - z₁))) := by
    have hr := (tendsto_expGap_div z₁ z₂).div (tendsto_expGap_div z₁ z₃)
      (sub_ne_zero.mpr hz₁₃.ne')
    apply hr.congr'
    filter_upwards [hσ] with σ hσ'
    exact div_div_div_cancel_right₀ hσ'.ne' _ _
  have hmid := (hratio.const_mul Δ).const_add x₁
  have hstrict : ∀ᶠ σ in 𝓝[>] (0 : ℝ), x₁ + Δ * (expGap z₁ z₂ σ / expGap z₁ z₃ σ) < x₂ :=
    hmid.eventually_lt_const hexcess
  have hEc : Continuous (expGap z₁ z₃) := by unfold expGap; fun_prop
  have hE₀ : Tendsto (expGap z₁ z₃) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hC : ContinuousWithinAt (expGap z₁ z₃) (Ioi 0) 0 :=
      hEc.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, expGap, neg_zero, zero_mul, Real.exp_zero, sub_self] using hC
  have hE : Tendsto (expGap z₁ z₃) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hE₀
      (hσ.mono fun σ h => expGap_pos hz₁₃ h)
  have hm : Tendsto m (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [m, div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_nhdsGT_zero.comp hE).const_mul_atTop hΔ
  have hexp₀ : Tendsto (fun σ : ℝ => Real.exp (-σ * z₁)) (𝓝[>] 0) (𝓝 1) := by
    have hC : ContinuousWithinAt (fun σ : ℝ => Real.exp (-σ * z₁)) (Ioi 0) 0 :=
      (by fun_prop : Continuous (fun σ : ℝ => Real.exp (-σ * z₁))).continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, neg_zero, zero_mul, Real.exp_zero] using hC
  have hexp : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 1 / 2 < Real.exp (-σ * z₁) :=
    hexp₀.eventually_const_lt (by norm_num)
  have hlarge := (tendsto_atTop.1 hm) (2 * (|x₁| + 1))
  obtain ⟨σ, hσ', hσstrict, hσlarge, hσexp⟩ := (hσ.and (hstrict.and (hlarge.and hexp))).exists
  have hmpos : 0 < m σ := div_pos hΔ (expGap_pos hz₁₃ hσ')
  have hbase : 0 < x₁ + m σ * Real.exp (-σ * z₁) := by
    nlinarith [mul_lt_mul_of_pos_left hσexp hmpos, neg_abs_le x₁]
  have hleft : x₁ + m σ * Real.exp (-σ * z₁) < x₂ + m σ * Real.exp (-σ * z₂) := by
    have hEq : m σ * (Real.exp (-σ * z₁) - Real.exp (-σ * z₂)) =
        Δ * (expGap z₁ z₂ σ / expGap z₁ z₃ σ) := by
      change Δ / expGap z₁ z₃ σ * expGap z₁ z₂ σ = Δ * (expGap z₁ z₂ σ / expGap z₁ z₃ σ)
      ring
    rw [← hEq] at hσstrict
    linarith
  have hright : x₃ + m σ * Real.exp (-σ * z₃) = x₁ + m σ * Real.exp (-σ * z₁) := by
    have hEq : m σ * (Real.exp (-σ * z₁) - Real.exp (-σ * z₃)) = Δ :=
      div_mul_cancel₀ _ (expGap_pos hz₁₃ hσ').ne'
    dsimp [Δ] at hEq
    linarith
  obtain ⟨K, hK₁, hK₂⟩ := exists_between hleft
  exact ⟨σ, hσ', m σ, hmpos, K, hbase.trans hK₁, hK₁, hK₂, hright.trans_lt hK₁⟩

/-- The generalized quantile is left continuous on the open rank interval. -/
theorem continuousWithinAt_quantile_left (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (quantile μ) (Iio u) u := by
  apply tendsto_order.2
  constructor
  · intro y hy
    have hyu : cdf μ y < u :=
      lt_of_not_ge fun h => hy.not_ge ((quantile_le_iff μ hu).2 h)
    have hcut : ∀ᶠ v in 𝓝[<] u, v ∈ Ioo (max 0 (cdf μ y)) u :=
      Ioo_mem_nhdsLT (max_lt hu.1 hyu)
    exact hcut.mono fun v hv => by
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_left _ _).trans_lt hv.1, hv.2.trans hu.2⟩
      exact lt_of_not_ge fun h => ((quantile_le_iff μ hv').1 h).not_gt
        ((le_max_right _ _).trans_lt hv.1)
  · intro y hy
    have hcut : ∀ᶠ v in 𝓝[<] u, v ∈ Ioo 0 u := Ioo_mem_nhdsLT hu.1
    exact hcut.mono fun v hv => (monotoneOn_quantile μ ⟨hv.1, hv.2.trans hu.2⟩ hu hv.2.le).trans_lt hy


/-- A rank function paired with a lognormal of log-location `m` and scale `σ`. -/
def lognormalPair (f : ℝ → ℝ) (m σ : ℝ) : Family 2 :=
  ![f, fun u => Real.exp (m + σ * Z u)]

theorem rankInput_lognormalPair {f : ℝ → ℝ} (hf : Measurable f)
    (hm : MonotoneOn f (Ioo 0 1)) (hi : Integrable f uniform01) (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    rankInput (lognormalPair f m σ) := by
  intro i
  fin_cases i
  · exact ⟨hf, hm, hi⟩
  · exact logQ_rankInput (n := 2) (fun _ => m) (fun _ => σ) (fun _ => hσ) 1

private theorem lognormalPair_opposite_at_score (f : ℝ → ℝ) {m : ℝ} (hm : 0 < m)
    (σ z : ℝ) :
    lognormalPair f (Real.log m) σ 0 (Phi z) +
      lognormalPair f (Real.log m) σ 1 (1 - Phi z) = f (Phi z) + m * Real.exp (-σ * z) := by
  change f (Phi z) + Real.exp (Real.log m + σ * Z (1 - Phi z)) = _
  rw [← Phi_neg, Z_Phi, Real.exp_add, Real.exp_log hm]
  congr 3
  ring

private theorem left_continuous_lognormalPair_sum {f : ℝ → ℝ}
    (hf : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt f (Iio u) u)
    (m σ : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (fun v => lognormalPair f m σ 0 v + lognormalPair f m σ 1 (1 - v)) (Iio u) u := by
  have hflip : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  have hsub : Continuous (fun v : ℝ => 1 - v) := by fun_prop
  have hZ : ContinuousAt (fun v : ℝ => Z (1 - v)) u :=
    (continuousAt_Z hflip).comp hsub.continuousAt
  have harg : ContinuousAt (fun v => m + σ * Z (1 - v)) u :=
    continuousAt_const.add (continuousAt_const.mul hZ)
  change ContinuousWithinAt (fun v => f v + Real.exp (m + σ * Z (1 - v))) (Iio u) u
  exact (hf u hu).add ((Real.continuous_exp.continuousAt.comp harg).continuousWithinAt)

private theorem exists_left_sign_interval {u b : ℝ} (hbu : b < u) {S : Set ℝ}
    (hS : S ∈ 𝓝[<] u) : ∃ l, b ≤ l ∧ l < u ∧ Ioo l u ⊆ S := by
  obtain ⟨a, hau, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hS
  exact ⟨max a b, le_max_right _ _, max_lt hau hbu, (Ioo_subset_Ioo (le_max_left _ _) le_rfl).trans ha⟩

/-- Failure of convexity in normal scores produces a lognormal partner and a
positive strike for which every feasible objective is strictly below the minimum call. -/
theorem exists_lognormal_partner_of_not_scoreConvex {f : ℝ → ℝ} (hf : Measurable f)
    (hfm : MonotoneOn f (Ioo 0 1)) (hfi : Integrable f uniform01)
    (hfl : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt f (Iio u) u)
    (hnc : ¬ ConvexOn ℝ univ (fun z => f (Phi z))) :
    ∃ m σ K : ℝ, 0 < σ ∧ 0 < K ∧
      ∀ p : Vec 2, feasible p → ∀ law : Measure (Vec 2), couples (lognormalPair f m σ) law →
        cutObjective (lognormalPair f m σ) K p < call law K := by
  let G := fun z => f (Phi z)
  have hmon : Monotone G := fun x y hxy => hfm (Phi_mem_Ioo x) (Phi_mem_Ioo y)
    (strictMono_Phi.monotone hxy)
  obtain ⟨z₁, z₂, z₃, h₁₂, h₂₃, hs⟩ :
      ∃ z₁ z₂ z₃ : ℝ, z₁ < z₂ ∧ z₂ < z₃ ∧
        (G z₃ - G z₂) / (z₃ - z₂) < (G z₂ - G z₁) / (z₂ - z₁) := by
    by_contra! h
    apply hnc
    refine (convexOn_iff_slope_mono_adjacent).2 ⟨convex_univ, ?_⟩
    intro x y z _ _ hxy hyz
    exact h x y z hxy hyz
  have h₁₃ : z₁ < z₃ := h₁₂.trans h₂₃
  have h₁₂G : G z₁ < G z₂ := by
    have hx := (hmon h₁₂.le)
    apply hx.lt_of_ne
    intro he
    have hge : 0 ≤ (G z₃ - G z₂) / (z₃ - z₂) :=
      div_nonneg (sub_nonneg.mpr (hmon h₂₃.le)) (sub_nonneg.mpr h₂₃.le)
    have hz : (G z₂ - G z₁) / (z₂ - z₁) = 0 := by rw [he, sub_self, zero_div]
    rw [hz] at hs
    exact hs.not_ge hge
  have hexcess : G z₁ + (G z₃ - G z₁) * ((z₂ - z₁) / (z₃ - z₁)) < G z₂ := by
    have hh := (div_lt_div_iff₀ (sub_pos.mpr h₂₃) (sub_pos.mpr h₁₂)).1 hs
    have hprod : (G z₃ - G z₁) * (z₂ - z₁) < (G z₂ - G z₁) * (z₃ - z₁) := by nlinarith
    rw [← mul_div_assoc]
    linarith [(div_lt_iff₀ (sub_pos.mpr h₁₃)).2 hprod]
  obtain ⟨σ, hσ, M, hM, K, hK, hA₁, hA₂, hA₃⟩ := exists_lognormal_chord_obstruction
    h₁₂ h₂₃ (h₁₂G.trans_le (hmon h₂₃.le)) hexcess
  let Q := lognormalPair f (Real.log M) σ
  let A (u : ℝ) := Q 0 u + Q 1 (1 - u)
  let u₁ := Phi z₁
  let u₂ := Phi z₂
  let u₃ := Phi z₃
  have hu₁ : u₁ ∈ Ioo (0 : ℝ) 1 := Phi_mem_Ioo _
  have hu₂ : u₂ ∈ Ioo (0 : ℝ) 1 := Phi_mem_Ioo _
  have hu₃ : u₃ ∈ Ioo (0 : ℝ) 1 := Phi_mem_Ioo _
  have hu₁₂ : u₁ < u₂ := strictMono_Phi h₁₂
  have hu₂₃ : u₂ < u₃ := strictMono_Phi h₂₃
  have hv₁ : A u₁ < K := (lognormalPair_opposite_at_score f hM σ z₁).trans_lt hA₁
  have hv₂ : K < A u₂ := hA₂.trans_eq (lognormalPair_opposite_at_score f hM σ z₂).symm
  have hv₃ : A u₃ < K := (lognormalPair_opposite_at_score f hM σ z₃).trans_lt hA₃
  let δ := min (K - A u₁) (min (A u₂ - K) (K - A u₃)) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hv₁) (lt_min (sub_pos.mpr hv₂) (sub_pos.mpr hv₃)))
  have hδ₁ : A u₁ < K - δ := by
    have h := min_le_left (K - A u₁) (min (A u₂ - K) (K - A u₃))
    dsimp [δ]
    linarith
  have hδ₂ : K + δ < A u₂ := by
    have h := (min_le_right (K - A u₁) (min (A u₂ - K) (K - A u₃))).trans (min_le_left _ _)
    dsimp [δ]
    linarith
  have hδ₃ : A u₃ < K - δ := by
    have h := (min_le_right (K - A u₁) (min (A u₂ - K) (K - A u₃))).trans (min_le_right _ _)
    dsimp [δ]
    linarith
  have hC {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ContinuousWithinAt A (Iio u) u :=
    left_continuous_lognormalPair_sum hfl (Real.log M) σ hu
  obtain ⟨v₁, h0, hv₁u₁, hleft⟩ := exists_left_sign_interval hu₁.1
    ((hC hu₁).tendsto.eventually_lt_const hδ₁ : ∀ᶠ x in 𝓝[<] u₁, A x < K - δ)
  obtain ⟨v₂, h₁, hv₂u₂, hmiddle⟩ := exists_left_sign_interval hu₁₂
    ((hC hu₂).tendsto.eventually_const_lt hδ₂ : ∀ᶠ x in 𝓝[<] u₂, K + δ < A x)
  obtain ⟨v₃, h₂, hv₃u₃, hright⟩ := exists_left_sign_interval hu₂₃
    ((hC hu₃).tendsto.eventually_lt_const hδ₃ : ∀ᶠ x in 𝓝[<] u₃, A x < K - δ)
  have hQ := rankInput_lognormalPair hf hfm hfi (Real.log M) hσ
  refine ⟨Real.log M, σ, K, hσ, hK, fun p hp law hlaw => ?_⟩
  exact (objective_lt_oppositeLaw_of_three_signs hQ hδ h0 hv₁u₁ h₁ hv₂u₂ h₂ hv₃u₃ hu₃.2.le
    (fun x hx => (show A x < K - δ from hleft hx).le)
    (fun x hx => (show K + δ < A x from hmiddle hx).le)
    (fun x hx => (show A x < K - δ from hright hx).le) hp).trans_le (oppositeLaw_minimizes_call hQ hlaw K)

/-- If the two-tail formula is sharp at every positive strike against every
lognormal partner, the generalized quantile of the given law is convex in normal scores. -/
theorem scoreConvex_of_lognormal_partners (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ)
    (hsharp : ∀ m σ K : ℝ, 0 < σ → 0 < K →
      ∃ p : Vec 2, feasible p ∧ ∃ law : Measure (Vec 2),
        couples (lognormalPair (quantile μ) m σ) law ∧
          cutObjective (lognormalPair (quantile μ) m σ) K p = call law K) :
    ConvexOn ℝ univ (fun z => quantile μ (Phi z)) := by
  by_contra h
  obtain ⟨m, σ, K, hσ, hK, hsep⟩ := exists_lognormal_partner_of_not_scoreConvex
    (measurable_quantile μ) (monotoneOn_quantile μ) (integrable_quantile μ hμ)
    (fun _ hu => continuousWithinAt_quantile_left μ hu) h
  obtain ⟨p, hp, law, hlaw, he⟩ := hsharp m σ K hσ hK
  exact (hsep p hp law hlaw).ne he


/-- The normal-score condition characterizes sharpness against all lognormal partners. -/
theorem sharp_lognormal_partners_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    (∀ m σ K : ℝ, 0 < σ → 0 < K →
      ∃ p : Vec 2, feasible p ∧ ∃ law : Measure (Vec 2),
        couples (lognormalPair (quantile μ) m σ) law ∧
          cutObjective (lognormalPair (quantile μ) m σ) K p = call law K) ↔
      ConvexOn ℝ univ (fun z => quantile μ (Phi z)) := by
  refine ⟨scoreConvex_of_lognormal_partners μ hμ, ?_⟩
  intro hconv m σ K hσ _
  have hQ := rankInput_lognormalPair (measurable_quantile μ) (monotoneOn_quantile μ)
    (integrable_quantile μ hμ) m hσ
  have hscore : scoreConvex (lognormalPair (quantile μ) m σ) := by
    intro i
    fin_cases i
    · exact hconv
    · exact logQ_scoreConvex (n := 2) (fun _ => m) (fun _ => σ) 1
  obtain ⟨law, hlaw, hall⟩ := two_holdings hQ hscore
  obtain ⟨p, hp, heq, _, _⟩ := hall K
  exact ⟨p, hp, law, hlaw, heq.symm⟩

end Basket
