import LeanProof.Proofs.Attainment.Cuts
import LeanProof.Proofs.Attainment.Smoothing

/-! Conditional scores on the middle interval. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

namespace Basket

variable {n : ℕ}

/-- The inverse of a score transform, evaluated along an expanding interval. -/
def inverseSegment (G : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  Function.invFun G (G a + (G b - G a) * x)

theorem apply_inverseSegment {G : ℝ → ℝ} (hc : Continuous G) (hm : StrictMono G)
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc (0 : ℝ) 1) :
    G (inverseSegment G a b x) = G a + (G b - G a) * x := by
  have hpos : 0 < G b - G a := sub_pos.mpr (hm hab)
  have h : G a + (G b - G a) * x ∈ Icc (G a) (G b) := by
    constructor
    · linarith [mul_nonneg hpos.le hx.1]
    · linarith [mul_le_of_le_one_right hpos.le hx.2]
  obtain ⟨y, hy, hGy⟩ := intermediate_value_Icc hab.le hc.continuousOn h
  unfold inverseSegment
  rw [← hGy]
  exact Function.apply_invFun_apply

private theorem inverseSegment_monotoneOn {G : ℝ → ℝ} (hc : Continuous G) (hm : StrictMono G)
    {a b : ℝ} (hab : a < b) : MonotoneOn (inverseSegment G a b) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  apply hm.le_iff_le.mp
  rw [apply_inverseSegment hc hm hab hx, apply_inverseSegment hc hm hab hy]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr (hm hab).le)) (G a)

private theorem inverseSegment_continuousOn {G : ℝ → ℝ} (hc : Continuous G) (hm : StrictMono G)
    {a b : ℝ} (hab : a < b) : ContinuousOn (inverseSegment G a b) (Icc (0 : ℝ) 1) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_order]
  have he : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, y ∈ Icc (0 : ℝ) 1 := self_mem_nhdsWithin
  have hcont : Continuous (fun y => G a + (G b - G a) * y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have ht : ContinuousWithinAt (fun y => G a + (G b - G a) * y) (Icc 0 1) x :=
    hcont.continuousAt.continuousWithinAt
  constructor
  · intro l hl
    have hh : G l < G a + (G b - G a) * x :=
      (hm hl).trans_eq (apply_inverseSegment hc hm hab hx)
    filter_upwards [he, ht.tendsto.eventually_const_lt hh] with y hy hly
    exact hm.lt_iff_lt.mp (by rwa [apply_inverseSegment hc hm hab hy])
  · intro r hr
    have hh : G a + (G b - G a) * x < G r :=
      (apply_inverseSegment hc hm hab hx).symm.trans_lt (hm hr)
    filter_upwards [he, ht.tendsto.eventually_lt_const hh] with y hy hyr
    exact hm.lt_iff_lt.mp (by rwa [apply_inverseSegment hc hm hab hy])

private theorem inverseSegment_concaveOn {G : ℝ → ℝ} (hc : Continuous G) (hm : StrictMono G)
    (hcv : ConvexOn ℝ univ G) {a b : ℝ} (hab : a < b) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (inverseSegment G a b) := by
  refine ⟨convex_Icc _ _, fun x hx y hy c d hc' hd' hcd => ?_⟩
  have hxy := (convex_Icc (0 : ℝ) 1) hx hy hc' hd' hcd
  apply hm.le_iff_le.mp
  rw [apply_inverseSegment hc hm hab hxy]
  have h := hcv.2 (mem_univ (inverseSegment G a b x)) (mem_univ (inverseSegment G a b y))
    hc' hd' hcd
  rw [apply_inverseSegment hc hm hab hx, apply_inverseSegment hc hm hab hy] at h
  simp only [smul_eq_mul] at h ⊢
  convert h using 1
  linear_combination -(G a) * hcd

def middleScore (Q : Family n) (p : Vec n) (i : Fin n) : ℝ → ℝ :=
  inverseSegment (Q i ∘ Phi) (Z (lowerRank p i)) (Z (1 - p i))

theorem middleScore_properties {Q : Family n} {p : Vec n}
    (hSmooth : ∀ i, smoothScore (Q i ∘ Phi))
    (hl : ∀ i, lowerRank p i ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, 1 - p i ∈ Ioo (0 : ℝ) 1) (ht : total p < 1) (i : Fin n) :
    ContinuousOn (middleScore Q p i) (Icc (0 : ℝ) 1) ∧
      MonotoneOn (middleScore Q p i) (Icc (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (middleScore Q p i) := by
  obtain ⟨hc, hd, hcv, _, _⟩ := hSmooth i
  have hm := strictMono_of_deriv_pos hd
  have hab := strictMonoOn_Z (hl i) (hu i) (lowerRank_lt_upperRank ht i)
  exact ⟨inverseSegment_continuousOn hc.continuous hm hab,
    inverseSegment_monotoneOn hc.continuous hm hab,
    inverseSegment_concaveOn hc.continuous hm hcv.convexOn hab⟩

theorem middleScore_value {Q : Family n} {p : Vec n}
    (hSmooth : ∀ i, smoothScore (Q i ∘ Phi))
    (hl : ∀ i, lowerRank p i ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, 1 - p i ∈ Ioo (0 : ℝ) 1) (ht : total p < 1)
    (i : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Q i (Phi (middleScore Q p i x)) =
      lowerCut Q p i + (upperCut Q p i - lowerCut Q p i) * x := by
  obtain ⟨hc, hd, _, _, _⟩ := hSmooth i
  have hab := strictMonoOn_Z (hl i) (hu i) (lowerRank_lt_upperRank ht i)
  have h := apply_inverseSegment hc.continuous (strictMono_of_deriv_pos hd) hab hx
  simpa [middleScore, lowerCut, upperCut, Phi_Z (hl i), Phi_Z (hu i)] using h

theorem strictMonoOn_rank_of_smooth {Q : Family n}
    (hSmooth : ∀ i, smoothScore (Q i ∘ Phi)) (i : Fin n) :
    StrictMonoOn (Q i) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hs := strictMono_of_deriv_pos (hSmooth i).2.1 (strictMonoOn_Z hx hy hxy)
  simpa [Phi_Z hx, Phi_Z hy] using hs

theorem middleScore_endpoints {Q : Family n} {p : Vec n}
    (hSmooth : ∀ i, smoothScore (Q i ∘ Phi))
    (hl : ∀ i, lowerRank p i ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, 1 - p i ∈ Ioo (0 : ℝ) 1) (ht : total p < 1) (i : Fin n) :
    Phi (middleScore Q p i 0) = lowerRank p i ∧ Phi (middleScore Q p i 1) = 1 - p i := by
  have hm := strictMonoOn_rank_of_smooth hSmooth i
  constructor
  · apply hm.injOn (Phi_mem_Ioo _) (hl i)
    simpa [lowerCut] using middleScore_value hSmooth hl hu ht i (left_mem_Icc.mpr zero_le_one)
  · apply hm.injOn (Phi_mem_Ioo _) (hu i)
    simpa [lowerCut, upperCut] using
      middleScore_value hSmooth hl hu ht i (right_mem_Icc.mpr zero_le_one)

/-- The unnormalized middle tail is the original survival with the upper rank removed. -/
theorem middle_rank_tail {Q : Family n} {p : Vec n}
    (hQ : rankInput Q) (hSmooth : ∀ i, smoothScore (Q i ∘ Phi))
    (hl : ∀ i, lowerRank p i ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, 1 - p i ∈ Ioo (0 : ℝ) 1) (ht : total p < 1)
    (i : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Ioo (lowerRank p i) (1 - p i))).real
      {u : ℝ | x < (Q i u - lowerCut Q p i) / (upperCut Q p i - lowerCut Q p i)} =
        survival (middleScore Q p) i x - p i := by
  let z := middleScore Q p i
  have hmo := (middleScore_properties hSmooth hl hu ht i).2.1
  have he := middleScore_endpoints hSmooth hl hu ht i
  have hz₀ : lowerRank p i ≤ Phi (z x) := by
    rw [← he.1]
    exact strictMono_Phi.monotone (hmo (left_mem_Icc.mpr zero_le_one) hx hx.1)
  have hz₁ : Phi (z x) ≤ 1 - p i := by
    rw [← he.2]
    exact strictMono_Phi.monotone (hmo hx (right_mem_Icc.mpr zero_le_one) hx.2)
  have hqm := strictMonoOn_rank_of_smooth hSmooth i
  have hpos : 0 < upperCut Q p i - lowerCut Q p i :=
    sub_pos.mpr (hqm (hl i) (hu i) (lowerRank_lt_upperRank ht i))
  have hval := middleScore_value hSmooth hl hu ht i hx
  let Y := fun u => (Q i u - lowerCut Q p i) / (upperCut Q p i - lowerCut Q p i)
  have hs : {u | x < Y u} ∩ Ioo (lowerRank p i) (1 - p i) = Ioo (Phi (z x)) (1 - p i) := by
    ext u
    have huv (h : u ∈ Ioo (lowerRank p i) (1 - p i)) : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hl i).1.trans h.1, h.2.trans (hu i).2⟩
    have hiff (h : u ∈ Ioo (lowerRank p i) (1 - p i)) : x < Y u ↔ Phi (z x) < u := by
      rw [← hqm.lt_iff_lt (Phi_mem_Ioo _) (huv h)]
      unfold Y
      rw [lt_div_iff₀ hpos]
      change _ ↔ Q i (Phi (middleScore Q p i x)) < Q i u
      rw [hval]
      constructor <;> intro hh <;> linarith [mul_comm x (upperCut Q p i - lowerCut Q p i)]
    constructor
    · intro h
      exact ⟨(hiff h.2).mp h.1, h.2.2⟩
    · intro h
      have hInt : u ∈ Ioo (lowerRank p i) (1 - p i) := ⟨hz₀.trans_lt h.1, h.2⟩
      exact ⟨(hiff hInt).mpr h.1, hInt⟩
  have hm : MeasurableSet {u | x < Y u} :=
    measurableSet_lt measurable_const (((hQ i).1.sub measurable_const).div_const _)
  change (volume.restrict (Ioo (lowerRank p i) (1 - p i))).real {u | x < Y u} = _
  rw [Measure.real, Measure.restrict_apply hm, hs, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hz₁)]
  rw [survival, Phi_neg]
  dsimp [z]
  ring

/-- Layer cake gives the central mean on the normalized interval. -/
theorem middle_survival_integral {Q : Family n} {p : Vec n}
    (hQ : rankInput Q) (hSmooth : ∀ i, smoothScore (Q i ∘ Phi))
    (hl : ∀ i, lowerRank p i ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, 1 - p i ∈ Ioo (0 : ℝ) 1) (ht : total p < 1) (i : Fin n) :
    (∫ x, survival (middleScore Q p) i x ∂uniform01) =
      p i + ((∫ u in Ioo (lowerRank p i) (1 - p i), Q i u) -
        lowerCut Q p i * (1 - total p)) / (upperCut Q p i - lowerCut Q p i) := by
  let A := Ioo (lowerRank p i) (1 - p i)
  let μ := volume.restrict A
  let d := upperCut Q p i - lowerCut Q p i
  let Y := fun u => (Q i u - lowerCut Q p i) / d
  have hqm := strictMonoOn_rank_of_smooth hSmooth i
  have hpos : 0 < d := sub_pos.mpr (hqm (hl i) (hu i) (lowerRank_lt_upperRank ht i))
  have hA : MeasurableSet A := measurableSet_Ioo
  have hsub : A ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (hl i).1.le (hu i).2.le
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    change volume (Ioo (lowerRank p i) (1 - p i)) ≠ ∞
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  have hQi : Integrable (Q i) μ :=
    (hQ i).2.2.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hi : Integrable Y μ := (hQi.sub (integrable_const _)).div_const _
  have hY {u : ℝ} (hu' : u ∈ A) : Y u ∈ Icc (0 : ℝ) 1 := by
    have h₀ := hqm.monotoneOn (hl i) (hsub hu') hu'.1.le
    have h₁ := hqm.monotoneOn (hsub hu') (hu i) hu'.2.le
    exact ⟨div_nonneg (sub_nonneg.mpr h₀) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right h₁ _)⟩
  have hleft :=
    hi.integral_eq_integral_meas_lt ((ae_restrict_mem hA).mono fun _ h => (hY h).1)
  have htail :
      (∫ x in Ioi (0 : ℝ), μ.real {u | x < Y u}) =
      ∫ x, (survival (middleScore Q p) i x - p i) ∂uniform01 := by
    unfold uniform01
    calc
      _ = ∫ x in Ioo (0 : ℝ) 1, μ.real {u | x < Y u} := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
        intro x hx
        have hx₁ : 1 ≤ x := le_of_not_gt fun hh => hx.2 ⟨hx.1, hh⟩
        have he : ∀ᵐ u ∂μ, ¬ x < Y u := (ae_restrict_mem hA).mono fun _ h =>
          not_lt.mpr ((hY h).2.trans hx₁)
        rw [Measure.real, measure_eq_zero_iff_ae_notMem.mpr he, ENNReal.toReal_zero]
      _ = _ := setIntegral_congr_fun measurableSet_Ioo fun _ hx =>
        middle_rank_tail hQ hSmooth hl hu ht i (Ioo_subset_Icc_self hx)
  have hmean : (∫ u, Y u ∂μ) =
      ((∫ u in A, Q i u) - lowerCut Q p i * (1 - total p)) / d := by
    change (∫ u, (Q i u - lowerCut Q p i) / d ∂μ) = _
    rw [integral_div, integral_sub hQi (integrable_const _), integral_const, Measure.real,
      show μ univ = volume A by simp [μ], smul_eq_mul]
    have he : (volume A).toReal = 1 - total p := by
      change (volume (Ioo (lowerRank p i) (1 - p i))).toReal = _
      rw [Real.volume_Ioo, lowerRank_eq_total_sub,
        show 1 - p i - (total p - p i) = 1 - total p by ring]
      exact ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le)
    rw [he, mul_comm]
  have hs : Integrable (survival (middleScore Q p) i) uniform01 :=
    ((continuous_Phi.comp_continuousOn
      (middleScore_properties hSmooth hl hu ht i).1.neg).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [htail, integral_sub hs (integrable_const _), integral_const,
    show uniform01.real univ = 1 by simp, smul_eq_mul, one_mul] at hleft
  linarith [hmean]


/-- The active cuts and the middle-average equation give the hypotheses of C. -/
theorem centralInput_middleScore {Q : Family n} {p : Vec n}
    (hQ : rankInput Q) (hSmooth : ∀ i, smoothScore (Q i ∘ Phi))
    (hl : ∀ i, lowerRank p i ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, 1 - p i ∈ Ioo (0 : ℝ) 1) (ht : total p < 1)
    {t : ℝ} (hcontact : ∀ i, tailLevel Q p i = t)
    (hmean : (∑ i, ∫ u in Ioo (lowerRank p i) (1 - p i), Q i u) = t * (1 - total p))
    (hn : 0 < n) : centralInput (middleScore Q p) := by
  let z := middleScore Q p
  have hEnd : endpoint z = p := by
    funext i
    unfold endpoint survival
    rw [Phi_neg, (middleScore_endpoints hSmooth hl hu ht i).2]
    ring
  have hStart (i : Fin n) : survival z i 0 = 1 - lowerRank p i := by
    unfold survival
    rw [Phi_neg, (middleScore_endpoints hSmooth hl hu ht i).1]
  have hgap (i : Fin n) :
      upperCut Q p i - lowerCut Q p i = t - ∑ j, lowerCut Q p j := by
    have he := hcontact i
    unfold tailLevel at he
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at he
    linarith
  let d := t - ∑ j, lowerCut Q p j
  have hd : 0 < d := by
    let i : Fin n := ⟨0, hn⟩
    change 0 < t - _
    rw [← hgap i]
    exact sub_pos.mpr
      (strictMonoOn_rank_of_smooth hSmooth i (hl i) (hu i) (lowerRank_lt_upperRank ht i))
  refine ⟨middleScore_properties hSmooth hl hu ht, ?_, ?_, ?_⟩
  · rwa [hEnd]
  · intro i
    rw [hEnd, hStart i, lowerRank_eq_total_sub]
    linarith
  · simp_rw [middle_survival_integral hQ hSmooth hl hu ht, hgap]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hmean]
    have he : t * (1 - total p) - (∑ i, lowerCut Q p i) * (1 - total p) =
        d * (1 - total p) := by dsimp [d]; ring
    rw [he]
    change total p + d * (1 - total p) / d = 1
    field_simp [hd.ne']
    <;> ring

end Basket
