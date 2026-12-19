import LeanProof.Proofs.Ranks.RankLift

/-! The universal two-tail lower bound, valid for quantiles with atoms. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace Basket

private def weight (s : Set ℝ) (u : ℝ) : ℝ := s.indicator (fun _ => 1) u

private theorem weight_nonneg (s : Set ℝ) (u : ℝ) : 0 ≤ weight s u := by
  by_cases h : u ∈ s <;> simp [weight, h]

private theorem weight_le_one (s : Set ℝ) (u : ℝ) : weight s u ≤ 1 := by
  by_cases h : u ∈ s <;> simp [weight, h]

private theorem measurable_weight {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (weight s) :=
  measurable_const.indicator hs

private theorem uniform01_restrict_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniform01.restrict (Ioo a b) = volume.restrict (Ioo a b) :=
  Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ha hb)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem integrable_mul_weight {w f : α → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) (hf : Integrable f μ) :
    Integrable (fun x => w x * f x) μ := by
  refine hf.mono (hw.aestronglyMeasurable.mul hf.1) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hw₀ x)]
  simpa using mul_le_mul_of_nonneg_right (hw₁ x) (norm_nonneg (f x))

private theorem integral_mul_weight_Ioo {U : α → ℝ} (hU : MeasurePreserving U μ uniform01)
    {f : ℝ → ℝ} (hf : Measurable f) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (∫ x, weight (Ioo a b) (U x) * f (U x) ∂μ) = ∫ u in Ioo a b, f u := by
  have hm : Measurable (fun u => weight (Ioo a b) u * f u) :=
    (measurable_weight (s := Ioo a b) measurableSet_Ioo).mul hf
  rw [← integral_map hU.aemeasurable hm.aestronglyMeasurable, hU.map_eq]
  calc
    (∫ u, weight (Ioo a b) u * f u ∂uniform01) =
        ∫ u in Ioo a b, f u ∂uniform01 := by
      rw [← integral_indicator measurableSet_Ioo]
      congr with u
      by_cases hu : u ∈ Ioo a b <;> simp [weight, hu]
    _ = ∫ u in Ioo a b, f u := by rw [uniform01_restrict_Ioo ha hb]

private theorem integral_weight_Ioo {U : α → ℝ} (hU : MeasurePreserving U μ uniform01)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x, weight (Ioo a b) (U x) ∂μ) = b - a := by
  have h := integral_mul_weight_Ioo hU (measurable_const (a := (1 : ℝ))) ha hb
  simpa [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hab] using h

/-- Weight of mean q is minimized by the lowest q ranks. -/
private theorem lower_rank_le [IsProbabilityMeasure μ]
    {U : α → ℝ} (hU : MeasurePreserving U μ uniform01)
    {f : ℝ → ℝ} (hf : Measurable f) (hfmono : MonotoneOn f (Ioo (0 : ℝ) 1))
    (hfi : Integrable f uniform01) {r : α → ℝ} (hr : Measurable r)
    (hr₀ : ∀ x, 0 ≤ r x) (hr₁ : ∀ x, r x ≤ 1) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hrq : (∫ x, r x ∂μ) = q) :
    (∫ u in Ioo 0 q, f u) ≤ ∫ x, r x * f (U x) ∂μ := by
  have hi : Integrable (fun x => f (U x)) μ := (hU.integrable_comp hf.aestronglyMeasurable).2 hfi
  have hri : Integrable r μ := by
    simpa using integrable_mul_weight hr hr₀ hr₁ (integrable_const (1 : ℝ))
  have hrnonneg : 0 ≤ᵐ[μ] r := Filter.Eventually.of_forall hr₀
  rcases eq_or_lt_of_le hq₀ with heq | hq₀
  · rw [← heq] at hrq ⊢
    have hre := (integral_eq_zero_iff_of_nonneg_ae hrnonneg hri).mp hrq
    have hemul : (fun x => r x * f (U x)) =ᵐ[μ] 0 := by
      filter_upwards [hre] with x hx
      simp [show r x = 0 from hx]
    rw [integral_congr_ae hemul]
    simp
  rcases eq_or_lt_of_le hq₁ with heq | hq₁
  · rw [heq] at hrq ⊢
    have hsum : (∫ x, 1 - r x ∂μ) = 0 := by
      rw [integral_sub (integrable_const (1 : ℝ)) hri, hrq]
      simp
    have hre := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sub_nonneg.mpr (hr₁ x))
      ((integrable_const (1 : ℝ)).sub hri)).mp hsum
    have hemul : (fun x => r x * f (U x)) =ᵐ[μ] (fun x => f (U x)) := by
      filter_upwards [hre] with x hx
      simp [show r x = 1 by linarith [show 1 - r x = 0 from hx]]
    rw [integral_congr_ae hemul, ← integral_map hU.aemeasurable hf.aestronglyMeasurable, hU.map_eq]
    exact le_rfl
  let l (x : α) := weight (Ioo 0 q) (U x)
  have hl : Measurable l := (measurable_weight measurableSet_Ioo).comp hU.measurable
  have hl₀ (x : α) : 0 ≤ l x := weight_nonneg _ _
  have hl₁ (x : α) : l x ≤ 1 := weight_le_one _ _
  have hli : Integrable l μ := by
    simpa using integrable_mul_weight hl hl₀ hl₁ (integrable_const (1 : ℝ))
  have hlq : (∫ x, l x ∂μ) = q := by
    simpa [l] using integral_weight_Ioo hU le_rfl hq₀.le hq₁.le
  have hmono : ∀ᵐ x ∂μ, l x * (f (U x) - f q) ≤ r x * (f (U x) - f q) := by
    have hu : ∀ᵐ x ∂μ, U x ∈ Ioo (0 : ℝ) 1 := by
      apply (ae_map_iff hU.aemeasurable measurableSet_Ioo).mp
      rw [hU.map_eq]
      exact ae_rank_mem
    filter_upwards [hu] with x hx
    by_cases hcut : U x < q
    · have hs : f (U x) - f q ≤ 0 :=
        sub_nonpos.mpr (hfmono hx ⟨hq₀, hq₁⟩ hcut.le)
      have h := mul_le_mul_of_nonpos_right (hr₁ x) hs
      simpa [l, weight, show U x ∈ Ioo 0 q from ⟨hx.1, hcut⟩] using h
    · have hs : 0 ≤ f (U x) - f q :=
        sub_nonneg.mpr (hfmono ⟨hq₀, hq₁⟩ hx (le_of_not_gt hcut))
      have h := mul_nonneg (hr₀ x) hs
      simpa [l, weight, show U x ∉ Ioo 0 q from fun hmem => hcut hmem.2] using h
  have h := integral_mono_ae
    (integrable_mul_weight hl hl₀ hl₁ (hi.sub (integrable_const (f q))))
    (integrable_mul_weight hr hr₀ hr₁ (hi.sub (integrable_const (f q)))) hmono
  change (∫ x, l x * (f (U x) - f q) ∂μ) ≤ ∫ x, r x * (f (U x) - f q) ∂μ at h
  simp only [mul_sub, mul_comm _ (f q)] at h
  rw [integral_sub (integrable_mul_weight hl hl₀ hl₁ hi) (hli.const_mul (f q)),
    integral_sub (integrable_mul_weight hr hr₀ hr₁ hi) (hri.const_mul (f q)),
    integral_const_mul, integral_const_mul, hlq, hrq] at h
  rw [← integral_mul_weight_Ioo hU hf le_rfl hq₁.le]
  linarith

variable {n : ℕ}

/-- The two-tail objective lies below the call under any rank coupling. -/
theorem objective_le_rankCall {Q : Family n} (hQ : rankInput Q)
    {ranks : Measure (Vec n)} (hranks : rankCouples ranks)
    (K : ℝ) {p : Vec n} (hp : feasible p) :
    cutObjective Q K p ≤ call (Measure.map (holdings Q) ranks) K := by
  classical
  let := hranks.1
  let U (i : Fin n) (u : Vec n) := u i
  have hU (i : Fin n) : MeasurePreserving (U i) ranks uniform01 :=
    ⟨measurable_pi_apply i, hranks.2 i⟩
  let e (i : Fin n) (u : Vec n) := weight (Ioo (1 - p i) 1) (U i u)
  have he (i : Fin n) : Measurable (e i) :=
    (measurable_weight measurableSet_Ioo).comp (hU i).measurable
  have he₀ (i : Fin n) (u : Vec n) : 0 ≤ e i u := weight_nonneg _ _
  have he₁ (i : Fin n) (u : Vec n) : e i u ≤ 1 := weight_le_one _ _
  have hei (i : Fin n) : Integrable (e i) ranks := by
    simpa using integrable_mul_weight (he i) (he₀ i) (he₁ i) (integrable_const (1 : ℝ))
  have hep (i : Fin n) : (∫ u, e i u ∂ranks) = p i := by
    obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
    have h := integral_weight_Ioo (hU i) (ha.trans hab) hb le_rfl
    rw [show (∫ u, e i u ∂ranks) = 1 - (1 - p i) from h]
    ring
  let g (u : Vec n) := min (∑ i, e i u) 1
  have hg : Measurable g := (Finset.measurable_fun_sum _ fun i _ => he i).min measurable_const
  have hg₀ (u : Vec n) : 0 ≤ g u :=
    le_min (Finset.sum_nonneg fun i _ => he₀ i u) zero_le_one
  have hg₁ (u : Vec n) : g u ≤ 1 := min_le_right _ _
  have hgi : Integrable g ranks := by
    simpa using integrable_mul_weight hg hg₀ hg₁ (integrable_const (1 : ℝ))
  have hge (i : Fin n) (u : Vec n) : e i u ≤ g u :=
    le_min (Finset.single_le_sum (fun j _ => he₀ j u) (Finset.mem_univ i)) (he₁ i u)
  let a := ∫ u, g u ∂ranks
  have ha : a ≤ total p := calc
    a ≤ ∫ u, ∑ i, e i u ∂ranks :=
      integral_mono hgi (integrable_finsetSum _ fun i _ => hei i) (fun _ => min_le_left _ _)
    _ = total p := by rw [integral_finsetSum _ (fun i _ => hei i)]; simp [hep, total]
  obtain ⟨w, hw, hw₀, hw₁, hwe, hwp⟩ :
      ∃ w : Vec n → ℝ, Measurable w ∧ (∀ u, 0 ≤ w u) ∧ (∀ u, w u ≤ 1) ∧
        (∀ i u, e i u ≤ w u) ∧ (∫ u, w u ∂ranks) = total p := by
    by_cases hP : total p = 1
    · exact ⟨fun _ => 1, measurable_const, fun _ => zero_le_one, fun _ => le_rfl, he₁,
        by simp [hP]⟩
    have ha₁ : 0 < 1 - a := by linarith [lt_of_le_of_ne hp.2 hP]
    let t := (total p - a) / (1 - a)
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) ha₁.le
    have ht₁ : t ≤ 1 := (div_le_one ha₁).2 (by linarith [hp.2])
    have hfw (u : Vec n) : 0 ≤ t * (1 - g u) :=
      mul_nonneg ht₀ (sub_nonneg.mpr (hg₁ u))
    refine ⟨fun u => g u + t * (1 - g u),
      hg.add (measurable_const.mul (measurable_const.sub hg)), ?_, ?_, ?_, ?_⟩
    · intro u
      linarith [hg₀ u, hfw u]
    · intro u
      have h := mul_le_mul_of_nonneg_right ht₁ (sub_nonneg.mpr (hg₁ u))
      linarith
    · intro i u
      linarith [hge i u, hfw u]
    · have hgap : Integrable (fun u : Vec n => 1 - g u) ranks :=
        (integrable_const (1 : ℝ)).sub hgi
      have hcorrection : Integrable (fun u => t * (1 - g u)) ranks := hgap.const_mul t
      rw [integral_add hgi hcorrection, integral_const_mul,
        integral_sub (integrable_const (1 : ℝ)) hgi]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      change a + (total p - a) / (1 - a) * (1 - a) = total p
      rw [div_mul_cancel₀ _ ha₁.ne']
      ring
  have hwi : Integrable w ranks := by
    simpa using integrable_mul_weight hw hw₀ hw₁ (integrable_const (1 : ℝ))
  have hQi (i : Fin n) : Integrable (fun u => Q i (U i u)) ranks :=
    ((hU i).integrable_comp (hQ i).1.aestronglyMeasurable).2 (hQ i).2.2
  have hcoord (i : Fin n) :
      (∫ u in Ioo 0 (total p - p i), Q i u) +
        (∫ u in Ioo (1 - p i) 1, Q i u) ≤ ∫ u, w u * Q i (U i u) ∂ranks := by
    obtain ⟨ha, hab, hb⟩ := feasible_cut_bounds hp i
    have hres₀ (u : Vec n) : 0 ≤ w u - e i u := sub_nonneg.mpr (hwe i u)
    have hres₁ (u : Vec n) : w u - e i u ≤ 1 := by linarith [hw₁ u, he₀ i u]
    have hresq : (∫ u, w u - e i u ∂ranks) = total p - p i := by
      rw [integral_sub hwi (hei i), hwp, hep]
    have hl := lower_rank_le (hU i) (hQ i).1 (hQ i).2.1 (hQ i).2.2
      (hw.sub (he i)) hres₀ hres₁ ha (hab.trans hb) hresq
    rw [← integral_mul_weight_Ioo (hU i) (hQ i).1 (ha.trans hab) le_rfl]
    change (∫ u in Ioo 0 (total p - p i), Q i u) ≤
      (∫ u, (w u - e i u) * Q i (U i u) ∂ranks) at hl
    simp only [sub_mul] at hl
    rw [integral_sub (integrable_mul_weight hw hw₀ hw₁ (hQi i))
      (integrable_mul_weight (he i) (he₀ i) (he₁ i) (hQi i))] at hl
    exact add_le_of_le_sub_right hl
  have hsi : Integrable (fun u => total (holdings Q u) - K) ranks :=
    (integrable_finsetSum _ fun i _ => hQi i).sub (integrable_const K)
  have hcall : (∫ u, w u * (total (holdings Q u) - K) ∂ranks) ≤
      call (Measure.map (holdings Q) ranks) K := by
    unfold call
    rw [integral_map (measurable_holdings fun i => (hQ i).1).aemeasurable
      (show Measurable (fun x : Vec n => max (total x - K) 0) from by unfold total; fun_prop).aestronglyMeasurable]
    refine integral_mono (integrable_mul_weight hw hw₀ hw₁ hsi)
      (hsi.sup (integrable_const 0)) ?_
    intro u
    by_cases hpay : 0 ≤ total (holdings Q u) - K
    · simpa [max_eq_left hpay] using mul_le_mul_of_nonneg_right (hw₁ u) hpay
    · have hpay' := le_of_not_ge hpay
      simpa [max_eq_right hpay'] using mul_nonpos_of_nonneg_of_nonpos (hw₀ u) hpay'
  refine le_trans ?_ hcall
  rw [objective_eq_tails hQ K hp]
  change (∑ i, ((∫ u in Ioo 0 (total p - p i), Q i u) +
      ∫ u in Ioo (1 - p i) 1, Q i u)) - K * total p ≤
        ∫ u, w u * ((∑ i, Q i (U i u)) - K) ∂ranks
  simp only [mul_sub, Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum _ fun i _ => integrable_mul_weight hw hw₀ hw₁ (hQi i))
    (hwi.mul_const K), integral_finsetSum _ (fun i _ => integrable_mul_weight hw hw₀ hw₁ (hQi i)),
    integral_mul_const, hwp]
  rw [mul_comm K]
  exact sub_le_sub_right (Finset.sum_le_sum fun i _ => hcoord i) _

/-- Universal lower bound in the paper's holdings-law formulation. -/
theorem lowerBound : LowerBound := by
  intro n _ Q hQ law hlaw K p hp
  obtain ⟨ranks, hranks, heq⟩ := exists_rankCouples_map (fun i => (hQ i).1) hlaw
  simpa only [heq] using objective_le_rankCall hQ hranks K hp

end Basket
