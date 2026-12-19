import LeanProof.Algorithm.Threshold

/-! Restricting the cut simplex to a positive probability floor. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Basket

variable {n : ℕ}

/-- The restricted simplex used to avoid evaluations at quantile endpoints. -/
def floorCuts (n : ℕ) (η : ℝ) : Set (Vec n) :=
  {p | (∀ i, η ≤ p i) ∧ total p ≤ 1}

/-- The maximum objective on the restricted simplex. -/
def floorMaximum (Q : Family n) (K η : ℝ) : ℝ :=
  sSup (cutObjective Q K '' floorCuts n η)

/-- A bound for the loss from restricting cuts to the probability floor. -/
def floorError (Q : Family n) (K η : ℝ) : ℝ :=
  max K 0 * ((n : ℝ) * η) +
    ∑ i, ∫ u in 0..((n : ℝ) * η), max (-Q i u) 0

theorem floorCuts_feasible {η : ℝ} (hη : 0 ≤ η) {p : Vec n}
    (hp : p ∈ floorCuts n η) : feasible p :=
  ⟨fun i => hη.trans (hp.1 i), hp.2⟩

theorem floorMaximum_attained {Q : Family n} (hQ : rankInput Q) (K : ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hs : (n : ℝ) * η ≤ 1) :
    ∃ p ∈ floorCuts n η, IsGreatest (cutObjective Q K '' floorCuts n η)
      (cutObjective Q K p) := by
  have hclosed : IsClosed (floorCuts n η) := by
    have he : floorCuts n η = (⋂ i : Fin n, {p | η ≤ p i}) ∩ {p | total p ≤ 1} := by
      ext p
      simp [floorCuts]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by unfold total; fun_prop) continuous_const)
  have hcompact := (compact_feasible n).of_isClosed_subset hclosed
    (fun p hp => floorCuts_feasible hη hp)
  have hnonempty : (floorCuts n η).Nonempty := ⟨fun _ => η, fun _ => le_rfl, by
    simpa [total] using hs⟩
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hnonempty
    ((continuousOn_objective hQ K).mono fun p hp => floorCuts_feasible hη hp)
  exact ⟨p, hp, ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩⟩

theorem face_objective (Q : Family n) (K : ℝ) {p : Vec n} (hp : total p = 1) :
    cutObjective Q K p = meanSum Q - K := by
  simp [cutObjective, hp]

theorem face_le_floorMaximum {Q : Family n} (hQ : rankInput Q) (hn : 0 < n)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) (hs : (n : ℝ) * η ≤ 1) :
    meanSum Q - K ≤ floorMaximum Q K η := by
  obtain ⟨p, hp, hmax⟩ := floorMaximum_attained hQ K hη hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let q : Vec n := fun _ => 1 / (n : ℝ)
  have hqsum : total q = 1 := by simp [total, q, hn'.ne']
  have hq : q ∈ floorCuts n η := ⟨fun _ => (le_div_iff₀ hn').2 (by simpa [mul_comm] using hs), hqsum.le⟩
  unfold floorMaximum
  rw [hmax.csSup_eq, ← face_objective Q K hqsum]
  exact hmax.2 ⟨q, hq, rfl⟩

/-- Increase the cuts to the floor, or stop at the face of total mass one. -/
private theorem raise_to_floor {p : Vec n} (hp : feasible p) {η : ℝ} (hη : 0 ≤ η) :
    ∃ r : Vec n, feasible r ∧ p ≤ r ∧ total r - total p ≤ (n : ℝ)*η ∧
      (r ∈ floorCuts n η ∨ total r = 1) := by
  let q : Vec n := fun i => max η (p i)
  have hpq : p ≤ q := fun i => le_max_right _ _
  have hqη : ∀ i, η ≤ q i := fun i => le_max_left _ _
  have hgap : total q - total p ≤ (n : ℝ)*η := by
    unfold total
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _i : Fin n, η := Finset.sum_le_sum fun i _ => by
        dsimp [q]
        have h := hp.1 i
        rw [← max_sub_sub_right, sub_self]
        exact max_le (sub_le_self _ h) hη
      _ = _ := by simp
  by_cases hq : total q ≤ 1
  · exact ⟨q, ⟨fun i => (hp.1 i).trans (hpq i), hq⟩, hpq, hgap, Or.inl ⟨hqη, hq⟩⟩
  · have hd : 0 < total q - total p := by linarith [hp.2]
    let t := (1-total p)/(total q-total p)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.2) hd.le
    have ht' : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    let r : Vec n := fun i => p i + t*(q i-p i)
    have hpr : p ≤ r := fun i => le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (hpq i)))
    have hsum : total r = 1 := by
      unfold total r
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      change total p + t*(total q-total p) = 1
      dsimp [t]
      rw [div_mul_cancel₀ _ hd.ne']
      ring
    exact ⟨r, ⟨fun i => (hp.1 i).trans (hpr i), hsum.le⟩, hpr,
      by linarith, Or.inr hsum⟩

/-- Integrability of every subinterval of a rank interval. -/
theorem rank_interval_integrable {f : ℝ → ℝ} (hf : Integrable f uniform01)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 <|
    hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)

theorem rank_interval_as_integral (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, f u) = ∫ u in Ioo a b, f u := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private theorem antitone_interval_shift {f : ℝ → ℝ} (hf : Integrable f uniform01)
    (hmono : AntitoneOn f (Ioo (0 : ℝ) 1)) {a b d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (hb : b+d ≤ 1) :
    (∫ u in a+d..b+d, f u) ≤ ∫ u in a..b, f u := by
  have h₁ := rank_interval_integrable hf (add_nonneg ha hd) (by linarith : a+d ≤ b+d) hb
  have h₂ := rank_interval_integrable hf ha hab (by linarith)
  rw [← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hab
    (by simpa using h₁.comp_add_right d) h₂
  intro u hu
  exact hmono ⟨ha.trans_lt hu.1, by linarith [hu.2]⟩
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ (le_add_of_nonneg_right hd)

/-- The lost objective is at most the strike cost of new mass plus the
integral of negative quantiles over the lowest new ranks. -/
theorem objective_loss_of_raise {Q : Family n} (hQ : rankInput Q) (K : ℝ)
    {p r : Vec n} (hp : feasible p) (hr : feasible r) (hpr : p ≤ r)
    {s : ℝ} (hs : total r-total p ≤ s) (hs₁ : s ≤ 1) :
    cutObjective Q K p ≤ cutObjective Q K r + max K 0*s +
      ∑ i, ∫ u in 0..s, max (-Q i u) 0 := by
  have htotal : total p ≤ total r := Finset.sum_le_sum fun i _ => hpr i
  have hs₀ : 0 ≤ s := (sub_nonneg.mpr htotal).trans hs
  have hi (i : Fin n) :
      (∫ u in Ioo (total r-r i) (1-r i), Q i u) -
        (∫ u in Ioo (total p-p i) (1-p i), Q i u) ≤
          ∫ u in 0..s, max (-Q i u) 0 := by
    let a := total p-p i
    let b := total r-r i
    let d := 1-r i
    let e := 1-p i
    have ha : 0 ≤ a := (feasible_cut_bounds hp i).1
    have hab : a ≤ b := by simpa only [lowerRank_eq_total_sub] using lowerRank_mono hpr i
    have hbd : b ≤ d := (feasible_cut_bounds hr i).2.1
    have hde : d ≤ e := sub_le_sub_left (hpr i) 1
    have he : e ≤ 1 := (feasible_cut_bounds hp i).2.2
    let f : ℝ → ℝ := fun u => max (-Q i u) 0
    have hf : Integrable f uniform01 := (hQ i).2.2.neg.sup (integrable_const 0)
    have hfm : AntitoneOn f (Ioo 0 1) := fun x hx y hy hxy =>
      max_le_max (neg_le_neg ((hQ i).2.1 hx hy hxy)) le_rfl
    have hneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
        -(∫ u in x..y, Q i u) ≤ ∫ u in x..y, f u := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono hxy (rank_interval_integrable (hQ i).2.2.neg hx hxy hy)
        (rank_interval_integrable hf hx hxy hy) fun u => le_max_left _ _
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (rank_interval_integrable (hQ i).2.2 ha hab ((hbd.trans hde).trans he))
      (rank_interval_integrable (hQ i).2.2 (ha.trans hab) hbd (hde.trans he))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (rank_interval_integrable (hQ i).2.2 ha (hab.trans hbd) (hde.trans he))
      (rank_interval_integrable (hQ i).2.2 ((ha.trans hab).trans hbd) hde he)
    have hshift₁ := antitone_interval_shift hf hfm (a := 0) (b := b-a) (d := a)
      le_rfl (sub_nonneg.mpr hab) ha (by linarith)
    simp only [zero_add, sub_add_cancel] at hshift₁
    have hlen : (b-a)+(e-d) ≤ s := by dsimp [a,b,d,e]; linarith
    have hshift₂ := antitone_interval_shift hf hfm (a := b-a) (b := (b-a)+(e-d))
      (d := d-(b-a)) (sub_nonneg.mpr hab) (by linarith) (by linarith) (by linarith)
    have hshift₂' : (∫ u in d..e, f u) ≤ ∫ u in (b-a)..((b-a)+(e-d)), f u := by
      convert hshift₂ using 2 <;> ring
    have h₃ := intervalIntegral.integral_add_adjacent_intervals
      (rank_interval_integrable hf le_rfl (sub_nonneg.mpr hab) (by linarith))
      (rank_interval_integrable hf (sub_nonneg.mpr hab) (by linarith) (hlen.trans hs₁))
    have h₄ := intervalIntegral.integral_add_adjacent_intervals
      (rank_interval_integrable hf le_rfl (by linarith) (hlen.trans hs₁))
      (rank_interval_integrable hf (by linarith) hlen hs₁)
    have hpos : 0 ≤ ∫ u in (b-a)+(e-d)..s, f u :=
      intervalIntegral.integral_nonneg_of_forall hlen fun u => le_max_right _ _
    change (∫ u in Ioo b d, Q i u) - (∫ u in Ioo a e, Q i u) ≤ ∫ u in 0..s, f u
    rw [← rank_interval_as_integral _ hbd, ← rank_interval_as_integral _ (hab.trans (hbd.trans hde))]
    linarith [hneg ha hab ((hbd.trans hde).trans he), hneg ((ha.trans hab).trans hbd) hde he]
  have hm := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.sum_sub_distrib] at hm
  have hK : K*(total r-total p) ≤ max K 0*s :=
    (mul_le_mul_of_nonneg_right (le_max_left K 0) (sub_nonneg.mpr htotal)).trans
      (mul_le_mul_of_nonneg_left hs (le_max_right K 0))
  unfold cutObjective
  linarith

theorem floor_error_bound {Q : Family n} (hQ : rankInput Q) (hn : 0 < n)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) (hs : (n : ℝ)*η ≤ 1)
    {p : Vec n} (hp : feasible p) :
    cutObjective Q K p ≤ floorMaximum Q K η + floorError Q K η := by
  obtain ⟨r, hr, hpr, hgap, hface⟩ := raise_to_floor hp hη
  have h := objective_loss_of_raise hQ K hp hr hpr hgap hs
  have hrmax : cutObjective Q K r ≤ floorMaximum Q K η := by
    rcases hface with hf | hf
    · obtain ⟨q, hq, hmax⟩ := floorMaximum_attained hQ K hη hs
      unfold floorMaximum
      rw [hmax.csSup_eq]
      exact hmax.2 ⟨r, hf, rfl⟩
    · rw [face_objective Q K hf]
      exact face_le_floorMaximum hQ hn K hη hs
  unfold floorError
  linarith

theorem floorError_nonnegative_holdings {Q : Family n} (K : ℝ)
    (hNonneg : ∀ i u, u ∈ Ioo (0 : ℝ) 1 → 0 ≤ Q i u)
    {η : ℝ} (hη : 0 ≤ η) (hs : (n : ℝ)*η ≤ 1) :
    floorError Q K η = max K 0 * ((n : ℝ)*η) := by
  have hs₀ : 0 ≤ (n : ℝ)*η := by positivity
  have he (i : Fin n) : (∫ u in 0..((n : ℝ)*η), max (-Q i u) 0) = 0 := by
    rw [rank_interval_as_integral _ hs₀]
    calc
      _ = ∫ u in Ioo 0 ((n : ℝ)*η), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        exact max_eq_right (neg_nonpos.mpr (hNonneg i u ⟨hu.1, hu.2.trans_le hs⟩))
      _ = 0 := by simp
  simp [floorError, he]

end Basket
