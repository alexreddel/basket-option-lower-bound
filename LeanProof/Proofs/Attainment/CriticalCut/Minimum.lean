import LeanProof.Proofs.Attainment.CriticalCut.Average

/-! Compactness and boundary improvements for the critical middle-average minimization. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

set_option maxHeartbeats 1000000

namespace Basket

variable {n : ℕ}

private theorem middleMass_eq_objective_zero {Q : Family n} (p : Vec n) :
    middleMass Q p = meanSum Q - cutObjective Q 0 p := by
  simp [cutObjective, middleMass, lowerRank_eq_total_sub]

theorem continuousOn_middleMass {Q : Family n} (hQ : rankInput Q) :
    ContinuousOn (middleMass Q) {p : Vec n | feasible p} := by
  have hc : ContinuousOn (fun _ : Vec n => meanSum Q) {p | feasible p} := continuousOn_const
  have h := hc.sub (continuousOn_objective hQ 0)
  exact h.congr fun p _ => middleMass_eq_objective_zero p

private def coordinateAverage (Q : Family n) (p : Vec n) (i : Fin n) : ℝ :=
  (∫ u in Ioo (lowerRank p i) (1 - p i), Q i u) / (1 - total p)

private theorem sum_coordinateAverage (Q : Family n) (p : Vec n) :
    (∑ i, coordinateAverage Q p i) = middleAverage Q p := by
  simp only [coordinateAverage, middleAverage, middleMass, Finset.sum_div]

private theorem middle_interval_width (p : Vec n) (i : Fin n) :
    1 - p i - lowerRank p i = 1 - total p := by
  rw [lowerRank_eq_total_sub]
  ring

private theorem middle_interval_integrable {Q : Family n} (hQ : rankInput Q)
    {p : Vec n} (hp : feasible p) (i : Fin n) :
    IntegrableOn (Q i) (Ioo (lowerRank p i) (1 - p i)) := by
  obtain ⟨ha, -, hb⟩ := feasible_cut_bounds hp i
  rw [← lowerRank_eq_total_sub] at ha
  exact (hQ i).2.2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)

private theorem le_coordinateAverage {Q : Family n} (hQ : rankInput Q)
    {p : Vec n} (hp : feasible p) (hP : total p < 1) (i : Fin n) (c : ℝ)
    (h : ∀ u ∈ Ioo (lowerRank p i) (1 - p i), c ≤ Q i u) :
    c ≤ coordinateAverage Q p i := by
  have hcomp := setIntegral_mono_on
    (integrableOn_const (C := c) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    (middle_interval_integrable hQ hp i) measurableSet_Ioo h
  rw [coordinateAverage, le_div_iff₀ (sub_pos.mpr hP)]
  simpa [integral_const, measureReal_restrict_apply_univ,
    Real.volume_real_Ioo_of_le (lowerRank_lt_upperRank hP i).le,
    middle_interval_width, mul_comm] using hcomp

private theorem coordinateAverage_le {Q : Family n} (hQ : rankInput Q)
    {p : Vec n} (hp : feasible p) (hP : total p < 1) (i : Fin n) (c : ℝ)
    (h : ∀ u ∈ Ioo (lowerRank p i) (1 - p i), Q i u ≤ c) :
    coordinateAverage Q p i ≤ c := by
  have hcomp := setIntegral_mono_on (middle_interval_integrable hQ hp i)
    (integrableOn_const (C := c) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    measurableSet_Ioo h
  rw [coordinateAverage, div_le_iff₀ (sub_pos.mpr hP)]
  simpa [integral_const, measureReal_restrict_apply_univ,
    Real.volume_real_Ioo_of_le (lowerRank_lt_upperRank hP i).le,
    middle_interval_width, mul_comm] using hcomp

private theorem tendsto_coordinateAverage_boundary {Q : Family n} (hQ : rankInput Q)
    {i : Fin n} {p : Vec n} (hp : total p = 1) {v : ℕ → Vec n}
    (hv : ∀ k, feasible (v k) ∧ total (v k) < 1)
    (hvp : Tendsto v atTop (𝓝 p))
    (hC : ContinuousAt (Q i) (1 - p i)) :
    Tendsto (fun k => coordinateAverage Q (v k) i) atTop (𝓝 (Q i (1 - p i))) := by
  let x := 1 - p i
  have h₁ : Tendsto (fun k => lowerRank (v k) i) atTop (𝓝 x) := by
    have he : lowerRank p i = x := by rw [lowerRank_eq_total_sub, hp]
    rw [← he]
    exact (continuous_lowerRank i).continuousAt.tendsto.comp hvp
  have h₂ : Tendsto (fun k => 1 - v k i) atTop (𝓝 x) :=
    (continuous_const.sub (continuous_apply i)).continuousAt.tendsto.comp hvp
  refine Metric.tendsto_nhds.2 fun e he => ?_
  have hCe : ∀ᶠ u in 𝓝 x, dist (Q i u) (Q i x) < e / 2 :=
    (Metric.tendsto_nhds.1 hC.tendsto (e / 2) (half_pos he))
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp hCe
  filter_upwards [Metric.tendsto_nhds.1 h₁ δ hδ, Metric.tendsto_nhds.1 h₂ δ hδ] with k hk₁ hk₂
  rw [Real.dist_eq, abs_lt] at hk₁ hk₂ ⊢
  have hq (u : ℝ) (hu : u ∈ Ioo (lowerRank (v k) i) (1 - v k i)) :
      Q i x - e / 2 ≤ Q i u ∧ Q i u ≤ Q i x + e / 2 := by
    have hux : dist u x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, hk₁.1, hk₂.2]
    have hc := hbound hux
    rw [Real.dist_eq, abs_lt] at hc
    constructor <;> linarith [hc.1, hc.2]
  have hlo := le_coordinateAverage hQ (hv k).1 (hv k).2 i (Q i x - e / 2)
    (fun u hu => (hq u hu).1)
  have hhi := coordinateAverage_le hQ (hv k).1 (hv k).2 i (Q i x + e / 2)
    (fun u hu => (hq u hu).2)
  change -(e : ℝ) < coordinateAverage Q (v k) i - Q i x ∧
    coordinateAverage Q (v k) i - Q i x < e
  constructor <;> linarith

/-- A minimizing sequence has a feasible limit. A noncollapsing limit minimizes
the ratio, while a collapsing limit with positive coordinates has limiting value
given by the sum at its endpoint cuts. -/
theorem exists_middleAverage_limit {Q : Family n} (hQ : rankInput Q)
    (hC : ∀ i, ContinuousOn (Q i) (Ioo (0 : ℝ) 1)) (hn : 2 ≤ n)
    (hlo : ∀ i, ∃ L : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, L ≤ Q i u)
    (hhi : ∀ i (M : ℝ), ∃ u ∈ Ioo (0 : ℝ) 1, M ≤ Q i u) :
    ∃ p : Vec n, feasible p ∧
      ((total p < 1 ∧ ∀ q, feasible q → total q < 1 →
          middleAverage Q p ≤ middleAverage Q q) ∨
       (total p = 1 ∧ (∀ i, 0 < p i) ∧ ∀ q, feasible q → total q < 1 →
          (∑ i, Q i (1 - p i)) ≤ middleAverage Q q)) := by
  choose L hL using hlo
  let S := {r : ℝ | ∃ q : Vec n, feasible q ∧ total q < 1 ∧ middleAverage Q q = r}
  have hS : S.Nonempty :=
    ⟨middleAverage Q 0, 0, feasible_zero, by simp [total], rfl⟩
  have hiOn (q : Vec n) (hq : feasible q) (i : Fin n) :
      Ioo (lowerRank q i) (1 - q i) ⊆ Ioo (0 : ℝ) 1 := by
    obtain ⟨ha, -, hb⟩ := feasible_cut_bounds hq i
    rw [← lowerRank_eq_total_sub] at ha
    exact Ioo_subset_Ioo ha hb
  have hSlo : BddBelow S := by
    refine ⟨∑ i, L i, ?_⟩
    rintro r ⟨q, hq, hQq, rfl⟩
    rw [← sum_coordinateAverage]
    exact Finset.sum_le_sum fun i _ =>
      le_coordinateAverage hQ hq hQq i (L i) fun u hu => hL i u (hiOn q hq i hu)
  obtain ⟨s, -, hs, hsS⟩ := exists_seq_tendsto_sInf hS hSlo
  choose v hv hvlt hvs using hsS
  obtain ⟨p, hp, k, hk, hkv⟩ := (compact_feasible n).tendsto_subseq hv
  let w := v ∘ k
  have hw (j : ℕ) : feasible (w j) ∧ total (w j) < 1 := ⟨hv _, hvlt _⟩
  have hws : Tendsto (fun j => middleAverage Q (w j)) atTop (𝓝 (sInf S)) := by
    simpa only [w, Function.comp_def, hvs] using hs.comp hk.tendsto_atTop
  have hbelow (q : Vec n) (hq : feasible q) (hq' : total q < 1) :
      sInf S ≤ middleAverage Q q := csInf_le hSlo ⟨q, hq, hq', rfl⟩
  refine ⟨p, hp, ?_⟩
  rcases lt_or_eq_of_le hp.2 with hp' | hp'
  · left
    refine ⟨hp', ?_⟩
    have hmass := (continuousOn_middleMass hQ p hp).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hkv, Filter.Eventually.of_forall fun j => (hw j).1⟩)
    have htotal : Continuous (total : Vec n → ℝ) := by unfold total; fun_prop
    have hratio : Tendsto (fun j => middleAverage Q (w j)) atTop (𝓝 (middleAverage Q p)) :=
      hmass.div (tendsto_const_nhds.sub (htotal.continuousAt.tendsto.comp hkv))
        (sub_ne_zero.mpr hp'.ne')
    rw [tendsto_nhds_unique hratio hws]
    exact hbelow
  · right
    have hpos (i : Fin n) : 0 < p i := by
      by_contra! hi
      have hiz : p i = 0 := le_antisymm hi (hp.1 i)
      let M := sInf S + 1 - ∑ j ∈ Finset.univ.erase i, L j
      obtain ⟨u, hu, huM⟩ := hhi i M
      have hlower : Tendsto (fun j => lowerRank (w j) i) atTop (𝓝 1) := by
        simpa [lowerRank_eq_total_sub, hp', hiz, w, Function.comp_def] using
          (continuous_lowerRank i).continuousAt.tendsto.comp hkv
      have hbad : ∀ᶠ j in atTop, sInf S + 1 ≤ middleAverage Q (w j) := by
        filter_upwards [hlower.eventually (lt_mem_nhds hu.2)] with j hj
        have hbig : M ≤ coordinateAverage Q (w j) i := by
          refine le_coordinateAverage hQ (hw j).1 (hw j).2 i M ?_
          intro y hy
          exact huM.trans ((hQ i).2.1 hu (hiOn (w j) (hw j).1 i hy)
            ((show u < lowerRank (w j) i from hj).trans hy.1).le)
        rw [← sum_coordinateAverage, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have hother : (∑ a ∈ Finset.univ.erase i, L a) ≤
            ∑ a ∈ Finset.univ.erase i, coordinateAverage Q (w j) a :=
          Finset.sum_le_sum fun a _ => le_coordinateAverage hQ (hw j).1 (hw j).2 a (L a)
            (fun y hy => hL a y (hiOn (w j) (hw j).1 a hy))
        dsimp [M] at hbig
        linarith
      have hc := ge_of_tendsto hws hbad
      linarith
    refine ⟨hp', hpos, ?_⟩
    have hlim (i : Fin n) :
        Tendsto (fun j => coordinateAverage Q (w j) i) atTop (𝓝 (Q i (1 - p i))) := by
      have ha : lowerRank p i = 1 - p i := by rw [lowerRank_eq_total_sub, hp']
      have hv : 1 - p i ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨?_, by linarith [hpos i]⟩
        rw [← ha]
        exact lowerRank_pos hn hpos i
      exact tendsto_coordinateAverage_boundary hQ hp' hw hkv
        ((hC i _ hv).continuousAt (isOpen_Ioo.mem_nhds hv))
    have hratio : Tendsto (fun j => middleAverage Q (w j)) atTop (𝓝 (∑ i, Q i (1 - p i))) := by
      simpa only [sum_coordinateAverage] using
        tendsto_finsetSum Finset.univ (fun i _ => hlim i)
    rw [tendsto_nhds_unique hratio hws]
    exact hbelow

private theorem integral_affine_middle (a b c d x : ℝ) (hab : a ≤ b) :
    (∫ u in Ioo a b, c + d * (u - x)) =
      (c + d * ((a + b) / 2 - x)) * (b - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have h₁ : IntervalIntegrable (fun u : ℝ => u - x) volume a b :=
    (continuous_id.sub continuous_const).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun u : ℝ => d * (u - x)) volume a b :=
    h₁.const_mul d
  have hi : IntervalIntegrable (fun u : ℝ => u) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable a b) h₂,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- At the face where the middle intervals have collapsed, their common small
expansion towards lower ranks strictly improves the objective. -/
theorem exists_better_than_collapsing_middle {Q : Family n} (hQ : rankInput Q)
    (hn : 3 ≤ n) (d : Family n)
    (hd : ∀ i u, u ∈ Ioo (0 : ℝ) 1 → HasDerivAt (Q i) (d i u) u ∧ 0 < d i u)
    {p : Vec n} (hp : total p = 1) (hpos : ∀ i, 0 < p i) :
    ∃ q : Vec n, feasible q ∧ total q < 1 ∧
      middleAverage Q q < ∑ i, Q i (1 - p i) := by
  let N : ℝ := n
  have hN : 3 ≤ N := by
    dsimp [N]
    exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have hn' : 2 ≤ n := by omega
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by simp; omega)
  have ht₂ : 1 / N < 1 / 2 := by
    apply (div_lt_iff₀ hNpos).2
    linarith
  let shift (e : ℝ) : Vec n := fun i => p i - e / N
  let x (i : Fin n) := 1 - p i
  let c (i : Fin n) := d i (x i) * (1 / 2 - 1 / N) / 2
  have hx (i : Fin n) : x i ∈ Ioo (0 : ℝ) 1 := by
    have h := lowerRank_pos (p := p) hn' hpos i
    rw [lowerRank_eq_total_sub, hp] at h
    exact ⟨h, by dsimp [x]; linarith [hpos i]⟩
  have hc (i : Fin n) : 0 < c i :=
    half_pos (mul_pos (hd i (x i) (hx i)).2 (sub_pos.mpr ht₂))
  have hnear (i : Fin n) : ∃ δ > 0, ∀ u : ℝ, |u - x i| < δ →
      Q i u ≤ Q i (x i) + d i (x i) * (u - x i) + c i * |u - x i| := by
    have he := (hd i (x i) (hx i)).1.isLittleO.bound (hc i)
    obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have h := hbound (show dist u (x i) < δ by simpa [Real.dist_eq] using hu)
    simp only [Real.norm_eq_abs, smul_eq_mul] at h
    have h' := (le_abs_self (Q i u - Q i (x i) - (u - x i) * d i (x i))).trans h
    linarith
  choose δ hδ hbound using hnear
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ ∀ i, e < δ i ∧ 0 < shift e i := by
    have he₀ : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
    refine he₀.and (Filter.eventually_all.2 fun i => ?_)
    have he₁ : ∀ᶠ e : ℝ in 𝓝[>] 0, e < δ i :=
      nhdsWithin_le_nhds (gt_mem_nhds (hδ i))
    have hs : Tendsto (fun e => shift e i) (𝓝[>] 0) (𝓝 (p i)) := by
      have h : Continuous (fun e : ℝ => p i - e / N) := by fun_prop
      have h0 : ContinuousAt (fun e : ℝ => p i - e / N) 0 := h.continuousAt
      have := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [shift] using this
    exact he₁.and (hs.eventually (lt_mem_nhds (hpos i)))
  obtain ⟨e, he, hei⟩ := hevent.exists
  let q := shift e
  have ht : total q = 1 - e := by
    simp only [q, shift, total, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change total p - N * (e / N) = 1 - e
    rw [hp]
    field_simp
  have hq : feasible q := ⟨fun i => (hei i).2.le, by rw [ht]; linarith⟩
  have hqt : total q < 1 := by rw [ht]; linarith
  have hct (i : Fin n) : coordinateAverage Q q i < Q i (x i) := by
    let a := lowerRank q i
    let b := 1 - q i
    have hwidth : b - a = e := by rw [show b - a = 1 - total q from middle_interval_width q i, ht]; ring
    have hb : b = x i + e / N := by dsimp [b, q, shift, x]; ring
    have ha : a = x i + e / N - e := by linarith
    have hab : a < b := by linarith
    have hsmall : e / N < e := by
      apply (div_lt_iff₀ hNpos).2
      nlinarith
    have heN : 0 ≤ e / N := div_nonneg he.le hNpos.le
    have hdec (u : ℝ) (hu : u ∈ Ioo a b) :
        Q i u ≤ (Q i (x i) + c i * e) + d i (x i) * (u - x i) := by
      have hdist : |u - x i| < e := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have h := hbound i u (hdist.trans (hei i).1)
      have hh := mul_le_mul_of_nonneg_left hdist.le (hc i).le
      linarith
    have hlin : IntegrableOn (fun u : ℝ => Q i (x i) + c i * e + d i (x i) * (u - x i))
        (Ioo a b) := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      apply Continuous.intervalIntegrable
      fun_prop
    have hI := setIntegral_mono_on (middle_interval_integrable hQ hq i)
      hlin measurableSet_Ioo hdec
    rw [integral_affine_middle _ _ _ _ _ hab.le, hwidth, ha, hb] at hI
    unfold coordinateAverage
    rw [div_lt_iff₀ (sub_pos.mpr hqt), ht]
    have hv : (x i + e / N - e + (x i + e / N)) / 2 - x i =
        -(1 / 2 - 1 / N) * e := by ring
    rw [hv] at hI
    have hneg : 0 < c i * e := mul_pos (hc i) he
    have hprod : d i (x i) * (-(1 / 2 - 1 / N) * e) = -(2 * c i * e) := by
      dsimp [c]
      ring
    rw [hprod] at hI
    have hmult := mul_pos hneg he
    nlinarith
  refine ⟨q, hq, hqt, ?_⟩
  rw [← sum_coordinateAverage]
  exact Finset.sum_lt_sum_of_nonempty hnonempty (fun i _ => hct i)

private theorem rank_interval_add {Q : Family n} (hQ : rankInput Q) (i : Fin n)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    (∫ u in Ioo a b, Q i u) + (∫ u in Ioo b c, Q i u) = ∫ u in Ioo a c, Q i u := by
  have hi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      IntervalIntegrable (Q i) volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).2 <|
      (hQ i).2.2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hx hy) le_rfl)
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hi ha hab (hbc.trans hc)) (hi (ha.trans hab) hbc hc)
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_of_le (hab.trans hbc), integral_Ioc_eq_integral_Ioo] using h

private theorem lower_const_mul_le_integral {Q : Family n} (hQ : rankInput Q) (i : Fin n)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ u ∈ Ioo a b, c ≤ Q i u) :
    c * (b - a) ≤ ∫ u in Ioo a b, Q i u := by
  have hi : IntegrableOn (Q i) (Ioo a b) :=
    (hQ i).2.2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)
  have hcomp := setIntegral_mono_on
    (integrableOn_const (C := c) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    hi measurableSet_Ioo h
  simpa [integral_const, measureReal_restrict_apply_univ,
    Real.volume_real_Ioo_of_le hab, mul_comm] using hcomp

/-- A zero cut cannot minimize the middle-average ratio when the middle rank
interval has positive width. -/
theorem exists_better_than_zero_cut {Q : Family n} (hQ : rankInput Q)
    (hlo : ∀ i, ∃ L : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, L ≤ Q i u)
    (hhi : ∀ i (M : ℝ), ∃ u ∈ Ioo (0 : ℝ) 1, M ≤ Q i u)
    {p : Vec n} (hp : feasible p) (hP : total p < 1) (i : Fin n) (hi : p i = 0) :
    ∃ q : Vec n, feasible q ∧ total q < 1 ∧ middleAverage Q q < middleAverage Q p := by
  choose L hL using hlo
  let M := middleAverage Q p - (∑ j ∈ Finset.univ.erase i, L j) + 1
  obtain ⟨v, hv, hvM⟩ := hhi i M
  let t := min (1 - total p) (1 - v) / 2
  have ht : 0 < t := half_pos (lt_min (sub_pos.mpr hP) (sub_pos.mpr hv.2))
  have htP : t < 1 - total p := by
    have h := min_le_left (1 - total p) (1 - v)
    dsimp [t] at ht ⊢
    linarith
  have htv : v < 1 - t := by
    have h := min_le_right (1 - total p) (1 - v)
    dsimp [t] at ht ⊢
    linarith
  let q := varyCut p i t
  have hqsum : total q = total p + t := total_varyCut p i t
  have hqP : total q < 1 := by rw [hqsum]; linarith
  have hq : feasible q := by
    refine ⟨fun j => ?_, hqP.le⟩
    by_cases hj : j = i
    · simp only [q, varyCut, hj, ite_true]
      exact add_nonneg (hp.1 i) ht.le
    · simpa only [q, varyCut, hj, ite_false, add_zero] using hp.1 j
  have ha (j : Fin n) : 0 ≤ lowerRank p j := by
    rw [lowerRank_eq_total_sub]
    exact (feasible_cut_bounds hp j).1
  let rem (j : Fin n) : ℝ :=
    if j = i then ∫ u in Ioo (1 - t) 1, Q j u
    else ∫ u in Ioo (lowerRank p j) (lowerRank p j + t), Q j u
  have hdiff : middleMass Q p = middleMass Q q + ∑ j, rem j := by
    unfold middleMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      have hh : lowerRank p i ≤ 1 - t := by
        rw [lowerRank_eq_total_sub, hi]
        linarith
      simpa only [q, lowerRank_varyCut, ite_true, add_zero, varyCut, hi, sub_zero,
        zero_add, rem] using (rank_interval_add hQ i (ha i) hh (by linarith : 1 - t ≤ 1) le_rfl).symm
    · have hh : lowerRank p j + t ≤ 1 - p j := by
        rw [lowerRank_eq_total_sub]
        linarith
      simpa only [q, lowerRank_varyCut, hj, ite_false, add_zero, varyCut, rem, add_comm] using
        (rank_interval_add hQ j (ha j) (le_add_of_nonneg_right ht.le) hh
          (by linarith [hp.1 j] : 1 - p j ≤ 1)).symm
  have hremi : M * t ≤ rem i := by
    have hh := lower_const_mul_le_integral hQ i (hv.1.le.trans htv.le)
      (by linarith : 1 - t ≤ 1) le_rfl (c := M) (fun u hu =>
        hvM.trans ((hQ i).2.1 hv ⟨hv.1.trans (htv.trans hu.1), hu.2⟩
          (htv.trans hu.1).le))
    simpa [rem, show 1 - (1 - t) = t by ring] using hh
  have hremj (j : Fin n) (hj : j ≠ i) : L j * t ≤ rem j := by
    have hbr : lowerRank p j + t ≤ 1 := by
      rw [lowerRank_eq_total_sub]
      linarith [hp.1 j]
    have hh := lower_const_mul_le_integral hQ j (ha j) (le_add_of_nonneg_right ht.le) hbr
      (c := L j) (fun u hu => hL j u (Ioo_subset_Ioo (ha j) hbr hu))
    simpa [rem, hj, show lowerRank p j + t - lowerRank p j = t by ring] using hh
  have hrem : (middleAverage Q p + 1) * t ≤ ∑ j, rem j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hh : (∑ j ∈ Finset.univ.erase i, L j) * t ≤
        ∑ j ∈ Finset.univ.erase i, rem j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj => hremj j (Finset.ne_of_mem_erase hj)
    dsimp [M] at hremi
    linarith
  refine ⟨q, hq, hqP, ?_⟩
  have hmass : middleAverage Q p * (1 - total p) = middleMass Q p :=
    div_mul_cancel₀ _ (sub_pos.mpr hP).ne'
  rw [show middleAverage Q q = middleMass Q q / (1 - total q) from rfl,
    div_lt_iff₀ (sub_pos.mpr hqP), hqsum]
  linarith

/-- Existence of the paper's interior cut minimizer and equality of all its
branch levels with the critical strike. -/
theorem exists_criticalStrike {Q : Family n} (hQ : rankInput Q) (hn : 3 ≤ n)
    (d : Family n)
    (hd : ∀ i u, u ∈ Ioo (0 : ℝ) 1 → HasDerivAt (Q i) (d i u) u ∧ 0 < d i u)
    (hlo : ∀ i, ∃ L : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, L ≤ Q i u)
    (hhi : ∀ i (M : ℝ), ∃ u ∈ Ioo (0 : ℝ) 1, M ≤ Q i u) :
    ∃ p : Vec n, interiorCuts p ∧
      (∀ q, feasible q → total q < 1 → middleAverage Q p ≤ middleAverage Q q) ∧
      (∀ i, tailLevel Q p i = middleAverage Q p) := by
  have hC (i : Fin n) : ContinuousOn (Q i) (Ioo (0 : ℝ) 1) :=
    fun u hu => (hd i u hu).1.continuousAt.continuousWithinAt
  obtain ⟨p, hp, hnoncoll | hcoll⟩ := exists_middleAverage_limit hQ hC (by omega) hlo hhi
  · obtain ⟨hP, hmin⟩ := hnoncoll
    have hpos (i : Fin n) : 0 < p i := by
      by_contra! hi
      obtain ⟨q, hq, hqP, hbetter⟩ := exists_better_than_zero_cut hQ hlo hhi hp hP i
        (le_antisymm hi (hp.1 i))
      exact hbetter.not_ge (hmin q hq hqP)
    exact ⟨p, ⟨hpos, hP⟩, hmin, fun i =>
      tailLevel_eq_middleAverage_of_min hQ hC (by omega) ⟨hpos, hP⟩ hmin i⟩
  · obtain ⟨hP, hpos, hmin⟩ := hcoll
    obtain ⟨q, hq, hqP, hbetter⟩ := exists_better_than_collapsing_middle hQ hn d hd hP hpos
    exact False.elim (hbetter.not_ge (hmin q hq hqP))

end Basket
