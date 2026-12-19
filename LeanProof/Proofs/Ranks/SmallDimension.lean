import LeanProof.Proofs.Ranks.LowerBound
import LeanProof.Proofs.Gaussian.NormalDistribution

/-! Exact rank constructions for one and two holdings. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Basket

private theorem integral_call_of_cuts {A : ℝ → ℝ} (hA : Integrable A uniform01)
    {K a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hlo : ∀ u ∈ Ioo 0 a, K ≤ A u) (hmid : ∀ u ∈ Ioo a b, A u ≤ K)
    (hhi : ∀ u ∈ Ioo b 1, K ≤ A u) :
    (∫ u, max (A u - K) 0 ∂uniform01) =
      (∫ u in Ioo 0 a, A u) + (∫ u in Ioo b 1, A u) - K * (a + (1 - b)) := by
  let f (u : ℝ) := A u - K
  let L := Ioo (0 : ℝ) a
  let R := Ioo b (1 : ℝ)
  have hf : Integrable f uniform01 := hA.sub (integrable_const K)
  let : NullSingletonClass uniform01 := by unfold uniform01; infer_instance
  have hae : (fun u => max (A u - K) 0) =ᵐ[uniform01] (fun u => L.indicator f u + R.indicator f u) := by
    filter_upwards [ae_rank_mem, uniform01.ae_ne a, uniform01.ae_ne b] with u hu hua hub
    rcases lt_or_gt_of_ne hua with hla | hal
    · have hl : u ∈ L := ⟨hu.1, hla⟩
      have hr : u ∉ R := fun hr => (not_lt_of_ge (hla.le.trans hab)) hr.1
      rw [max_eq_left (sub_nonneg.mpr (hlo u hl))]
      simp [L, R, f, hl, hr]
    · rcases lt_or_gt_of_ne hub with hlb | hbl
      · have hl : u ∉ L := fun hl => hal.not_gt hl.2
        have hr : u ∉ R := fun hr => hlb.not_gt hr.1
        rw [max_eq_right (sub_nonpos.mpr (hmid u ⟨hal, hlb⟩))]
        simp [L, R, hl, hr]
      · have hl : u ∉ L := fun hl => hal.not_gt hl.2
        have hr : u ∈ R := ⟨hbl, hu.2⟩
        rw [max_eq_left (sub_nonneg.mpr (hhi u hr))]
        simp [L, R, f, hl, hr]
  rw [integral_congr_ae hae, integral_add (hf.indicator measurableSet_Ioo)
    (hf.indicator measurableSet_Ioo), integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ioo]
  have hL : uniform01.restrict L = volume.restrict L :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl (hab.trans hb))
  have hR : uniform01.restrict R = volume.restrict R :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo (ha.trans hab) le_rfl)
  have hLi : Integrable A (volume.restrict L) :=
    hL ▸ hA.mono_measure Measure.restrict_le_self
  have hRi : Integrable A (volume.restrict R) :=
    hR ▸ hA.mono_measure Measure.restrict_le_self
  have hLc : IsFiniteMeasure (volume.restrict L) := hL ▸ inferInstanceAs
    (IsFiniteMeasure (uniform01.restrict L))
  have hRc : IsFiniteMeasure (volume.restrict R) := hR ▸ inferInstanceAs
    (IsFiniteMeasure (uniform01.restrict R))
  rw [hL, hR]
  dsimp only [f]
  rw [integral_sub hLi (integrable_const K), integral_sub hRi (integrable_const K)]
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, L, R,
    Real.volume_real_Ioo_of_le ha, Real.volume_real_Ioo_of_le hb, sub_zero]
  ring

private theorem simultaneous_of_rank_exact {n : ℕ} (hn : 0 < n) {Q : Family n} (hQ : rankInput Q)
    {ranks : Measure (Vec n)} (hranks : rankCouples ranks)
    (hexact : ∀ K : ℝ, ∃ p : Vec n, feasible p ∧
      call (Measure.map (holdings Q) ranks) K = cutObjective Q K p) :
    simultaneous Q (cutObjective Q) := by
  have hmeas (i : Fin n) := (hQ i).1
  have hcouples := rankCouples_holdings hmeas hranks
  refine ⟨Measure.map (holdings Q) ranks, hcouples, ?_⟩
  intro K
  obtain ⟨p, hp, heq⟩ := hexact K
  refine ⟨p, hp, heq, ?_, ?_⟩
  · intro q hq
    rw [← heq]
    exact objective_le_rankCall hQ hranks K hq
  · intro other hother
    rw [heq]
    exact lowerBound n hn Q hQ other hother K p hp

/-- With one holding, all exercise sets are upper rank intervals. -/
theorem one_holding {Q : Family 1} (hQ : rankInput Q) :
    simultaneous Q (cutObjective Q) := by
  let v (u : ℝ) : Vec 1 := fun _ => u
  have hv : Measurable v := measurable_pi_iff.mpr fun _ => measurable_id
  have ranks : rankCouples (Measure.map v uniform01) := by
    refine ⟨⟨by rw [Measure.map_apply hv MeasurableSet.univ]; simp⟩, ?_⟩
    intro i
    rw [Measure.map_map (measurable_pi_apply i) hv]
    exact Measure.map_id
  apply simultaneous_of_rank_exact (by norm_num) hQ ranks
  intro K
  let s := {u | u ∈ Ioo (0 : ℝ) 1 ∧ Q 0 u < K}
  have hsub : s ⊆ Ioo (0 : ℝ) 1 := fun _ hu => hu.1
  have hupper : BddAbove s := ⟨1, fun _ hu => (hsub hu).2.le⟩
  have hexists : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
      (∀ u ∈ Ioo 0 b, Q 0 u ≤ K) ∧ (∀ u ∈ Ioo b 1, K ≤ Q 0 u) := by
    by_cases hs : s.Nonempty
    · refine ⟨sSup s, ?_, csSup_le hs fun u hu => (hsub hu).2.le, ?_, ?_⟩
      · obtain ⟨u, hu⟩ := hs
        exact (hsub hu).1.le.trans (le_csSup hupper hu)
      · intro u hu
        obtain ⟨y, hy, huy⟩ := (lt_csSup_iff hupper hs).mp hu.2
        exact ((hQ 0).2.1 ⟨hu.1, huy.trans (hsub hy).2⟩ (hsub hy) huy.le).trans hy.2.le
      · intro u hu
        by_contra! h
        have hub := le_csSup hupper (show u ∈ s from
          ⟨⟨lt_of_le_of_lt (by
            obtain ⟨y, hy⟩ := hs
            exact (hsub hy).1.le.trans (le_csSup hupper hy)) hu.1, hu.2⟩, h⟩)
        exact hu.1.not_ge hub
    · refine ⟨0, le_rfl, zero_le_one, by simp, ?_⟩
      intro u hu
      by_contra! h
      exact hs ⟨u, hu, h⟩
  obtain ⟨b, hb, hb₁, hmid, hhi⟩ := hexists
  let p : Vec 1 := fun _ => 1 - b
  have hpTotal : total p = 1 - b := by simp [total, p]
  have hp : feasible p := ⟨fun _ => sub_nonneg.mpr hb₁, by rw [hpTotal]; linarith⟩
  refine ⟨p, hp, ?_⟩
  rw [objective_eq_tails hQ K hp, hpTotal]
  simp only [Fin.sum_univ_one, p, sub_self, Ioo_self, setIntegral_empty, zero_add]
  have hbb : 1 - (1 - b) = b := by ring
  rw [hbb]
  have hcall : call (Measure.map (holdings Q) (Measure.map v uniform01)) K =
      ∫ u, max (Q 0 u - K) 0 ∂uniform01 := by
    rw [Measure.map_map (measurable_holdings fun i => (hQ i).1) hv]
    unfold call
    rw [integral_map ((measurable_holdings fun i => (hQ i).1).comp hv).aemeasurable
      (show Measurable (fun x : Vec 1 => max (total x - K) 0) from by unfold total; fun_prop).aestronglyMeasurable]
    simp [holdings, v, total]
  rw [hcall, integral_call_of_cuts (hQ 0).2.2 le_rfl hb hb₁ (by simp) hmid hhi]
  simp

private theorem reflect_preimage (a b : ℝ) :
    (fun u : ℝ => 1 - u) ⁻¹' Ioo a b = Ioo (1 - b) (1 - a) := by
  ext u
  change a < 1 - u ∧ 1 - u < b ↔ 1 - b < u ∧ u < 1 - a
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem uniform01_reflect :
    MeasurePreserving (fun u : ℝ => 1 - u) uniform01 uniform01 := by
  have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
  simpa [uniform01, reflect_preimage] using h

private theorem integral_reflect {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    (∫ u in Ioo a b, f (1 - u)) = ∫ u in Ioo (1 - b) (1 - a), f u := by
  have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (s := Ioo (1 - b) (1 - a)) measurableSet_Ioo
  rw [reflect_preimage] at h
  have ha : 1 - (1 - a) = a := by ring
  have hb : 1 - (1 - b) = b := by ring
  rw [ha, hb] at h
  rw [← integral_map h.aemeasurable hf.aestronglyMeasurable, h.map_eq]

private theorem exists_interval_of_ordConnected {s : Set ℝ}
    (hsub : s ⊆ Ioo (0 : ℝ) 1) (hc : s.OrdConnected) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ Ioo a b ⊆ s ∧ s ⊆ Icc a b := by
  by_cases hs : s.Nonempty
  · have hbelow : BddBelow s := ⟨0, fun _ hu => (hsub hu).1.le⟩
    have habove : BddAbove s := ⟨1, fun _ hu => (hsub hu).2.le⟩
    have hbound : s ⊆ Icc (sInf s) (sSup s) := fun _ hu =>
      ⟨csInf_le hbelow hu, le_csSup habove hu⟩
    refine ⟨sInf s, sSup s, le_csInf hs (fun u hu => (hsub hu).1.le),
      ?_, csSup_le hs (fun u hu => (hsub hu).2.le), ?_, hbound⟩
    · obtain ⟨u, hu⟩ := hs
      exact (hbound hu).1.trans (hbound hu).2
    · intro u hu
      obtain ⟨x, hx, hxu⟩ := (csInf_lt_iff hbelow hs).mp hu.1
      obtain ⟨y, hy, huy⟩ := (lt_csSup_iff habove hs).mp hu.2
      exact hc.out hx hy ⟨hxu.le, huy.le⟩
  · have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    exact ⟨0, 0, le_rfl, le_rfl, zero_le_one, by simp [he], by simp [he]⟩

/-- With two holdings, the same opposite-rank coupling is sharp at every
strike. Convexity in normal score makes the lower-than-strike set an interval. -/
theorem two_holdings {Q : Family 2} (hQ : rankInput Q) (hconv : scoreConvex Q) :
    simultaneous Q (cutObjective Q) := by
  let v (u : ℝ) : Vec 2 := ![u, 1 - u]
  have hv : Measurable v := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_id
    · exact measurable_const.sub measurable_id
  have hranks : rankCouples (Measure.map v uniform01) := by
    refine ⟨⟨by rw [Measure.map_apply hv MeasurableSet.univ]; simp⟩, ?_⟩
    intro i
    rw [Measure.map_map (measurable_pi_apply i) hv]
    fin_cases i
    · exact Measure.map_id
    · exact uniform01_reflect.map_eq
  apply simultaneous_of_rank_exact (by norm_num) hQ hranks
  intro K
  let A (u : ℝ) := Q 0 u + Q 1 (1 - u)
  have hA : Integrable A uniform01 :=
    (hQ 0).2.2.add (uniform01_reflect.integrable_comp_of_integrable (hQ 1).2.2)
  let B (z : ℝ) := Q 0 (Phi z) + Q 1 (Phi (-z))
  have hB : ConvexOn ℝ univ B := by
    have hB₁ := (hconv 1).comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    have hB₁' : ConvexOn ℝ univ (fun z => Q 1 (Phi (-z))) := by
      simpa [Function.comp_def] using hB₁
    exact (hconv 0).add hB₁'
  have hBz (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : B (Z u) = A u := by
    simp [B, A, Phi_Z hu, Phi_neg]
  let s := {u | u ∈ Ioo (0 : ℝ) 1 ∧ A u < K}
  have hsub : s ⊆ Ioo (0 : ℝ) 1 := fun _ hu => hu.1
  have hs : s.OrdConnected := by
    apply ordConnected_iff.mpr
    intro x hx y hy _ u hu
    have hu' : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hsub hx).1.trans_le hu.1, hu.2.trans_lt (hsub hy).2⟩
    have hx' : Z x ∈ {z ∈ (univ : Set ℝ) | B z < K} :=
      ⟨mem_univ _, hBz x (hsub hx) ▸ hx.2⟩
    have hy' : Z y ∈ {z ∈ (univ : Set ℝ) | B z < K} :=
      ⟨mem_univ _, hBz y (hsub hy) ▸ hy.2⟩
    have hZu : Z u ∈ Icc (Z x) (Z y) :=
      ⟨strictMonoOn_Z.monotoneOn (hsub hx) hu' hu.1,
        strictMonoOn_Z.monotoneOn hu' (hsub hy) hu.2⟩
    have hz := (hB.convex_lt K).ordConnected.out hx' hy' hZu
    exact ⟨hu', hBz u hu' ▸ hz.2⟩
  obtain ⟨a, b, ha, hab, hb, hmid, hends⟩ := exists_interval_of_ordConnected hsub hs
  have hlo (u : ℝ) (hu : u ∈ Ioo 0 a) : K ≤ A u := by
    by_contra! h
    have hu' : u ∈ s := ⟨⟨hu.1, hu.2.trans_le (hab.trans hb)⟩, h⟩
    exact hu.2.not_ge (hends hu').1
  have hhi (u : ℝ) (hu : u ∈ Ioo b 1) : K ≤ A u := by
    by_contra! h
    have hu' : u ∈ s := ⟨⟨((ha.trans hab).trans_lt hu.1), hu.2⟩, h⟩
    exact hu.1.not_ge (hends hu').2
  let p : Vec 2 := ![1 - b, a]
  have htotal : total p = 1 - b + a := by simp [total, Fin.sum_univ_two, p]
  have hp : feasible p := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr hb
      · exact ha
    · rw [htotal]
      linarith
  refine ⟨p, hp, ?_⟩
  have hcall : call (Measure.map (holdings Q) (Measure.map v uniform01)) K =
      ∫ u, max (A u - K) 0 ∂uniform01 := by
    rw [Measure.map_map (measurable_holdings fun i => (hQ i).1) hv]
    unfold call
    rw [integral_map ((measurable_holdings fun i => (hQ i).1).comp hv).aemeasurable
      (show Measurable (fun x : Vec 2 => max (total x - K) 0) from by unfold total; fun_prop).aestronglyMeasurable]
    simp [holdings, v, total, Fin.sum_univ_two, A]
  rw [hcall, integral_call_of_cuts hA ha hab hb hlo (fun u hu => ((hmid hu).2).le) hhi,
    objective_eq_tails hQ K hp, htotal, Fin.sum_univ_two]
  have hp₀ : p 0 = 1 - b := rfl
  have hp₁ : p 1 = a := rfl
  rw [hp₀, hp₁]
  have hq₀ : 1 - b + a - (1 - b) = a := by ring
  have hq₁ : 1 - b + a - a = 1 - b := by ring
  have hb' : 1 - (1 - b) = b := by ring
  rw [hq₀, hq₁, hb']
  have hL : volume.restrict (Ioo 0 a) ≤ uniform01 :=
    Measure.restrict_mono (Ioo_subset_Ioo le_rfl (hab.trans hb)) le_rfl
  have hR : volume.restrict (Ioo b 1) ≤ uniform01 :=
    Measure.restrict_mono (Ioo_subset_Ioo (ha.trans hab) le_rfl) le_rfl
  have hq : Integrable (fun u => Q 1 (1 - u)) uniform01 :=
    uniform01_reflect.integrable_comp_of_integrable (hQ 1).2.2
  unfold A
  rw [integral_add ((hQ 0).2.2.mono_measure hL) (hq.mono_measure hL),
    integral_add ((hQ 0).2.2.mono_measure hR) (hq.mono_measure hR),
    integral_reflect (hQ 1).1, integral_reflect (hQ 1).1]
  simp only [sub_zero, sub_self]
  ring

end Basket
