import LeanProof.Proofs.Attainment.Tails.ScoreInterpolation

/-! Inverse tail ranks and outer branch masses. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace Basket

variable {n : ℕ}

/-- A positive, continuous rank curve whose coordinates decrease strictly to zero. -/
structure TailRankCurve (p : ℝ → Vec n) (a : ℝ) : Prop where
  positive : ∀ s ∈ Ici a, ∀ i, 0 < p s i
  continuousOn : ContinuousOn p (Ici a)
  tendsto_zero : Tendsto p atTop (𝓝 0)
  strictAnti : ∀ i, StrictAntiOn (fun s => p s i) (Ici a)

private theorem image_tail_coordinate {f : ℝ → ℝ} {a : ℝ}
    (hpos : ∀ s ∈ Ici a, 0 < f s) (hcont : ContinuousOn f (Ici a))
    (hzero : Tendsto f atTop (𝓝 0)) (hanti : StrictAntiOn f (Ici a)) :
    f '' Ioi a = Ioo 0 (f a) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hs' : a < s := hs
    have hmem : s ∈ Ici a := hs'.le
    exact ⟨hpos s hmem, hanti self_mem_Ici hmem hs'⟩
  · intro u hu
    have hev : ∀ᶠ t in atTop, f t < u := hzero.eventually_lt_const hu.1
    obtain ⟨s, hs, hsu⟩ := ((eventually_gt_atTop a).and hev).exists
    have hsub : Icc a s ⊆ Ici a := fun _ hx => hx.1
    have himg := (hcont.mono hsub).image_Ioo_of_strictAntiOn hs.le (hanti.mono hsub)
    have hu' : u ∈ Ioo (f s) (f a) := ⟨hsu, hu.2⟩
    rw [← himg] at hu'
    exact image_mono Ioo_subset_Ioi_self hu'

theorem TailRankCurve.image_coordinate {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) :
    (fun s => p s i) '' Ioi a = Ioo 0 (p a i) :=
  image_tail_coordinate (fun s hs => h.positive s hs i)
    ((continuous_apply i).continuousOn.comp h.continuousOn (fun _ _ => mem_univ _))
    (tendsto_pi_nhds.1 h.tendsto_zero i) (h.strictAnti i)

/-- Inverse of one tail coordinate on its open rank interval. -/
def tailBranchTime (p : ℝ → Vec n) (a : ℝ) (i : Fin n) (u : ℝ) : ℝ :=
  Function.invFunOn (fun s => p s i) (Ioi a) u

theorem TailRankCurve.tailBranchTime_mem {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) {u : ℝ} (hu : u ∈ Ioo 0 (p a i)) :
    tailBranchTime p a i u ∈ Ioi a := by
  have he : u ∈ (fun s => p s i) '' Ioi a := h.image_coordinate i ▸ hu
  exact Function.invFunOn_mem he

theorem TailRankCurve.tailBranchTime_spec {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) {u : ℝ} (hu : u ∈ Ioo 0 (p a i)) :
    p (tailBranchTime p a i u) i = u := by
  have he : u ∈ (fun s => p s i) '' Ioi a := h.image_coordinate i ▸ hu
  exact Function.invFunOn_eq he

theorem TailRankCurve.lt_tailBranchTime_iff {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) {u s : ℝ} (hu : u ∈ Ioo 0 (p a i)) (hs : a ≤ s) :
    s < tailBranchTime p a i u ↔ u < p s i := by
  have ht' : a < tailBranchTime p a i u := h.tailBranchTime_mem i hu
  have ht : tailBranchTime p a i u ∈ Ici a := ht'.le
  have hs' : s ∈ Ici a := hs
  have he := (h.strictAnti i).lt_iff_gt ht hs'
  rw [h.tailBranchTime_spec i hu] at he
  exact he.symm

theorem TailRankCurve.continuousAt_tailBranchTime {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) {u : ℝ} (hu : u ∈ Ioo 0 (p a i)) :
    ContinuousAt (tailBranchTime p a i) u := by
  rw [ContinuousAt, tendsto_order]
  have hmem : ∀ᶠ v in 𝓝 u, v ∈ Ioo 0 (p a i) := Ioo_mem_nhds hu.1 hu.2
  constructor
  · intro s hs
    rcases le_total a s with has | hsa
    · have hlt := (h.lt_tailBranchTime_iff i hu has).1 hs
      filter_upwards [hmem, Iio_mem_nhds hlt] with v hv hvlt
      exact (h.lt_tailBranchTime_iff i hv has).2 hvlt
    · exact hmem.mono fun v hv => hsa.trans_lt (h.tailBranchTime_mem i hv)
  · intro s hs
    have ht' : a < tailBranchTime p a i u := h.tailBranchTime_mem i hu
    have ht : tailBranchTime p a i u ∈ Ici a := ht'.le
    have has : s ∈ Ici a := ht'.le.trans hs.le
    have hlt : p s i < p (tailBranchTime p a i u) i := (h.strictAnti i) ht has hs
    rw [h.tailBranchTime_spec i hu] at hlt
    filter_upwards [hmem, Ioi_mem_nhds hlt] with v hv hvgt
    have ht' : a < tailBranchTime p a i v := h.tailBranchTime_mem i hv
    have ht : tailBranchTime p a i v ∈ Ici a := ht'.le
    exact ((h.strictAnti i).lt_iff_gt has ht).1
      (by
        change p s i < v at hvgt
        simpa only [h.tailBranchTime_spec i hv] using hvgt)

theorem TailRankCurve.measurable_tailBranchTime {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) : Measurable (tailBranchTime p a i) := by
  classical
  let D := Ioo 0 (p a i)
  let z := tailBranchTime p a i
  have hc : ContinuousOn z D := fun _ hu => (h.continuousAt_tailBranchTime i hu).continuousWithinAt
  have he : z = D.piecewise z (fun _ => Classical.arbitrary ℝ) := by
    ext u
    by_cases hu : u ∈ D
    · simp [piecewise, hu]
    · simp only [piecewise, ite_eq_right hu]
      apply Function.invFunOn_neg
      rwa [← mem_image, h.image_coordinate i]
  change Measurable z
  rw [he]
  exact hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo


/-- Rank vector on branch `i`, parametrized by its upper tail probability. -/
def tailBranchRanks (p : ℝ → Vec n) (a : ℝ) (i : Fin n) (u : ℝ) : Vec n :=
  if u ∈ Ioo 0 (p a i) then
    fun j => if j = i then 1 - u else lowerRank (p (tailBranchTime p a i u)) j
  else 0

theorem tailBranchRanks_apply {p : ℝ → Vec n} {a : ℝ} (i j : Fin n)
    {u : ℝ} (hu : u ∈ Ioo 0 (p a i)) :
    tailBranchRanks p a i u j =
      if j = i then 1 - u else lowerRank (p (tailBranchTime p a i u)) j := by
  simp [tailBranchRanks, hu]

theorem TailRankCurve.measurable_tailBranchRanks {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) : Measurable (tailBranchRanks p a i) := by
  classical
  let D := Ioo 0 (p a i)
  let f (u : ℝ) : Vec n := fun j =>
    if j = i then 1 - u else lowerRank (p (tailBranchTime p a i u)) j
  have hf : ContinuousOn f D := by
    apply continuousOn_pi.2
    intro j
    by_cases hji : j = i
    · have hh : Continuous (fun u : ℝ => 1 - u) := by fun_prop
      simpa only [f, hji, ite_eq_left] using hh.continuousOn (s := D)
    · have hg : ContinuousOn (fun u => p (tailBranchTime p a i u)) D :=
        h.continuousOn.comp (fun u hu => (h.continuousAt_tailBranchTime i hu).continuousWithinAt)
          (fun u hu => (show a < tailBranchTime p a i u from h.tailBranchTime_mem i hu).le)
      simpa only [f, ite_eq_right hji, Function.comp_def] using
        (continuous_lowerRank j).continuousOn.comp hg (fun _ _ => mem_univ _)
  exact hf.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo

/-- The law on an individual branch with Lebesgue mass on its rank parameter. -/
def tailBranchLaw (p : ℝ → Vec n) (a : ℝ) (i : Fin n) : Measure (Vec n) :=
  Measure.map (tailBranchRanks p a i) (volume.restrict (Ioo 0 (p a i)))

@[simp] theorem TailRankCurve.tailBranchLaw_mass {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) :
    tailBranchLaw p a i univ = ENNReal.ofReal (p a i) := by
  rw [tailBranchLaw, Measure.map_apply (h.measurable_tailBranchRanks i) MeasurableSet.univ]
  simp [Measure.restrict_apply, Real.volume_Ioo]

theorem TailRankCurve.tailBranchLaw_upper {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) :
    Measure.map (fun x : Vec n => x i) (tailBranchLaw p a i) =
      volume.restrict (Ioo (1 - p a i) 1) := by
  have he : (fun u : ℝ => 1 - u) ⁻¹' Ioo (1 - p a i) 1 = Ioo 0 (p a i) := by
    ext u
    change 1 - p a i < 1 - u ∧ 1 - u < 1 ↔ 0 < u ∧ u < p a i
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hm : Measurable (fun u : ℝ => 1 - u) := by fun_prop
  have hpres : Measure.map (fun u : ℝ => 1 - u) volume = volume := by
    have heq : (fun u : ℝ => 1 - u) = (fun u : ℝ => 1 + u) ∘ Neg.neg := by
      ext u
      simp [sub_eq_add_neg]
    have hadd : Measurable (fun u : ℝ => 1 + u) := by fun_prop
    have hneg : Measurable (Neg.neg : ℝ → ℝ) := measurable_neg
    rw [heq, ← Measure.map_map hadd hneg, Measure.map_neg_eq_self]
    exact (measurePreserving_add_left (volume : Measure ℝ) 1).map_eq
  rw [tailBranchLaw, Measure.map_map (measurable_pi_apply i) (h.measurable_tailBranchRanks i)]
  calc
    _ = Measure.map (fun u : ℝ => 1 - u) (volume.restrict (Ioo 0 (p a i))) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp [tailBranchRanks_apply i i hu]
    _ = _ := by conv_rhs => rw [← hpres, Measure.restrict_map hm measurableSet_Ioo, he]

/-- Branch mass below a given level on the parameter axis. -/
theorem TailRankCurve.branchTime_preimage_Ioi {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) {s : ℝ} (hs : a ≤ s) :
    tailBranchTime p a i ⁻¹' Ioi s ∩ Ioo 0 (p a i) = Ioo 0 (p s i) := by
  ext u
  constructor
  · rintro ⟨hu, hinterval⟩
    exact ⟨hinterval.1, (h.lt_tailBranchTime_iff i hinterval hs).1 hu⟩
  · intro hu
    have hinterval : u ∈ Ioo 0 (p a i) :=
      ⟨hu.1, hu.2.trans_le ((h.strictAnti i).antitoneOn self_mem_Ici (show s ∈ Ici a from hs) hs)⟩
    exact ⟨(h.lt_tailBranchTime_iff i hinterval hs).2 hu.2, hinterval⟩

/-- On the parameter axis, exceeding a level selects an initial interval. -/
theorem TailRankCurve.branchTime_mass_Ioi {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (i : Fin n) {s : ℝ} (hs : a ≤ s) :
    (volume.restrict (Ioo 0 (p a i))) (tailBranchTime p a i ⁻¹' Ioi s) =
      ENNReal.ofReal (p s i) := by
  rw [Measure.restrict_apply (measurableSet_Ioi.preimage (h.measurable_tailBranchTime i)),
    h.branchTime_preimage_Ioi i hs, Real.volume_Ioo, sub_zero]


private theorem TailRankCurve.strictAnti_lowerRank {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (hn : 2 ≤ n) (j : Fin n) :
    StrictAntiOn (fun s => lowerRank (p s) j) (Ici a) := by
  intro s hs t ht hst
  have hne : (Finset.univ.erase j).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  exact Finset.sum_lt_sum_of_nonempty hne (fun i _ => h.strictAnti i hs ht hst)

private theorem TailRankCurve.image_lowerRank {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (hn : 2 ≤ n) (j : Fin n) :
    (fun s => lowerRank (p s) j) '' Ioi a = Ioo 0 (lowerRank (p a) j) := by
  apply image_tail_coordinate
  · exact fun s hs => lowerRank_pos hn (h.positive s hs) j
  · exact (continuous_lowerRank j).continuousOn.comp h.continuousOn (fun _ _ => mem_univ _)
  · have hz := ((continuous_lowerRank j).continuousAt : ContinuousAt
        (fun x : Vec n => lowerRank x j) 0).tendsto.comp h.tendsto_zero
    simpa only [Function.comp_def, lowerRank, Pi.zero_apply, Finset.sum_const_zero] using hz
  · exact h.strictAnti_lowerRank hn j

private theorem TailRankCurve.lowerBranch_support {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (hn : 2 ≤ n) {i j : Fin n} (hji : j ≠ i)
    {u : ℝ} (hu : u ∈ Ioo 0 (p a i)) :
    tailBranchRanks p a i u j ∈ Ioo 0 (lowerRank (p a) j) := by
  rw [tailBranchRanks_apply i j hu, ite_eq_right hji, ← h.image_lowerRank hn j]
  exact mem_image_of_mem _ (h.tailBranchTime_mem i hu)

private theorem TailRankCurve.lowerBranch_inter_Iic {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (hn : 2 ≤ n) {i j : Fin n} (hji : j ≠ i)
    {s : ℝ} (hs : a < s) :
    (fun u => tailBranchRanks p a i u j) ⁻¹' Iic (lowerRank (p s) j) ∩ Ioo 0 (p a i) =
      Ioc 0 (p s i) := by
  have hs' : s ∈ Ici a := hs.le
  have hiff (u : ℝ) (hu : u ∈ Ioo 0 (p a i)) :
      tailBranchRanks p a i u j ≤ lowerRank (p s) j ↔ u ≤ p s i := by
    have ht : tailBranchTime p a i u ∈ Ici a :=
      (show a < tailBranchTime p a i u from h.tailBranchTime_mem i hu).le
    rw [tailBranchRanks_apply i j hu, ite_eq_right hji]
    change (fun s => lowerRank (p s) j) (tailBranchTime p a i u) ≤
      (fun s => lowerRank (p s) j) s ↔ u ≤ p s i
    rw [(h.strictAnti_lowerRank hn j).le_iff_ge ht hs']
    have heq := (h.strictAnti i).le_iff_ge ht hs'
    change p (tailBranchTime p a i u) i ≤ p s i ↔ s ≤ tailBranchTime p a i u at heq
    rw [h.tailBranchTime_spec i hu] at heq
    exact heq.symm
  ext u
  constructor
  · rintro ⟨hu, hinterval⟩
    exact ⟨hinterval.1, (hiff u hinterval).1 hu⟩
  · intro hu
    have hlt : p s i < p a i := h.strictAnti i self_mem_Ici hs' hs
    have hinterval : u ∈ Ioo 0 (p a i) := ⟨hu.1, hu.2.trans_lt hlt⟩
    exact ⟨(hiff u hinterval).2 hu.2, hinterval⟩

/-- The other branches together supply Lebesgue mass on the lower rank interval. -/
theorem TailRankCurve.tailBranchLaw_lower {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (hn : 2 ≤ n) (j : Fin n) :
    Measure.map (fun x : Vec n => x j) (∑ i ∈ Finset.univ.erase j, tailBranchLaw p a i) =
      volume.restrict (Ioo 0 (lowerRank (p a) j)) := by
  rw [Measure.map_finset_sum (measurable_pi_apply j).aemeasurable]
  let (i : Fin n) : IsFiniteMeasure (Measure.map (fun x : Vec n => x j) (tailBranchLaw p a i)) := by
    unfold tailBranchLaw
    infer_instance
  apply Measure.ext_of_Iic
  intro w
  have hrestrict (i : Fin n) :
      (Measure.map (fun x : Vec n => x j) (tailBranchLaw p a i)) (Iic w) =
        volume ((fun u => tailBranchRanks p a i u j) ⁻¹' Iic w ∩ Ioo 0 (p a i)) := by
    rw [tailBranchLaw, Measure.map_map (measurable_pi_apply j) (h.measurable_tailBranchRanks i),
      Measure.map_apply ((measurable_pi_apply j).comp (h.measurable_tailBranchRanks i))
        measurableSet_Iic, Measure.restrict_apply
        (measurableSet_Iic.preimage ((measurable_pi_apply j).comp (h.measurable_tailBranchRanks i)))]
    rfl
  rw [Measure.restrict_apply measurableSet_Iic, _root_.sum_apply]
  by_cases hw₀ : w ≤ 0
  · have hempty : Iic w ∩ Ioo 0 (lowerRank (p a) j) = ∅ := by
      exact eq_empty_iff_forall_notMem.2 fun u hu => hu.2.1.not_ge (hu.1.trans hw₀)
    rw [hempty, measure_empty]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hrestrict, show (fun u => tailBranchRanks p a i u j) ⁻¹' Iic w ∩ Ioo 0 (p a i) = ∅ by
      apply eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hsupp⟩
      exact (h.lowerBranch_support hn (Finset.ne_of_mem_erase hi).symm hsupp).1.not_ge
        ((show tailBranchRanks p a i u j ≤ w from hu).trans hw₀), measure_empty]
  · by_cases hw₁ : lowerRank (p a) j ≤ w
    · have hsub : Ioo 0 (lowerRank (p a) j) ⊆ Iic w := fun _ hx => hx.2.le.trans hw₁
      rw [inter_eq_right.mpr hsub, Real.volume_Ioo, sub_zero]
      calc
        _ = ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (p a i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hrestrict, inter_eq_right.mpr (fun _ hu =>
            (h.lowerBranch_support hn (Finset.ne_of_mem_erase hi).symm hu).2.le.trans hw₁),
            Real.volume_Ioo, sub_zero]
        _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun i _ => (h.positive a self_mem_Ici i).le)).symm
    · have hw : w ∈ Ioo 0 (lowerRank (p a) j) := ⟨lt_of_not_ge hw₀, lt_of_not_ge hw₁⟩
      have hw' : w ∈ (fun s => lowerRank (p s) j) '' Ioi a := by rwa [h.image_lowerRank hn j]
      obtain ⟨s, hs, rfl⟩ := hw'
      have hs' : a < s := hs
      have hr : Iic (lowerRank (p s) j) ∩ Ioo 0 (lowerRank (p a) j) = Ioc 0 (lowerRank (p s) j) := by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun hu => ⟨hu.2.1, hu.1⟩, fun hu => ⟨hu.2, hu.1, hu.2.trans_lt hw.2⟩⟩
      rw [hr, Real.volume_Ioc, sub_zero]
      calc
        _ = ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (p s i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hrestrict, h.lowerBranch_inter_Iic hn (Finset.ne_of_mem_erase hi).symm hs,
            Real.volume_Ioc, sub_zero]
        _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun i _ => (h.positive s (show s ∈ Ici a from hs'.le) i).le)).symm


theorem TailRankCurve.mem_tailBox {p : ℝ → Vec n} {a s : ℝ}
    (h : TailRankCurve p a) (hs : a ≤ s) : p s ∈ tailBox (p a) :=
  ⟨h.positive s hs, fun i => (h.strictAnti i).antitoneOn self_mem_Ici (show s ∈ Ici a from hs) hs⟩

theorem TailRankCurve.tailBranchRanks_mem_Ioo {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (hn : 2 ≤ n) (htotal : total (p a) < 1) (i j : Fin n)
    {u : ℝ} (hu : u ∈ Ioo 0 (p a i)) : tailBranchRanks p a i u j ∈ Ioo (0 : ℝ) 1 := by
  let s := tailBranchTime p a i u
  have hs : a < s := h.tailBranchTime_mem i hu
  have hp := h.mem_tailBox hs.le
  rw [tailBranchRanks_apply i j hu]
  by_cases hji : j = i
  · rw [ite_eq_left hji, ← h.tailBranchTime_spec i hu]
    exact upperRank_mem_Ioo_of_tailBox hp htotal i
  · rw [ite_eq_right hji]
    exact lowerRank_mem_Ioo_of_tailBox hn hp htotal j

theorem TailRankCurve.ae_tailBranchLaw_mem_Ioo {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (hn : 2 ≤ n) (htotal : total (p a) < 1) (i : Fin n) :
    ∀ᵐ x ∂tailBranchLaw p a i, ∀ j, x j ∈ Ioo (0 : ℝ) 1 := by
  unfold tailBranchLaw
  rw [ae_map_iff (h.measurable_tailBranchRanks i).aemeasurable]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact fun j => h.tailBranchRanks_mem_Ioo hn htotal i j hu
  · have he : {x : Vec n | ∀ j, x j ∈ Ioo (0 : ℝ) 1} =
        ⋂ j : Fin n, (fun x : Vec n => x j) ⁻¹' Ioo 0 1 := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_preimage]
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_Ioo.preimage (measurable_pi_apply j)

theorem TailRankCurve.tailBranch_sum {p : ℝ → Vec n} {a : ℝ} {Q : Family n}
    (h : TailRankCurve p a) (htight : ∀ s ∈ Ici a, ∀ i, tailLevel Q (p s) i = s)
    (i : Fin n) {u : ℝ} (hu : u ∈ Ioo 0 (p a i)) :
    (∑ j, Q j (tailBranchRanks p a i u j)) = tailBranchTime p a i u := by
  let s := tailBranchTime p a i u
  have hs : a < s := h.tailBranchTime_mem i hu
  have hs' : s ∈ Ici a := hs.le
  have hsval : p s i = u := h.tailBranchTime_spec i hu
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    tailBranchRanks_apply i i hu, ite_eq_left rfl]
  have hsum : (∑ j ∈ Finset.univ.erase i, Q j (tailBranchRanks p a i u j)) =
      ∑ j ∈ Finset.univ.erase i, Q j (lowerRank (p s) j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [tailBranchRanks_apply i j hu, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hsum, add_comm]
  change _ = s
  have hsum' := htight s hs' i
  unfold tailLevel upperCut lowerCut at hsum'
  rwa [hsval] at hsum'

/-- On each outer branch, exercise at a strike above the critical strike
selects the union of the lower and upper rank tails of every coordinate. -/
theorem TailRankCurve.exercise_tailBranch_iff {p : ℝ → Vec n} {a : ℝ}
    (h : TailRankCurve p a) (hn : 2 ≤ n) (htotal : total (p a) < 1)
    (i j : Fin n) {u K : ℝ} (hu : u ∈ Ioo 0 (p a i)) (hK : a ≤ K) :
    K < tailBranchTime p a i u ↔
      tailBranchRanks p a i u j ∈ Ioo 0 (lowerRank (p K) j) ∪ Ioo (1 - p K j) 1 := by
  let s := tailBranchTime p a i u
  have hs : a < s := h.tailBranchTime_mem i hu
  have hs' : s ∈ Ici a := hs.le
  have hK' : K ∈ Ici a := hK
  have hps := h.mem_tailBox hs.le
  have hpK := h.mem_tailBox hK
  have htopgap := lowerRank_lt_upperRank htotal j
  have hgap₁ : lowerRank (p K) j < 1 - p s j := by
    exact (lowerRank_mono hpK.2 j).trans_lt (htopgap.trans_le (sub_le_sub_left (hps.2 j) 1))
  have hgap₂ : lowerRank (p s) j < 1 - p K j := by
    exact (lowerRank_mono hps.2 j).trans_lt (htopgap.trans_le (sub_le_sub_left (hpK.2 j) 1))
  have hupper : 1 - p s j ∈ Ioo (0 : ℝ) 1 := upperRank_mem_Ioo_of_tailBox hps htotal j
  have hlower : lowerRank (p s) j ∈ Ioo (0 : ℝ) 1 :=
    lowerRank_mem_Ioo_of_tailBox hn hps htotal j
  rw [tailBranchRanks_apply i j hu]
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    have hval := h.tailBranchTime_spec i hu
    change p s i = u at hval
    have hrank : 1 - u = 1 - p s i := congrArg (fun v : ℝ => 1 - v) hval.symm
    rw [hrank]
    change K < s ↔ (0 < 1 - p s i ∧ 1 - p s i < lowerRank (p K) i) ∨
      (1 - p K i < 1 - p s i ∧ 1 - p s i < 1)
    have he := (h.strictAnti i).lt_iff_gt hs' hK'
    change p s i < p K i ↔ K < s at he
    exact ⟨fun hk => Or.inr ⟨sub_lt_sub_left (he.2 hk) 1, hupper.2⟩,
      fun hh => he.1 (hh.elim (fun hl => False.elim (hgap₁.not_gt hl.2))
        (fun hu => (sub_lt_sub_iff_left 1).1 hu.1))⟩
  · rw [ite_eq_right hji]
    change K < s ↔ (0 < lowerRank (p s) j ∧ lowerRank (p s) j < lowerRank (p K) j) ∨
      (1 - p K j < lowerRank (p s) j ∧ lowerRank (p s) j < 1)
    have he := (h.strictAnti_lowerRank hn j).lt_iff_gt hs' hK'
    change lowerRank (p s) j < lowerRank (p K) j ↔ K < s at he
    exact ⟨fun hk => Or.inl ⟨hlower.1, he.2 hk⟩,
      fun hh => he.1 (hh.elim (fun hl => hl.2) (fun hu => False.elim (hgap₂.not_gt hu.1)))⟩

end Basket
