import LeanProof.Proofs.Attainment.Cuts

/-! Least feasible tail ranks from the smooth construction. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

/-- The positive box bounded by the vector of middle cuts. -/
def tailBox (top : Vec n) : Set (Vec n) := {p | (∀ i, 0 < p i) ∧ p ≤ top}

/-- All tail vectors in the box whose branch levels are at most `s`. -/
def tailFeasible (T : Vec n → Vec n) (top : Vec n) (s : ℝ) : Set (Vec n) :=
  {p | p ∈ tailBox top ∧ ∀ i, T p i ≤ s}

theorem tailFeasible_mono (T : Vec n → Vec n) (top : Vec n) {s u : ℝ} (h : s ≤ u) :
    tailFeasible T top s ⊆ tailFeasible T top u :=
  fun _ hp => ⟨hp.1, fun i => (hp.2 i).trans h⟩

/-- Each branch level is monotone as the other ranks increase, holding its own rank fixed. -/
def tailCrossMonotone (T : Vec n → Vec n) (top : Vec n) : Prop :=
  ∀ ⦃p q⦄, p ∈ tailBox top → q ∈ tailBox top → p ≤ q →
    ∀ i, p i = q i → T p i ≤ T q i

private theorem tailFeasible_inf {T : Vec n → Vec n} {top : Vec n}
    (hcross : tailCrossMonotone T top) {s : ℝ} {p q : Vec n}
    (hp : p ∈ tailFeasible T top s) (hq : q ∈ tailFeasible T top s) :
    p ⊓ q ∈ tailFeasible T top s := by
  have hbox : p ⊓ q ∈ tailBox top :=
    ⟨fun i => lt_min (hp.1.1 i) (hq.1.1 i), inf_le_left.trans hp.1.2⟩
  refine ⟨hbox, fun i => ?_⟩
  rcases le_total (p i) (q i) with h | h
  · exact (hcross hbox hp.1 inf_le_left i (min_eq_left h)).trans (hp.2 i)
  · exact (hcross hbox hq.1 inf_le_right i (min_eq_right h)).trans (hq.2 i)

/-- A nonempty compact tail sublevel set has a componentwise least element. -/
theorem exists_isLeast_tailFeasible {T : Vec n → Vec n} {top : Vec n}
    (hcross : tailCrossMonotone T top) {s : ℝ}
    (hc : IsCompact (tailFeasible T top s)) (hne : (tailFeasible T top s).Nonempty) :
    ∃ p, IsLeast (tailFeasible T top s) p := by
  have hct : Continuous (total : Vec n → ℝ) := by
    unfold total
    exact continuous_finsetSum _ (fun i _ => continuous_apply i)
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hct.continuousOn
  refine ⟨p, hp, fun q hq i => le_of_not_gt fun hgt => ?_⟩
  have hq' := tailFeasible_inf hcross hp hq
  have hsum : total (p ⊓ q) < total p := by
    apply Finset.sum_lt_sum (fun _ _ => inf_le_left)
    exact ⟨i, Finset.mem_univ i, (inf_le_right : (p ⊓ q) i ≤ q i).trans_lt hgt⟩
  exact hsum.not_ge (hmin hq')

/-- Every branch level is tight at a least feasible vector. -/
theorem tailLevel_eq_of_isLeast {T : Vec n → Vec n} {top : Vec n}
    (hcross : tailCrossMonotone T top)
    (hcont : ∀ i, ContinuousOn (fun p => T p i) (tailBox top))
    {s : ℝ} {p : Vec n} (hp : IsLeast (tailFeasible T top s) p) (i : Fin n) :
    T p i = s := by
  apply (hp.1.2 i).antisymm
  by_contra! hs
  let f : ℝ → Vec n := fun u => Function.update p i u
  have hf0 : f (p i) = p := Function.update_eq_self i p
  have hfcont : Continuous f := continuous_const.update i continuous_id
  have hsmall : ∀ᶠ u : ℝ in 𝓝[<] p i, 0 < u ∧ u < p i := by
    have hpos : ∀ᶠ u in 𝓝 (p i), 0 < u := Ioi_mem_nhds (hp.1.1.1 i)
    exact (hpos.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hle {u : ℝ} (hu : u ≤ p i) : f u ≤ p := by
    intro j
    by_cases hji : j = i
    · simpa [f, hji] using hu
    · simp [f, Function.update_of_ne hji]
  have hmem {u : ℝ} (hu : 0 < u ∧ u < p i) : f u ∈ tailBox top := by
    refine ⟨fun j => ?_, (hle hu.2.le).trans hp.1.1.2⟩
    by_cases hji : j = i
    · simpa [f, hji] using hu.1
    · simpa [f, Function.update_of_ne hji] using hp.1.1.1 j
  have htend : Tendsto f (𝓝[<] p i) (𝓝[tailBox top] p) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have ht : ContinuousWithinAt f (Iio (p i)) (p i) := hfcont.continuousAt.continuousWithinAt
      simpa only [ContinuousWithinAt, hf0] using ht
    · exact hsmall.mono fun _ hu => hmem hu
  have hlt : ∀ᶠ u in 𝓝[<] p i, T (f u) i < s :=
    ((hcont i p hp.1.1).tendsto.comp htend).eventually_lt_const hs
  obtain ⟨u, hu, hus⟩ := (hsmall.and hlt).exists
  have hfeas : f u ∈ tailFeasible T top s := by
    refine ⟨hmem hu, fun j => ?_⟩
    by_cases hji : j = i
    · exact hji ▸ hus.le
    · exact (hcross (hmem hu) hp.1.1 (hle hu.2.le) j (Function.update_of_ne hji u p)).trans (hp.1.2 j)
  exact hu.2.not_ge (by simpa [f] using hp.2 hfeas i)

/-- Increasing the level strictly decreases every coordinate of the least feasible vector. -/
theorem tail_strict_of_isLeast {T : Vec n → Vec n} {top : Vec n}
    (hcross : tailCrossMonotone T top)
    (hcont : ∀ i, ContinuousOn (fun p => T p i) (tailBox top))
    {s u : ℝ} {p q : Vec n} (hp : IsLeast (tailFeasible T top s) p)
    (hq : IsLeast (tailFeasible T top u) q) (hsu : s < u) (i : Fin n) :
    q i < p i := by
  have hle : q ≤ p := hq.2 (tailFeasible_mono T top hsu.le hp.1)
  refine (hle i).lt_of_ne fun he => hsu.not_ge ?_
  have h := hcross hq.1.1 hp.1.1 hle i he
  rwa [tailLevel_eq_of_isLeast hcross hcont hq i, tailLevel_eq_of_isLeast hcross hcont hp i] at h

theorem upperRank_mem_Ioo_of_tailBox {top p : Vec n} (hp : p ∈ tailBox top)
    (htotal : total top < 1) (i : Fin n) : 1 - p i ∈ Ioo (0 : ℝ) 1 := by
  have hp_le : p i ≤ total p :=
    Finset.single_le_sum (fun j _ => (hp.1 j).le) (Finset.mem_univ i)
  have hpt : total p ≤ total top := Finset.sum_le_sum fun j _ => hp.2 j
  exact ⟨sub_pos.mpr (hp_le.trans_lt (hpt.trans_lt htotal)), sub_lt_self 1 (hp.1 i)⟩

theorem lowerRank_mem_Ioo_of_tailBox {top p : Vec n} (hn : 2 ≤ n) (hp : p ∈ tailBox top)
    (htotal : total top < 1) (i : Fin n) : lowerRank p i ∈ Ioo (0 : ℝ) 1 := by
  have hpt : total p ≤ total top := Finset.sum_le_sum fun j _ => hp.2 j
  exact ⟨lowerRank_pos hn hp.1 i, (lowerRank_lt_upperRank (hpt.trans_lt htotal) i).trans
    (upperRank_mem_Ioo_of_tailBox hp htotal i).2⟩

theorem tailLevel_crossMonotone {Q : Family n} {top : Vec n} (hn : 2 ≤ n)
    (htotal : total top < 1) (hQ : ∀ i, MonotoneOn (Q i) (Ioo 0 1)) :
    tailCrossMonotone (tailLevel Q) top := by
  intro p q hp hq hpq i hi
  unfold tailLevel upperCut
  rw [hi]
  apply add_le_add_right
  refine Finset.sum_le_sum fun j _ => ?_
  exact hQ j (lowerRank_mem_Ioo_of_tailBox hn hp htotal j)
    (lowerRank_mem_Ioo_of_tailBox hn hq htotal j) (lowerRank_mono hpq j)

theorem tailLevel_continuousOn {Q : Family n} {top : Vec n} (hn : 2 ≤ n)
    (htotal : total top < 1) (hQ : ∀ i, ContinuousOn (Q i) (Ioo 0 1)) (i : Fin n) :
    ContinuousOn (fun p => tailLevel Q p i) (tailBox top) :=
  continuousOn_tailLevel Q hQ (fun _ hp => lowerRank_mem_Ioo_of_tailBox hn hp htotal)
    (fun _ hp => upperRank_mem_Ioo_of_tailBox hp htotal) i

/-- A tail sublevel set for real cuts stays away from the zero-rank boundary. -/
theorem isCompact_tailFeasible {Q : Family n} {top : Vec n} (hn : 2 ≤ n)
    (htotal : total top < 1) (hQ : ∀ i, ContinuousOn (Q i) (Ioo 0 1))
    (B : Vec n) (hB : ∀ i u, u ∈ Ioo 0 1 → B i ≤ Q i u)
    (hdiv : ∀ i (K : ℝ), ∃ δ > 0, ∀ u ∈ Ioo 0 δ, K < Q i (1 - u))
    (s : ℝ) : IsCompact (tailFeasible (tailLevel Q) top s) := by
  choose δ hδ hδdiv using fun i => hdiv i (s - ∑ j ∈ Finset.univ.erase i, B j)
  have hmin {p : Vec n} (hp : p ∈ tailFeasible (tailLevel Q) top s) : δ ≤ p := by
    intro i
    by_contra! h
    have hupper := hδdiv i (p i) ⟨hp.1.1 i, h⟩
    have hlower : (∑ j ∈ Finset.univ.erase i, B j) ≤
        ∑ j ∈ Finset.univ.erase i, lowerCut Q p j :=
      Finset.sum_le_sum fun j _ => hB j _ (lowerRank_mem_Ioo_of_tailBox hn hp.1 htotal j)
    have hs := hp.2 i
    unfold tailLevel upperCut at hs
    linarith
  let D : Set (Vec n) := Icc δ top
  have hD : D ⊆ tailBox top := fun p hp => ⟨fun i => (hδ i).trans_le (hp.1 i), hp.2⟩
  have hcompact : IsCompact D := isCompact_Icc
  have hc (i : Fin n) : ContinuousOn (fun p => tailLevel Q p i) D :=
    (tailLevel_continuousOn hn htotal hQ i).mono hD
  have hclosed (i : Fin n) : IsClosed (D ∩ (fun p => tailLevel Q p i) ⁻¹' Iic s) :=
    (hc i).preimage_isClosed_of_isClosed hcompact.isClosed isClosed_Iic
  have heq : tailFeasible (tailLevel Q) top s =
      D ∩ ⋂ i, D ∩ (fun p => tailLevel Q p i) ⁻¹' Iic s := by
    ext p
    constructor
    · intro hp
      have hd : p ∈ D := ⟨hmin hp, hp.1.2⟩
      exact ⟨hd, mem_iInter.mpr fun i => ⟨hd, hp.2 i⟩⟩
    · intro hp
      exact ⟨hD hp.1, fun i => (mem_iInter.mp hp.2 i).2⟩
  rw [heq]
  exact hcompact.inter_right (isClosed_iInter hclosed)

theorem tail_antitoneOn {T : Vec n → Vec n} {top : Vec n} {a : ℝ} {p : ℝ → Vec n}
    (hp : ∀ s ∈ Ici a, IsLeast (tailFeasible T top s) (p s)) :
    AntitoneOn p (Ici a) :=
  fun s hs u hu hsu => (hp u hu).2 (tailFeasible_mono T top hsu (hp s hs).1)

/-- The least feasible vectors converge to the zero vector as the level increases. -/
theorem tendsto_tail_atTop_zero {T : Vec n → Vec n} {top : Vec n} {a : ℝ} {p : ℝ → Vec n}
    (htop : ∀ i, 0 < top i) (hp : ∀ s ∈ Ici a, IsLeast (tailFeasible T top s) (p s)) :
    Tendsto p atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  change Tendsto (fun s => p s i) atTop (𝓝 0)
  refine tendsto_order.mpr ⟨fun k hk => ?_, fun k hk => ?_⟩
  · exact (eventually_ge_atTop a).mono fun s hs => hk.trans ((hp s hs).1.1.1 i)
  · let q : Vec n := fun j => min (k / 2) (top j)
    have hq : q ∈ tailBox top :=
      ⟨fun j => lt_min (half_pos hk) (htop j), fun j => min_le_right _ _⟩
    obtain ⟨K, hK⟩ := (Set.finite_range (T q)).bddAbove
    filter_upwards [eventually_ge_atTop (max a K)] with s hs
    have hfeas : q ∈ tailFeasible T top s :=
      ⟨hq, fun j => (hK (mem_range_self j)).trans ((le_max_right a K).trans hs)⟩
    exact ((hp s ((le_max_left a K).trans hs)).2 hfeas i).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hk))

/-- Compact tail sublevel sets give right continuity along the least feasible curve. -/
theorem continuousWithinAt_tail_right {T : Vec n → Vec n} {top : Vec n} {a : ℝ} {p : ℝ → Vec n}
    (hcompact : ∀ s ∈ Ici a, IsCompact (tailFeasible T top s))
    (hp : ∀ s ∈ Ici a, IsLeast (tailFeasible T top s) (p s))
    {s : ℝ} (hs : s ∈ Ici a) : ContinuousWithinAt p (Ioi s) s := by
  let r : Vec n := fun i => sSup ((fun t => p t i) '' Ioi s)
  have hs' : a ≤ s := hs
  have hub (i : Fin n) : p s i ∈ upperBounds ((fun t => p t i) '' Ioi s) := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : s < t := ht
    have hat : t ∈ Ici a := hs'.trans ht'.le
    exact tail_antitoneOn hp hs hat ht'.le i
  have hbound (i : Fin n) : BddAbove ((fun t => p t i) '' Ioi s) := ⟨_, hub i⟩
  have htend : Tendsto p (𝓝[>] s) (𝓝 r) := tendsto_pi_nhds.2 fun i =>
    AntitoneOn.tendsto_nhdsGT
      (fun t ht u hu htu => tail_antitoneOn hp
        (show t ∈ Ici a from hs'.trans (le_of_lt ht))
        (show u ∈ Ici a from hs'.trans (le_of_lt hu)) htu i) (hbound i)
  have hfeas (u : ℝ) (hu : s < u) : r ∈ tailFeasible T top u := by
    apply (hcompact u (show u ∈ Ici a from hs'.trans hu.le)).isClosed.mem_of_tendsto htend
    have hIoo : ∀ᶠ t in 𝓝[>] s, t ∈ Ioo s u := Ioo_mem_nhdsGT hu
    exact hIoo.mono fun t ht =>
      tailFeasible_mono T top ht.2.le (hp t (show t ∈ Ici a from hs'.trans ht.1.le)).1
  have hr : r ∈ tailFeasible T top s := by
    refine ⟨(hfeas (s + 1) (lt_add_one s)).1, fun i => ?_⟩
    by_contra! h
    obtain ⟨u, hsu, hut⟩ := exists_between h
    exact hut.not_ge ((hfeas u hsu).2 i)
  have heq : r = p s := le_antisymm
    (fun i => csSup_le (nonempty_Ioi.image _) (hub i)) ((hp s hs).2 hr)
  change Tendsto p (𝓝[>] s) (𝓝 (p s))
  rwa [heq] at htend

/-- Feasible vectors approaching from lower levels give left continuity. -/
theorem continuousWithinAt_tail_left {T : Vec n → Vec n} {top : Vec n} {a : ℝ} {p : ℝ → Vec n}
    (hp : ∀ s ∈ Ici a, IsLeast (tailFeasible T top s) (p s))
    {s : ℝ} (hs : a < s)
    (hnear : ∀ i k, p s i < k → ∃ u ∈ Ico a s, ∃ q ∈ tailFeasible T top u, q i < k) :
    ContinuousWithinAt p (Iio s) s := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_order.2
  constructor
  · intro k hk
    have hIoo : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo a s := Ioo_mem_nhdsLT hs
    exact hIoo.mono fun t ht => hk.trans_le (tail_antitoneOn hp ht.1.le hs.le ht.2.le i)
  · intro k hk
    obtain ⟨u, hu, q, hq, hqi⟩ := hnear i k hk
    have hIoo : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo u s := Ioo_mem_nhdsLT hu.2
    exact hIoo.mono fun t ht => ((hp t (hu.1.trans ht.1.le)).2
      (tailFeasible_mono T top ht.1.le hq) i).trans_lt hqi

end Basket
