import LeanProof.Algorithm.Floor

/-! A global error bound for the threshold iteration. The proof uses an
interior maximiser only when the face is suboptimal, and sums the residuals
rather than assuming that the final residual has the average error bound. -/

noncomputable section
open scoped Classical BigOperators Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter

namespace Basket

variable {n : ℕ}

private theorem continuous_quantiles {Q : Family n} (hG : scoreConvex Q) (i : Fin n) :
    ContinuousOn (Q i) (Ioo 0 1) := by
  have h : Continuous (fun z => Q i (Phi z)) :=
    continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ (hG i))
  exact (h.comp_continuousOn fun u hu => (continuousAt_Z hu).continuousWithinAt).congr
    fun u hu => congrArg (Q i) (Phi_Z hu).symm

/-- The CDF of a continuous nondecreasing quantile has the usual inverse relation,
including at atoms. -/
private theorem quantile_le_cdf_iff {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (i : Fin n) {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Q i u ≤ x ↔ u ≤ cdf (uniform01.map (Q i)) x := by
  let μ := uniform01.map (Q i)
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (hQ i).1.aemeasurable).2 inferInstance
  have hmeasure : cdf μ x = (volume (Q i ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1)).toReal := by
    rw [cdf_eq_real, Measure.real]
    unfold μ uniform01
    rw [Measure.map_apply (hQ i).1 measurableSet_Iic,
      Measure.restrict_apply ((hQ i).1 measurableSet_Iic)]
  change Q i u ≤ x ↔ u ≤ cdf μ x
  rw [hmeasure]
  have hfinite : volume (Q i ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono inter_subset_right)
  constructor
  · intro h
    have hsub : Ioc 0 u ⊆ Q i ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 := by
      intro v hv
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt hu.2⟩
      exact ⟨((hQ i).2.1 hv' hu hv.2).trans h, hv'⟩
    have hm := ENNReal.toReal_mono hfinite (measure_mono hsub)
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hu.1.le] at hm
    exact hm
  · intro h
    by_contra! hx
    have hc := ((continuous_quantiles hG i) u hu).continuousAt (isOpen_Ioo.mem_nhds hu)
    have hmem : ∀ᶠ v in 𝓝 u, v ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hu
    have hev : ∀ᶠ v in 𝓝[<] u, v ∈ Ioo (0 : ℝ) 1 ∧ x < Q i v :=
      (hmem.filter_mono nhdsWithin_le_nhds).and
        ((hc.tendsto.eventually (lt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨v, ⟨hv, hvx⟩, hvu⟩ := (hev.and self_mem_nhdsWithin).exists
    have hsub : Q i ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 ⊆ Ioo 0 v := by
      intro w hw
      refine ⟨hw.2.1, ?_⟩
      by_contra! hle
      exact hvx.not_ge (((hQ i).2.1 hv hw.2 hle).trans hw.1)
    have hm := ENNReal.toReal_mono (show volume (Ioo (0 : ℝ) v) ≠ ∞ by simp [Real.volume_Ioo])
      (measure_mono hsub)
    rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hv.1.le] at hm
    exact (show v < u from hvu).not_ge (h.trans hm)

private theorem upperCut_le_threshold {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    {H p : Vec n} {η : ℝ} (hp : interiorCuts p) (hn : 2 ≤ n)
    (he : p = thresholdCuts Q η H) (i : Fin n) : upperCut Q p i ≤ H i := by
  apply (quantile_le_cdf_iff hQ hG i (interiorCuts_rank_bounds hn hp i).2).2
  have h : marginalSurvival Q i (H i) ≤ p i := by rw [he]; exact le_max_right _ _
  unfold marginalSurvival at h
  linarith

/-- An off-face maximiser of the restricted simplex has all branch levels at
most the strike, by increasing any one coordinate from the right. -/
private theorem floor_maximiser_levels {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) {K η : ℝ} {q : Vec n} (hq : q ∈ floorCuts n η)
    (hqi : interiorCuts q) (hmax : IsGreatest (cutObjective Q K '' floorCuts n η)
      (cutObjective Q K q)) (i : Fin n) : tailLevel Q q i ≤ K := by
  let r := varyCut q i
  let f := fun t => middleMass Q (r t) - K*(1-total (r t))
  have hd (j : Fin n) : HasDerivAt (fun t => r t j) (if j = i then 1 else 0) 0 := by
    by_cases h : j = i
    · simpa [r, varyCut, h] using (hasDerivAt_id (0 : ℝ)).const_add (q j)
    · simpa [r, varyCut, h] using hasDerivAt_const (0 : ℝ) (q j)
  have hf : HasDerivAt f (K-tailLevel Q q i) 0 := by
    have h := hasDerivAt_cutGap hQ (continuous_quantiles hG) hn
      (show interiorCuts (r 0) by simpa [r] using hqi) hd K
    simpa [f, r, mul_ite] using h
  have hlocal : IsLocalMinOn f (Ici 0) 0 := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < 1-total q :=
      gt_mem_nhds (sub_pos.mpr hqi.2)
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
    have ht₀' : 0 ≤ t := ht₀
    have hr : r t ∈ floorCuts n η := ⟨fun j => (hq.1 j).trans (by
      dsimp [r, varyCut]; exact le_add_of_nonneg_right (by split_ifs <;> linarith)),
      by dsimp [r]; rw [total_varyCut]; linarith⟩
    have h := hmax.2 ⟨r t, hr, rfl⟩
    change f 0 ≤ f t
    simp only [f, r, varyCut_zero, middleMass, lowerRank_eq_total_sub]
    change cutObjective Q K (varyCut q i t) ≤ cutObjective Q K q at h
    unfold cutObjective at h
    linarith
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have hbase : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x ∈ Ioi 0 := self_mem_nhdsWithin
    have h : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x ∈ Ici 0 := hbase.mono fun x hx => Ioi_subset_Ici_self hx
    exact h.frequently
  have h := hlocal.hasFDerivWithinAt_nonneg hf.hasDerivWithinAt.hasFDerivWithinAt htangent
  simpa using h

private theorem cut_bounded_update {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) {K η : ℝ} {q : Vec n} (hq : interiorCuts q) (hη : ∀ i, η ≤ q i)
    (hlevel : ∀ i, tailLevel Q q i ≤ K) : basicCutUpdate Q K η q ≤ q := by
  intro i
  apply max_le (hη i)
  have h : upperCut Q q i ≤ thresholdsOfCut Q K q i := by
    have hh := hlevel i
    unfold tailLevel lowerCut at hh
    simp_rw [lowerRank_eq_total_sub] at hh
    unfold thresholdsOfCut
    linarith
  have hc := (quantile_le_cdf_iff hQ hG i (interiorCuts_rank_bounds hn hq i).2).1 h
  unfold marginalSurvival
  linarith

/-- The Stieltjes tail budget, written as a truncated quantile integral. -/
def tailBudget (Q : Family n) (i : Fin n) (c : ℝ) : ℝ :=
  (∫ u in c..1, Q i u) - (1-c)*Q i c

def cutBudget (Q : Family n) (p : Vec n) : ℝ :=
  ∑ i, tailBudget Q i (lowerRank p i)

def initialBudget (Q : Family n) (η : ℝ) : ℝ :=
  ∑ i, tailBudget Q i (((n : ℝ)-1)*η)

private theorem tailBudget_nonneg {Q : Family n} (hQ : rankInput Q) (i : Fin n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) : 0 ≤ tailBudget Q i c := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hc.2.le
    (intervalIntegrable_const (c := Q i c))
    (rank_interval_integrable (hQ i).2.2 hc.1.le hc.2.le le_rfl)
    (fun u hu => (hQ i).2.1 hc ⟨hc.1.trans hu.1, hu.2⟩ hu.1.le)
  simp [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold tailBudget
  linarith

private theorem tailBudget_drop {Q : Family n} (hQ : rankInput Q) (i : Fin n)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    (1-b)*(Q i b-Q i a) ≤ tailBudget Q i a-tailBudget Q i b := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (intervalIntegrable_const (c := Q i a))
    (rank_interval_integrable (hQ i).2.2 ha.1.le hab hb.2.le)
    (fun u hu => (hQ i).2.1 ha ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩ hu.1.le)
  simp [intervalIntegral.integral_const, smul_eq_mul] at h
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (rank_interval_integrable (hQ i).2.2 ha.1.le hab hb.2.le)
    (rank_interval_integrable (hQ i).2.2 hb.1.le hb.2.le le_rfl)
  unfold tailBudget
  linarith

private theorem cutBudget_nonneg {Q : Family n} (hQ : rankInput Q) (hn : 2 ≤ n)
    {p : Vec n} (hp : interiorCuts p) : 0 ≤ cutBudget Q p :=
  Finset.sum_nonneg fun i _ => tailBudget_nonneg hQ i (interiorCuts_rank_bounds hn hp i).1

private theorem ordered_step_objective_bound {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) {K η : ℝ} {p r q : Vec n}
    (hp : interiorCuts p) (hr : interiorCuts r) (hq : interiorCuts q)
    (hpr : p ≤ r) (hrq : r ≤ q) (hupdate : r = basicCutUpdate Q K η p)
    (hlevel : ∀ i, tailLevel Q q i ≤ K) :
    cutObjective Q K q ≤ cutObjective Q K r +
      (1-total r)*(∑ j, (lowerCut Q r j-lowerCut Q p j)) := by
  let Δ (j : Fin n) := lowerCut Q r j-lowerCut Q p j
  have hΔ (j : Fin n) : 0 ≤ Δ j := sub_nonneg.mpr ((hQ j).2.1
    (interiorCuts_rank_bounds hn hp j).1 (interiorCuts_rank_bounds hn hr j).1 (lowerRank_mono hpr j))
  let e := ∑ j, Δ j
  have he : 0 ≤ e := Finset.sum_nonneg fun j _ => hΔ j
  have hrl (i : Fin n) : tailLevel Q r i ≤ K+e := by
    have h := upperCut_le_threshold hQ hG hr hn hupdate i
    unfold tailLevel thresholdsOfCut at *
    simp_rw [← lowerRank_eq_total_sub] at h
    change upperCut Q r i ≤ K - ∑ j ∈ Finset.univ.erase i, lowerCut Q p j at h
    have hadd := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
      (fun j _ _ => hΔ j)
    change (∑ j ∈ Finset.univ.erase i, Δ j) ≤ e at hadd
    dsimp only [Δ] at hadd
    rw [Finset.sum_sub_distrib] at hadd
    linarith
  exact threshold_objective_certificate hQ hG hn hr hq hrq he hrl hlevel

private theorem cutBudget_step {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) {K η : ℝ} {p r q : Vec n}
    (hp : interiorCuts p) (hr : interiorCuts r) (hq : interiorCuts q)
    (hpr : p ≤ r) (hrq : r ≤ q) (hupdate : r = basicCutUpdate Q K η p)
    (hlevel : ∀ i, tailLevel Q q i ≤ K) :
    cutObjective Q K q-cutObjective Q K r ≤ cutBudget Q p-cutBudget Q r := by
  let Δ (j : Fin n) := lowerCut Q r j-lowerCut Q p j
  have hΔ (j : Fin n) : 0 ≤ Δ j := sub_nonneg.mpr ((hQ j).2.1
    (interiorCuts_rank_bounds hn hp j).1 (interiorCuts_rank_bounds hn hr j).1 (lowerRank_mono hpr j))
  let e := ∑ j, Δ j
  have he : 0 ≤ e := Finset.sum_nonneg fun j _ => hΔ j
  have hobj := ordered_step_objective_bound hQ hG hn hp hr hq hpr hrq hupdate hlevel
  have hbudget : (1-total r)*e ≤ cutBudget Q p-cutBudget Q r := by
    unfold e cutBudget
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ (1-lowerRank r j)*Δ j := by
        apply mul_le_mul_of_nonneg_right _ (hΔ j)
        rw [lowerRank_eq_total_sub]
        linarith [hr.1 j]
      _ ≤ _ := tailBudget_drop hQ j (interiorCuts_rank_bounds hn hp j).1
        (interiorCuts_rank_bounds hn hr j).1 (lowerRank_mono hpr j)
  change cutObjective Q K q ≤ cutObjective Q K r + (1-total r)*e at hobj
  linarith

/-- Evaluate the quantile-integral objective using one shared total. -/
def thresholdObjective (Q : Family n) (K : ℝ) (p : Vec n) : ℝ :=
  let P := total p
  meanSum Q-K*P-∑ i, (rankPrimitive Q i (1-p i)-rankPrimitive Q i (P-p i))

private theorem thresholdObjective_eq {Q : Family n} (hQ : rankInput Q) (K : ℝ)
    {p : Vec n} (hp : feasible p) : thresholdObjective Q K p = cutObjective Q K p := by
  unfold thresholdObjective cutObjective
  have h := middleMass_eq_primitive hQ hp
  simp only [middleMass, lowerRank_eq_total_sub] at h
  linarith

/-- The sum of the lower-cut increments, recovered from the threshold changes. -/
def thresholdResidual (H H' : Vec n) : ℝ :=
  max 0 ((∑ i, (H i-H' i))/((n : ℝ)-1))

private theorem thresholdResidual_eq {Q : Family n} (hQ : rankInput Q) (hn : 2 ≤ n)
    {p r : Vec n} (hp : interiorCuts p) (hr : interiorCuts r) (hpr : p ≤ r) (K : ℝ) :
    thresholdResidual (thresholdsOfCut Q K p) (thresholdsOfCut Q K r) =
      ∑ j, (lowerCut Q r j-lowerCut Q p j) := by
  let Δ (j : Fin n) := lowerCut Q r j-lowerCut Q p j
  have hΔ (j : Fin n) : 0 ≤ Δ j := sub_nonneg.mpr ((hQ j).2.1
    (interiorCuts_rank_bounds hn hp j).1 (interiorCuts_rank_bounds hn hr j).1 (lowerRank_mono hpr j))
  have hsum : 0 ≤ ∑ j, Δ j := Finset.sum_nonneg fun j _ => hΔ j
  have hdiff (i : Fin n) : thresholdsOfCut Q K p i-thresholdsOfCut Q K r i =
      ∑ j ∈ Finset.univ.erase i, Δ j := by
    unfold thresholdsOfCut Δ lowerCut
    simp_rw [lowerRank_eq_total_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have hsum' : (∑ i, (∑ j ∈ Finset.univ.erase i, Δ j)) = ((n : ℝ)-1)*(∑ j, Δ j) := by
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
    ring
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  unfold thresholdResidual
  rw [show (∑ i, (thresholdsOfCut Q K p i-thresholdsOfCut Q K r i)) = _ from
    Finset.sum_congr rfl fun i _ => hdiff i, hsum', mul_div_cancel_left₀ _ (sub_pos.mpr hn').ne']
  exact max_eq_right hsum

/-- Every evaluation computes both endpoints of the bracket and retains the
largest lower endpoint and smallest upper endpoint obtained so far. With no
evaluations the upper endpoint is absent. -/
def thresholdBracketFrom (Q : Family n) (K η : ℝ) : ℕ → Vec n → ℝ × Option ℝ
  | 0, _ => (meanSum Q-K, none)
  | k+1, H =>
      match thresholdStep Q K η H with
      | none => (meanSum Q-K, some (meanSum Q-K))
      | some (p, H') =>
          let value := thresholdObjective Q K p
          let upper := max (meanSum Q-K) (value+(1-total p)*thresholdResidual H H')
          let rest := thresholdBracketFrom Q K η k H'
          (max value rest.1, some (min upper (rest.2.getD upper)))

def thresholdValueFrom (Q : Family n) (K η : ℝ) (k : ℕ) (H : Vec n) : ℝ :=
  (thresholdBracketFrom Q K η k H).1

/-- Lower endpoint after at most k threshold evaluations. -/
def thresholdValue (Q : Family n) (K η : ℝ) (k : ℕ) : ℝ :=
  thresholdValueFrom Q K η k (thresholdStart Q K η)

private theorem start_eq_thresholdsOfCut (Q : Family n) (K η : ℝ) :
    thresholdStart Q K η = thresholdsOfCut Q K (fun _ => η) := by
  funext i
  unfold thresholdStart thresholdsOfCut
  simp only [Vector.get_ofFn, total, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have he : (n : ℝ)*η-η = ((n : ℝ)-1)*η := by ring
  rw [he]

private theorem thresholdStep_eq_none (Q : Family n) (K η : ℝ) (H : Vec n)
    (h : 1 ≤ total (thresholdCuts Q η H)) : thresholdStep Q K η H = none := by
  unfold thresholdStep
  simp only [Vector.get_ofFn, total] at h ⊢
  rw [if_pos h]

private theorem thresholdValueFrom_bounds {Q : Family n} (hQ : rankInput Q) (hn : 0 < n)
    {K η : ℝ} (hη : 0 ≤ η) (hs : (n : ℝ)*η ≤ 1) (k : ℕ) (H : Vec n) :
    meanSum Q-K ≤ thresholdValueFrom Q K η k H ∧
      thresholdValueFrom Q K η k H ≤ floorMaximum Q K η := by
  have hface := face_le_floorMaximum hQ hn K hη hs
  induction k generalizing H with
  | zero => exact ⟨le_rfl, hface⟩
  | succ k ih =>
    by_cases hp : total (thresholdCuts Q η H) < 1
    · rw [thresholdValueFrom, thresholdBracketFrom, thresholdStep_equation Q K η H hp]
      simp only
      have hpF : feasible (thresholdCuts Q η H) := ⟨fun i => hη.trans (le_max_left _ _), hp.le⟩
      rw [thresholdObjective_eq hQ K hpF]
      have hcut : thresholdCuts Q η H ∈ floorCuts n η := ⟨fun _ => le_max_left _ _, hp.le⟩
      obtain ⟨q, hq, hmax⟩ := floorMaximum_attained hQ K hη hs
      have hv : cutObjective Q K (thresholdCuts Q η H) ≤ floorMaximum Q K η := by
        unfold floorMaximum
        rw [hmax.csSup_eq]
        exact hmax.2 ⟨_, hcut, rfl⟩
      exact ⟨(ih _).1.trans (le_max_right _ _), max_le hv (ih _).2⟩
    · rw [thresholdValueFrom, thresholdBracketFrom, thresholdStep_eq_none Q K η H (le_of_not_gt hp)]
      exact ⟨le_rfl, hface⟩

private theorem thresholdValueFrom_ge_cut {Q : Family n} (hQ : rankInput Q) {K η : ℝ} (hη : 0 ≤ η) {k l : ℕ}
    (hseq : ∀ t, total (basicCutSequence Q K η t) < 1) (hl : l < k) (a : ℕ) :
    cutObjective Q K (basicCutSequence Q K η (a+l+1)) ≤
      thresholdValueFrom Q K η k (thresholdsOfCut Q K (basicCutSequence Q K η a)) := by
  induction k generalizing a l with
  | zero => omega
  | succ k ih =>
    have hp : total (thresholdCuts Q η (thresholdsOfCut Q K (basicCutSequence Q K η a))) < 1 :=
      hseq (a+1)
    rw [thresholdValueFrom, thresholdBracketFrom, thresholdStep_equation Q K η _ hp]
    simp only
    have hpF : feasible (thresholdCuts Q η (thresholdsOfCut Q K (basicCutSequence Q K η a))) :=
      ⟨fun i => hη.trans (le_max_left _ _), hp.le⟩
    rw [thresholdObjective_eq hQ K hpF]
    change _ ≤ max (cutObjective Q K (basicCutSequence Q K η (a+1)))
      (thresholdValueFrom Q K η k (thresholdsOfCut Q K (basicCutSequence Q K η (a+1))))
    cases l with
    | zero => simpa using le_max_left (cutObjective Q K (basicCutSequence Q K η (a+1))) _
    | succ l =>
      have h := ih (l := l) (by omega) (a+1)
      rw [show a+(l+1)+1 = (a+1)+l+1 by omega]
      exact h.trans (le_max_right _ _)

private theorem cutBudget_start (Q : Family n) (η : ℝ) :
    cutBudget Q (basicCutSequence Q 0 η 0) = initialBudget Q η := by
  unfold cutBudget initialBudget
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [lowerRank_eq_total_sub]
  simp [basicCutSequence, total]
  ring

/-- At most k evaluations suffice for a width of R(c)/k on the restricted
simplex. This remains true if an iteration stops at the face. -/
theorem threshold_converges {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) (K : ℝ) {η : ℝ} (hη : 0 < η) (hs : (n : ℝ)*η < 1)
    {k : ℕ} (hk : 0 < k) :
    thresholdValue Q K η k ≤ floorMaximum Q K η ∧
      floorMaximum Q K η ≤ thresholdValue Q K η k + initialBudget Q η/(k : ℝ) := by
  have hface := thresholdValueFrom_bounds (K := K) hQ (by omega) hη.le hs.le k (thresholdStart Q K η)
  refine ⟨hface.2, ?_⟩
  have hbudget : 0 ≤ initialBudget Q η := by
    rw [← cutBudget_start Q η]
    apply cutBudget_nonneg hQ hn
    exact ⟨fun _ => hη, by simpa [basicCutSequence, total] using hs⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hfaceopt : floorMaximum Q K η = meanSum Q-K
  · rw [hfaceopt]
    exact hface.1.trans (le_add_of_nonneg_right (div_nonneg hbudget hk'.le))
  obtain ⟨q, hq, hmax⟩ := floorMaximum_attained hQ K hη.le hs.le
  have hqopt : floorMaximum Q K η = cutObjective Q K q := hmax.csSup_eq
  have hqi : interiorCuts q := ⟨fun i => hη.trans_le (hq.1 i), lt_of_le_of_ne hq.2 (by
    intro he
    exact hfaceopt (hqopt.trans (face_objective Q K he)))⟩
  have hlevels := floor_maximiser_levels hQ hG hn hq hqi hmax
  have hfixed := cut_bounded_update hQ hG hn hqi hq.1 hlevels
  let p := basicCutSequence Q K η
  have hinv (j : ℕ) := basicCutSequence_invariant hQ hn hη hq.1 hqi.2 hfixed j
  have hi (j : ℕ) : interiorCuts (p j) := ⟨fun i => hη.trans_le ((hinv j).1 i),
    (Finset.sum_le_sum fun i _ => (hinv j).2 i).trans_lt hqi.2⟩
  have hmono := basicCutSequence_monotone hQ hn hη hq.1 hqi.2 hfixed
  have hge (j : ℕ) (hj : j < k) : cutObjective Q K (p (j+1)) ≤ thresholdValue Q K η k := by
    have h := thresholdValueFrom_ge_cut hQ hη.le (fun t => (hi t).2) hj 0
    simpa [p, thresholdValue, basicCutSequence, start_eq_thresholdsOfCut Q K η] using h
  have hstep (j : ℕ) (hj : j < k) : floorMaximum Q K η-thresholdValue Q K η k ≤
      cutBudget Q (p j)-cutBudget Q (p (j+1)) := by
    rw [hqopt]
    have h := cutBudget_step hQ hG hn (hi j) (hi (j+1)) hqi (hmono (Nat.le_succ j))
      (hinv (j+1)).2 rfl hlevels
    linarith [hge j hj]
  have hsum := Finset.sum_le_sum (fun j (hj : j ∈ Finset.range k) => hstep j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub'] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hstart : cutBudget Q (p 0) = initialBudget Q η := cutBudget_start Q η
  rw [hstart] at hsum
  have hlast := cutBudget_nonneg hQ hn (hi k)
  have hdiv : floorMaximum Q K η-thresholdValue Q K η k ≤ initialBudget Q η/(k : ℝ) :=
    (le_div_iff₀ hk').2 (by nlinarith)
  linarith

/-- The returned upper endpoint is at least the face value. -/
private theorem bracket_upper_ge_face (Q : Family n) (K η : ℝ) (k : ℕ) (H : Vec n)
    {b : ℝ} (hb : meanSum Q-K ≤ b) :
    meanSum Q-K ≤ ((thresholdBracketFrom Q K η k H).2).getD b := by
  induction k generalizing H b with
  | zero => exact hb
  | succ k ih =>
    cases he : thresholdStep Q K η H with
    | none => simp [thresholdBracketFrom, he]
    | some pair =>
      rcases pair with ⟨p, H'⟩
      rw [thresholdBracketFrom, he]
      simp only [Option.getD_some]
      exact le_min (le_max_left _ _) (ih H' (le_max_left _ _))

private theorem bracket_upper_ge_optimum {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) {K η : ℝ} {q : Vec n} (hq : interiorCuts q)
    (hlevel : ∀ i, tailLevel Q q i ≤ K)
    (hi : ∀ j, interiorCuts (basicCutSequence Q K η j))
    (hmono : Monotone (basicCutSequence Q K η))
    (hinv : ∀ j, basicCutSequence Q K η j ≤ q)
    (k a : ℕ) {b : ℝ} (hb : cutObjective Q K q ≤ b) :
    cutObjective Q K q ≤ ((thresholdBracketFrom Q K η k
      (thresholdsOfCut Q K (basicCutSequence Q K η a))).2).getD b := by
  induction k generalizing a b with
  | zero => exact hb
  | succ k ih =>
    let p := basicCutSequence Q K η a
    let r := basicCutSequence Q K η (a+1)
    have hr : interiorCuts r := hi (a+1)
    have hp : interiorCuts p := hi a
    have hpr : p ≤ r := hmono (Nat.le_succ a)
    have hupdate : r = basicCutUpdate Q K η p := rfl
    have hstep := ordered_step_objective_bound hQ hG hn hp hr hq hpr (hinv (a+1)) hupdate hlevel
    have hcert : cutObjective Q K q ≤ max (meanSum Q-K)
        (thresholdObjective Q K r+(1-total r)*thresholdResidual (thresholdsOfCut Q K p)
          (thresholdsOfCut Q K r)) := by
      rw [thresholdObjective_eq hQ K (interiorCuts_feasible hr), thresholdResidual_eq hQ hn hp hr hpr K]
      exact hstep.trans (le_max_right _ _)
    change _ ≤ (thresholdBracketFrom Q K η (k+1) (thresholdsOfCut Q K p)).2.getD b
    have hP : total (thresholdCuts Q η (thresholdsOfCut Q K p)) < 1 := hr.2
    rw [thresholdBracketFrom, thresholdStep_equation Q K η _ hP]
    change cutObjective Q K q ≤ min
      (max (meanSum Q-K) (thresholdObjective Q K r+(1-total r)*thresholdResidual
        (thresholdsOfCut Q K p) (thresholdsOfCut Q K r)))
      ((thresholdBracketFrom Q K η k (thresholdsOfCut Q K r)).2.getD _)
    exact le_min hcert (ih (a+1) hcert)

/-- The upper endpoint retained by the algorithm bounds the restricted maximum.
The supplied default is used only if no evaluations have taken place. -/
theorem threshold_upper_valid {Q : Family n} (hQ : rankInput Q) (hG : scoreConvex Q)
    (hn : 2 ≤ n) (K : ℝ) {η : ℝ} (hη : 0 < η) (hs : (n : ℝ)*η < 1)
    (k : ℕ) {b : ℝ} (hb : floorMaximum Q K η ≤ b) :
    floorMaximum Q K η ≤ ((thresholdBracketFrom Q K η k (thresholdStart Q K η)).2).getD b := by
  by_cases hface : floorMaximum Q K η = meanSum Q-K
  · rw [hface] at hb ⊢
    exact bracket_upper_ge_face Q K η k _ hb
  obtain ⟨q, hq, hmax⟩ := floorMaximum_attained hQ K hη.le hs.le
  have hqopt : floorMaximum Q K η = cutObjective Q K q := hmax.csSup_eq
  have hqi : interiorCuts q := ⟨fun i => hη.trans_le (hq.1 i), lt_of_le_of_ne hq.2 (by
    intro he; exact hface (hqopt.trans (face_objective Q K he)))⟩
  have hlevel := floor_maximiser_levels hQ hG hn hq hqi hmax
  have hfixed := cut_bounded_update hQ hG hn hqi hq.1 hlevel
  have hinv (j : ℕ) := basicCutSequence_invariant hQ hn hη hq.1 hqi.2 hfixed j
  have hi (j : ℕ) : interiorCuts (basicCutSequence Q K η j) :=
    ⟨fun i => hη.trans_le ((hinv j).1 i),
      (Finset.sum_le_sum fun i _ => (hinv j).2 i).trans_lt hqi.2⟩
  have hmono := basicCutSequence_monotone hQ hn hη hq.1 hqi.2 hfixed
  rw [hqopt] at hb ⊢
  simpa [basicCutSequence, start_eq_thresholdsOfCut Q K η] using
    bracket_upper_ge_optimum hQ hG hn hqi hlevel hi hmono (fun j => (hinv j).2) k 0 hb

end Basket
