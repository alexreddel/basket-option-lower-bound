import LeanProof.Proofs.CentralCoupling.Marginals.MeanCriterion

/-! Subsequence compactness for survival laws and endpoint masses. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal NNReal

namespace Basket

variable {n : ℕ}

/-- The survival of a probability law on the unit interval, viewed as a function of a real cut. -/
def unitMeasureSurvival (law : ProbabilityMeasure unitInterval) (x : ℝ) : ℝ :=
  (law : Measure unitInterval).real {y | x < (y : ℝ)}

theorem antitone_unitMeasureSurvival (law : ProbabilityMeasure unitInterval) :
    Antitone (unitMeasureSurvival law) := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz => hxy.trans_lt hz)

private theorem ae_measure_singleton_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂uniform01, μ {x} = 0 := by
  let : NullSingletonClass uniform01 := by unfold uniform01; infer_instance
  have hCount := (monotone_cdf μ).countable_not_continuousAt
  filter_upwards [hCount.ae_notMem uniform01] with x hx
  have hc : ContinuousAt (cdf μ) x := by simpa using hx
  have hLeft := (Monotone.continuousWithinAt_Iio_iff_leftLim_eq (monotone_cdf μ)).mp
    hc.continuousWithinAt
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton, hLeft, sub_self, ENNReal.ofReal_zero]

theorem ae_tendsto_unitMeasureSurvival {laws : ℕ → ProbabilityMeasure unitInterval}
    {law : ProbabilityMeasure unitInterval} (h : Tendsto laws atTop (𝓝 law)) :
    ∀ᵐ x ∂uniform01, Tendsto (fun k => unitMeasureSurvival (laws k) x) atTop
      (𝓝 (unitMeasureSurvival law x)) := by
  let clipCoerce (l : ProbabilityMeasure unitInterval) : ProbabilityMeasure ℝ := l.map Subtype.val
  have hContinuous : Continuous clipCoerce := ProbabilityMeasure.continuous_map continuous_subtype_val
  have hWeak : Tendsto (clipCoerce ∘ laws) atTop (𝓝 (clipCoerce law)) :=
    hContinuous.continuousAt.tendsto.comp h
  filter_upwards [ae_measure_singleton_zero (clipCoerce law : Measure ℝ)] with x hx
  have hFront : (clipCoerce law : Measure ℝ) (frontier (Ioi x)) = 0 := by
    rwa [frontier_Ioi]
  have hTail := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeak hFront
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top (clipCoerce law : Measure ℝ) (Ioi x))).comp hTail
  change Tendsto (fun k => ((laws k : Measure unitInterval) (Subtype.val ⁻¹' Ioi x)).toReal)
    atTop (𝓝 (((law : Measure unitInterval) (Subtype.val ⁻¹' Ioi x)).toReal))
  simpa only [clipCoerce, ProbabilityMeasure.toMeasure_map, unitMeasureSurvival, measureReal_def,
    Measure.map_apply measurable_subtype_coe measurableSet_Ioi, Function.comp_def] using hReal

/-- Extract one subsequence on which every law converges weakly, every endpoint mass converges,
and the original survivals converge almost everywhere on the open rank interval. -/
theorem survivalProfiles_subseq (s : ℕ → Fin n → SurvivalProfile) :
    ∃ (σ : ℕ → ℕ) (laws : Fin n → ProbabilityMeasure unitInterval) (ends : Cube n),
      StrictMono σ ∧
        (∀ i, Tendsto (fun k => (s (σ k) i).unitLaw) atTop (𝓝 (laws i))) ∧
        (∀ i, Tendsto (fun k => (s (σ k) i).value 1) atTop (𝓝 (ends i : ℝ))) ∧
        ∀ i, ∀ᵐ x ∂uniform01, Tendsto (fun k => (s (σ k) i).value x) atTop
          (𝓝 (unitMeasureSurvival (laws i) x)) := by
  let seq (k : ℕ) (i : Fin n) : ProbabilityMeasure unitInterval × unitInterval :=
    ⟨(s k i).unitLaw, ⟨(s k i).value 1, (s k i).nonneg 1 unitInterval.one_mem,
      (s k i).le_one 1 unitInterval.one_mem⟩⟩
  obtain ⟨limit, _, σ, hσ, hLim⟩ := isCompact_univ.tendsto_subseq (fun k => mem_univ (seq k))
  have hCoord (i : Fin n) : Tendsto (fun k => seq (σ k) i) atTop (𝓝 (limit i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hLim
  have hLaws (i : Fin n) : Tendsto (fun k => (s (σ k) i).unitLaw) atTop (𝓝 (limit i).1) := by
    have hc : Continuous (Prod.fst : ProbabilityMeasure unitInterval × unitInterval → _) := continuous_fst
    exact (hc.continuousAt (x := limit i)).tendsto.comp (hCoord i)
  have hEnds (i : Fin n) : Tendsto (fun k => (s (σ k) i).value 1) atTop (𝓝 ((limit i).2 : ℝ)) := by
    have hc : Continuous (fun v : ProbabilityMeasure unitInterval × unitInterval => (v.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact (hc.continuousAt (x := limit i)).tendsto.comp (hCoord i)
  refine ⟨σ, fun i => (limit i).1, fun i => (limit i).2, hσ, hLaws, hEnds, ?_⟩
  intro i
  filter_upwards [ae_tendsto_unitMeasureSurvival (hLaws i),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hlim hx
  simpa only [seq, unitMeasureSurvival, unitLaw_tail _ hx] using hlim

/-- The bounded subsequence convergence of survivals also holds in L¹. -/
theorem tendsto_integral_abs_survival_sub_of_ae (s : ℕ → SurvivalProfile)
    (law : ProbabilityMeasure unitInterval)
    (h : ∀ᵐ x ∂uniform01, Tendsto (fun k => (s k).value x) atTop
      (𝓝 (unitMeasureSurvival law x))) :
    Tendsto (fun k => ∫ x, |(s k).value x - unitMeasureSurvival law x| ∂uniform01)
      atTop (𝓝 0) := by
  have hD := tendsto_integral_of_dominated_convergence
    (μ := uniform01) (F := fun k x => |(s k).value x - unitMeasureSurvival law x|)
    (f := fun _ => 0) (fun _ => 1)
  simp only [integral_zero] at hD
  refine hD ?_ (integrable_const 1) ?_ ?_
  · intro k
    have hInt : Integrable (s k).value uniform01 :=
      (s k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hInt.aestronglyMeasurable.sub
      (antitone_unitMeasureSurvival law).measurable.aestronglyMeasurable).norm
  · intro k
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have hs0 := (s k).nonneg x (Ioo_subset_Icc_self hx)
    have hs1 := (s k).le_one x (Ioo_subset_Icc_self hx)
    have ht0 : 0 ≤ unitMeasureSurvival law x := ENNReal.toReal_nonneg
    have ht1 : unitMeasureSurvival law x ≤ 1 := measureReal_le_one
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith
  · filter_upwards [h] with x hx
    have hSub := hx.sub (tendsto_const_nhds (x := unitMeasureSurvival law x))
    simpa only [sub_self, abs_zero] using hSub.abs

/-- The vertex law solves the C2 degeneracy where all survivals are constant and their
constants sum to one. -/
theorem centralError_eq_zero_of_constant_survivals (s : Fin n → SurvivalProfile)
    (p : Vec n) (hp : feasible p) (hP : total p = 1)
    (hs : ∀ (i : Fin n) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 → (s i).value x = p i) :
    centralError (fun i => (s i).unitLaw) = 0 := by
  obtain ⟨law, _⟩ := cubeCouplings_nonempty (fun i => (s i).unitLaw)
  have hMix : vertexMixture p hp law ∈ cubeCouplings (fun i => (s i).unitLaw) := by
    apply cubeCouplings_of_survival
    intro i x hx
    rw [vertexMixture_tail p hp law i hx, hs i x hx, hP, sub_self, zero_mul, add_zero]
  apply le_antisymm _ (centralError_nonneg _)
  exact (centralError_le hMix).trans_eq (by rw [vertexMixture_put p hp law, hP, sub_self, zero_mul])

/-- A common ultrafilter gives pointwise limits of all the bounded scores on the closed
interval, preserving concavity and monotonicity. -/
theorem exists_pointwise_score_limit {z : ℕ → Family n} {L U : ℝ} (hLU : L ≤ U)
    (hRange : ∀ᶠ k in (atTop : Filter ℕ), ∀ i x, x ∈ Icc (0 : ℝ) 1 → z k i x ∈ Icc L U)
    (hShape : ∀ k i, MonotoneOn (z k i) (Icc (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (z k i)) :
    ∃ (l : Ultrafilter ℕ) (f : Family n), (l : Filter ℕ) ≤ atTop ∧
      (∀ i x, x ∈ Icc (0 : ℝ) 1 → Tendsto (fun k => z k i x) (l : Filter ℕ) (𝓝 (f i x))) ∧
      ∀ i, MonotoneOn (f i) (Icc (0 : ℝ) 1) ∧ ConcaveOn ℝ (Icc (0 : ℝ) 1) (f i) := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let proj (i : Fin n) (x : ℝ) (k : ℕ) := Set.projIcc L U hLU (z k i x)
  let f (i : Fin n) (x : ℝ) := ((l.map (proj i x)).lim : Icc L U).val
  have hLimit (i : Fin n) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun k => z k i x) (l : Filter ℕ) (𝓝 (f i x)) := by
    have hProj : Tendsto (proj i x) (l : Filter ℕ) (𝓝 (l.map (proj i x)).lim) :=
      (l.map (proj i x)).le_nhds_lim
    have hVal : Tendsto (fun k => (proj i x k : ℝ)) (l : Filter ℕ) (𝓝 (f i x)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hProj
    apply hVal.congr'
    filter_upwards [hl hRange] with k hk
    change (proj i x k : ℝ) = z k i x
    simp [proj, projIcc_of_mem hLU (hk i x hx)]
  refine ⟨l, f, hl, hLimit, fun i => ⟨?_, ?_⟩⟩
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto (hLimit i x hx) (hLimit i y hy)
      (Eventually.of_forall fun k => (hShape k i).1 hx hy hxy)
  · refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
    exact le_of_tendsto_of_tendsto
      (((hLimit i x hx).const_mul a).add ((hLimit i y hy).const_mul b))
      (hLimit i _ hxy) (Eventually.of_forall fun k => (hShape k i).2.2 hx hy ha hb hab)

/-- Positive lower bounds on both endpoint cuts keep a central score in a compact interval. -/
theorem score_bounds_of_endpoint_cuts {z : Family n} (h : centralInput z) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) {i : Fin n}
    (hp : δ ≤ endpoint z i) (hq : δ ≤ total (endpoint z) - endpoint z i)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : z i x ∈ Icc (Z δ) (-Z δ) := by
  have hSlo : δ ≤ survival z i x := hp.trans
    (antitoneOn_survival h i hx unitInterval.one_mem hx.2)
  have hShi : survival z i x ≤ 1 - δ := by
    have hs := antitoneOn_survival h i unitInterval.zero_mem hx hx.1
    linarith [h.2.2.1 i]
  constructor
  · apply strictMono_Phi.le_iff_le.mp
    rw [Phi_Z hδ]
    change Phi (-(z i x)) ≤ 1 - δ at hShi
    rw [Phi_neg] at hShi
    linarith
  · change δ ≤ Phi (-(z i x)) at hSlo
    rw [← Phi_Z hδ] at hSlo
    linarith [strictMono_Phi.le_iff_le.mp hSlo]

/-- On any closed interval separated from zero, monotonicity and concavity give a uniform
Lipschitz bound from a bound on the oscillation on `[0,1]`. -/
theorem score_sub_le_of_monotone_concave {f : ℝ → ℝ}
    (hm : MonotoneOn f (Icc (0 : ℝ) 1))
    (hc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) {a x y : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    f y - f x ≤ ((f 1 - f 0) / a) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy'
  · simp
  have hx0 : 0 < x := ha.trans_le hax
  have h01 : 0 ≤ f 1 - f 0 := sub_nonneg.mpr
    (hm unitInterval.zero_mem unitInterval.one_mem zero_le_one)
  have hs := hc.slope_anti_adjacent (x := 0) (y := x) (z := y)
    unitInterval.zero_mem ⟨hx0.le.trans hxy, hy⟩ hx0 hxy'
  rw [sub_zero] at hs
  have hSeg : f x - f 0 ≤ f 1 - f 0 := sub_le_sub_right
    (hm ⟨hx0.le, hxy.trans hy⟩ unitInterval.one_mem (hxy.trans hy)) _
  have hQ : (f x - f 0) / x ≤ (f 1 - f 0) / a :=
    (div_le_div_of_nonneg_right hSeg hx0.le).trans (div_le_div_of_nonneg_left h01 ha hax)
  exact (div_le_iff₀ (sub_pos.mpr hxy')).mp (hs.trans hQ)

/-- The right endpoint is continuous for a concave, nondecreasing score. The only possible
endpoint discontinuity is at zero. -/
theorem continuousOn_Ioc_of_monotone_concave {f : ℝ → ℝ}
    (hm : MonotoneOn f (Icc (0 : ℝ) 1)) (hc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) :
    ContinuousOn f (Ioc (0 : ℝ) 1) := by
  intro x hx
  let a := x / 2
  have ha : 0 < a := half_pos hx.1
  have hax : a < x := half_lt_self hx.1
  have hIcc : Icc a 1 ∈ 𝓝[Ioc (0 : ℝ) 1] x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hax)] with y hy hay
    exact ⟨hay.le, hy.2⟩
  have ha0 : 0 ≤ (f 1 - f 0) / a := div_nonneg (sub_nonneg.mpr
    (hm unitInterval.zero_mem unitInterval.one_mem zero_le_one)) ha.le
  let K : ℝ≥0 := ⟨(f 1 - f 0) / a, ha0⟩
  have hLip : LipschitzOnWith K f (Icc a 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rcases le_total y z with hh | hh
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hm ⟨ha.le.trans hy.1, hy.2⟩
        ⟨ha.le.trans hz.1, hz.2⟩ hh)), Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hh)]
      have h := score_sub_le_of_monotone_concave hm hc ha hy.1 hh hz.2
      change - (f y - f z) ≤ ((f 1 - f 0) / a) * -(y - z)
      linarith
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm ⟨ha.le.trans hz.1, hz.2⟩
        ⟨ha.le.trans hy.1, hy.2⟩ hh)), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hh)]
      exact score_sub_le_of_monotone_concave hm hc ha hz.1 hh hy.2
  exact (hLip.continuousOn x ⟨hax.le, hx.2⟩).mono_of_mem_nhdsWithin hIcc

end Basket
