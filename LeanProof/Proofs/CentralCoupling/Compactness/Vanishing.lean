import LeanProof.Proofs.CentralCoupling.Compactness.MarginalCompactness

/-! Vanishing profiles in the presence of a positive endpoint. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal

namespace Basket

variable {n : ℕ}

/-- A coordinate with vanishing endpoint mass has vanishing survival at every positive
interior cut if another coordinate keeps positive endpoint mass. -/
theorem tendsto_survival_zero_of_companion_endpoint {z : ℕ → Family n}
    (hz : ∀ k, centralInput (z k)) {i j : Fin n} (hij : i ≠ j) {p : ℝ} (hp : 0 < p)
    (hi : Tendsto (fun k => endpoint (z k) i) atTop (𝓝 0))
    (hj : Tendsto (fun k => endpoint (z k) j) atTop (𝓝 p))
    {s : ℝ → ℝ} (hSurv : ∀ᵐ a ∂uniform01, Tendsto (fun k => survival (z k) i a) atTop (𝓝 (s a)))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => survival (z k) i x) atTop (𝓝 0) := by
  have hMass : uniform01 (Ioo 0 x) ≠ 0 := by
    rw [uniform01, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hx.2.le), Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hx.1).ne'
  obtain ⟨a, ha, hA⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hMass (ae_restrict_of_ae hSurv)
  have ha1 : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1.le, ha.2.trans hx.2⟩
  have hBound (k : ℕ) : survival (z k) i a ≤ 1 - endpoint (z k) j := by
    have hQ : endpoint (z k) j ≤ total (endpoint (z k)) - endpoint (z k) i := by
      have hSum : ∑ q ∈ Finset.univ.erase i, endpoint (z k) q =
          total (endpoint (z k)) - endpoint (z k) i := by
        unfold total
        exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
      rw [← hSum]
      exact Finset.single_le_sum (fun q _ => (Phi_pos (-(z k q 1))).le)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hS := antitoneOn_survival (hz k) i unitInterval.zero_mem
      (Ico_subset_Icc_self ha1) ha1.1
    linarith [(hz k).2.2.1 i]
  have hLess : s a < 1 := (le_of_tendsto_of_tendsto hA (tendsto_const_nhds.sub hj)
    (Eventually.of_forall hBound)).trans_lt (sub_lt_self _ hp)
  exact tendsto_survival_zero_of_vanishing_endpoint (fun k => (hz k).1 i |>.2.2)
    hi ha1 ha.2 hx.2.le hA hLess

/-- If an endpoint mass vanishes, an almost-everywhere limit of that coordinate's
survivals must be the survival of a deterministic point. -/
theorem unitLaw_dirac_of_vanishing_endpoint {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (f k))
    (hEnd : Tendsto (fun k => Phi (-(f k 1))) atTop (𝓝 0))
    (law : ProbabilityMeasure unitInterval)
    (hSurv : ∀ᵐ x ∂uniform01, Tendsto (fun k => Phi (-(f k x))) atTop
      (𝓝 (unitMeasureSurvival law x))) :
    ∃ a : unitInterval, (law : Measure unitInterval) = Measure.dirac a := by
  let μ : Measure ℝ := Measure.map Subtype.val (law : Measure unitInterval)
  have hm : Measurable (Subtype.val : unitInterval → ℝ) := measurable_subtype_coe
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 law.prop
  have hCdf (x : ℝ) : cdf μ x = 1 - unitMeasureSurvival law x := by
    have hSum := measure_add_measure_compl (μ := μ) (measurableSet_Iic (a := x))
    rw [compl_Iic, measure_univ] at hSum
    have hReal := congrArg ENNReal.toReal hSum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hReal
    rw [cdf_eq_real]
    have hTail : (μ (Ioi x)).toReal = unitMeasureSurvival law x := by
      simp only [μ, unitMeasureSurvival, measureReal_def,
        Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
      rfl
    rw [hTail] at hReal
    change (μ (Iic x)).toReal = _
    linarith
  have hQ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : quantile μ u ∈ unitInterval := by
    constructor
    · by_contra! hNeg
      have hOne : unitMeasureSurvival law (quantile μ u) = 1 := by
        have hFull : {x : unitInterval | quantile μ u < (x : ℝ)} = univ :=
          eq_univ_of_forall fun x => hNeg.trans_le x.prop.1
        simp [unitMeasureSurvival, hFull]
      have hLe := (quantile_le_iff μ hu).mp le_rfl
      rw [hCdf, hOne, sub_self] at hLe
      exact hu.1.not_ge hLe
    · apply (quantile_le_iff μ hu).mpr
      have hZero : unitMeasureSurvival law 1 = 0 := by
        have hEmpty : {x : unitInterval | (1 : ℝ) < (x : ℝ)} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x => not_lt.mpr x.prop.2
        simp [unitMeasureSurvival, hEmpty]
      rw [hCdf, hZero, sub_zero]
      exact hu.2.le
  have hPoint (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
      ∃ x ∈ Ioo a b, Tendsto (fun k => Phi (-(f k x))) atTop (𝓝 (unitMeasureSurvival law x)) := by
    have hMass : uniform01 (Ioo a b) ≠ 0 := by
      rw [uniform01, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo ha hb), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    exact Measure.exists_mem_of_measure_ne_zero_of_ae hMass (ae_restrict_of_ae hSurv)
  have hNotLess {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
      ¬ quantile μ u < quantile μ v := by
    intro hlt
    let m := (quantile μ u + quantile μ v) / 2
    have hm1 : quantile μ u < m := by dsimp [m]; linarith
    have hm2 : m < quantile μ v := by dsimp [m]; linarith
    obtain ⟨a, ha, hA⟩ := hPoint _ _ (hQ u hu).1 hm1 (hm2.le.trans (hQ v hv).2)
    obtain ⟨b, hb, hB⟩ := hPoint _ _ ((hQ u hu).1.trans hm1.le) hm2 (hQ v hv).2
    have haPos : 0 < a := (hQ u hu).1.trans_lt ha.1
    have hbOne : b < 1 := hb.2.trans_le (hQ v hv).2
    have hAlo := (quantile_le_iff μ hu).mp ha.1.le
    have hBhi : cdf μ b < v := by
      by_contra! h
      exact hb.2.not_ge ((quantile_le_iff μ hv).2 h)
    rw [hCdf] at hAlo hBhi
    have hZero := tendsto_survival_zero_of_vanishing_endpoint hf hEnd
      ⟨haPos.le, (ha.2.trans hb.1).trans hbOne⟩ (ha.2.trans hb.1) hbOne.le
      hA (by linarith [hu.1])
    have hEq := tendsto_nhds_unique hB hZero
    linarith [hv.2]
  have hHalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  let a : unitInterval := ⟨quantile μ (1 / 2), hQ _ hHalf⟩
  have hAe : quantile μ =ᵐ[uniform01] fun _ => (a : ℝ) := by
    filter_upwards [ae_rank_mem] with u hu
    exact le_antisymm (le_of_not_gt (hNotLess hHalf hu)) (le_of_not_gt (hNotLess hu hHalf))
  have hDirac : μ = Measure.dirac (a : ℝ) := by
    rw [← map_quantile_uniform01 μ, Measure.map_congr hAe, Measure.map_const]
    simp
  refine ⟨a, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective ?_⟩
  rw [Measure.map_dirac' hm]
  exact hDirac

private theorem integral_cubeCoupling_coordinate {m : Fin n → ProbabilityMeasure unitInterval}
    {law : ProbabilityMeasure (Cube n)} (hLaw : law ∈ cubeCouplings m)
    (i : Fin n) (g : C(unitInterval, ℝ)) :
    (∫ x, g (x i) ∂(law : Measure (Cube n))) = ∫ y, g y ∂(m i : Measure unitInterval) := by
  have heq := congrArg (fun p : ProbabilityMeasure unitInterval => (p : Measure unitInterval)) (hLaw i)
  change Measure.map (fun x : Cube n => x i) (law : Measure (Cube n)) = _ at heq
  rw [← heq, integral_map (measurable_pi_apply i).aemeasurable g.continuous.aestronglyMeasurable]

/-- Control the minimum put by deviations from a deterministic vector of sum one. -/
theorem centralError_le_integral_abs_sub {m : Fin n → ProbabilityMeasure unitInterval}
    (a : Cube n) (ha : total (cubeValues a) = 1) :
    centralError m ≤ ∑ i, ∫ y, |(y : ℝ) - (a i : ℝ)| ∂(m i : Measure unitInterval) := by
  obtain ⟨law, hLaw⟩ := cubeCouplings_nonempty m
  refine (centralError_le hLaw).trans ?_
  let g (i : Fin n) : C(unitInterval, ℝ) := ⟨fun x => |(x : ℝ) - (a i : ℝ)|, by
    exact (continuous_subtype_val.sub continuous_const).abs⟩
  have hCoordInt (i : Fin n) : Integrable (fun x : Cube n => g i (x i)) (law : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ ((g i).comp ⟨_, continuous_apply i⟩)).integrable _
  have hPut : Integrable (fun x => cubePut (n := n) x) (law : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _
  have hBound (x : Cube n) : cubePut x ≤ ∑ i, g i (x i) := by
    change max (1 - total (cubeValues x)) 0 ≤ ∑ i, |(x i : ℝ) - (a i : ℝ)|
    refine max_le ?_ (Finset.sum_nonneg fun i _ => abs_nonneg _)
    rw [← ha, total, total, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by
      change (a i : ℝ) - (x i : ℝ) ≤ |(x i : ℝ) - (a i : ℝ)|
      linarith [neg_abs_le ((x i : ℝ) - (a i : ℝ))]
  calc
    _ ≤ ∫ x, ∑ i, g i (x i) ∂(law : Measure (Cube n)) :=
      integral_mono hPut (integrable_finsetSum _ (fun i _ => hCoordInt i)) hBound
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hCoordInt i)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_cubeCoupling_coordinate hLaw i (g i)

theorem tendsto_centralError_zero_of_tendsto_dirac (m : ℕ → Fin n → ProbabilityMeasure unitInterval)
    (a : Cube n) (ha : total (cubeValues a) = 1)
    (h : ∀ i, Tendsto (fun k => m k i) atTop (𝓝 (⟨Measure.dirac (a i), inferInstance⟩ :
      ProbabilityMeasure unitInterval))) :
    Tendsto (fun k => centralError (m k)) atTop (𝓝 0) := by
  have hCoord (i : Fin n) :
      Tendsto (fun k => ∫ y, |(y : ℝ) - (a i : ℝ)| ∂(m k i : Measure unitInterval)) atTop (𝓝 0) := by
    let g : C(unitInterval, ℝ) := ⟨fun x => |(x : ℝ) - (a i : ℝ)|, by
      exact (continuous_subtype_val.sub continuous_const).abs⟩
    have hConv := (ProbabilityMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp (h i)
    simpa [g, integral_dirac, Function.comp_def] using hConv
  have hSum := tendsto_finsetSum Finset.univ (fun i _ => hCoord i)
  rw [Finset.sum_const_zero] at hSum
  exact squeeze_zero (fun k => centralError_nonneg (m k))
    (fun _ => centralError_le_integral_abs_sub a ha) hSum

theorem integral_unitLaw_eq_survival (s : SurvivalProfile) :
    (∫ y : unitInterval, (y : ℝ) ∂(s.unitLaw : Measure unitInterval)) =
      ∫ x, s.value x ∂uniform01 := by
  have hInt : Integrable (fun y : unitInterval => (y : ℝ)) (s.unitLaw : Measure unitInterval) :=
    (ContinuousMap.equivBoundedOfCompact _ _ ⟨_, continuous_subtype_val⟩).integrable _
  rw [hInt.integral_eq_integral_meas_lt (Eventually.of_forall fun y : unitInterval => y.prop.1)]
  calc
    _ = ∫ x, (s.unitLaw : Measure unitInterval).real {y | x < (y : ℝ)} ∂uniform01 := by
      unfold uniform01
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      intro x hx
      have h1 : 1 ≤ x := le_of_not_gt fun ht => hx.2 ⟨hx.1, ht⟩
      have hEmpty : {y : unitInterval | x < (y : ℝ)} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y => not_lt.mpr (y.prop.2.trans h1)
      simp [hEmpty]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact unitLaw_tail s hx

/-- Removing coordinates with vanishing endpoint masses leaves a limiting total mean of one
if at least one retained endpoint stays positive. -/
theorem tendsto_retained_survivalMean_of_vanishing {m : ℕ} {z : ℕ → Family n}
    (hz : ∀ k, centralInput (z k)) (j : Fin m ↪ Fin n) (ends : Cube n)
    (hEnd : ∀ i, Tendsto (fun k => endpoint (z k) i) atTop (𝓝 (ends i : ℝ)))
    (hSome : ∃ i, 0 < (ends i : ℝ)) (hDrop : ∀ i, i ∉ range j → (ends i : ℝ) = 0)
    (laws : Fin n → ProbabilityMeasure unitInterval)
    (hSurv : ∀ i, ∀ᵐ x ∂uniform01, Tendsto (fun k => survival (z k) i x) atTop
      (𝓝 (unitMeasureSurvival (laws i) x))) :
    Tendsto (fun k => ∑ i, ∫ x, survival (z k) (j i) x ∂uniform01) atTop (𝓝 1) := by
  classical
  let kept : Finset (Fin n) := Finset.univ.map j
  obtain ⟨i₀, hPos⟩ := hSome
  have hVan (i : Fin n) (hi : i ∉ kept) : Tendsto
      (fun k => ∫ x, survival (z k) i x ∂uniform01) atTop (𝓝 0) := by
    have hMissing : i ∉ range j := by simpa [kept] using hi
    have hEq := hDrop i hMissing
    have hNe : i ≠ i₀ := by rintro rfl; linarith
    have hLimit : ∀ᵐ x ∂uniform01, Tendsto (fun k => survival (z k) i x) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact tendsto_survival_zero_of_companion_endpoint hz hNe hPos
        (hEq ▸ hEnd i) (hEnd i₀) (hSurv i) hx
    have hD := tendsto_integral_of_dominated_convergence (μ := uniform01)
      (F := fun k => survival (z k) i) (f := fun _ => 0) (fun _ => 1)
    simp only [integral_zero] at hD
    refine hD (fun k => ((continuousOn_survival (hz k) i).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self : Integrable (survival (z k) i) uniform01).aestronglyMeasurable)
      (integrable_const 1) (fun k => Eventually.of_forall fun x => ?_) hLimit
    change ‖Phi (-(z k i x))‖ ≤ 1
    rw [Real.norm_of_nonneg (Phi_pos (-(z k i x))).le]
    exact (Phi_lt_one (-(z k i x))).le
  have hVanSum := tendsto_finsetSum keptᶜ (fun i hi => hVan i (Finset.mem_compl.mp hi))
  simp only [Finset.sum_const_zero] at hVanSum
  have hEq (k : ℕ) : (∑ i, ∫ x, survival (z k) (j i) x ∂uniform01) =
      1 - ∑ i ∈ keptᶜ, ∫ x, survival (z k) i x ∂uniform01 := by
    rw [← (hz k).2.2.2, ← Finset.sum_add_sum_compl kept]
    simp [kept]
  have hLim := (tendsto_const_nhds (x := (1 : ℝ))).sub hVanSum
  rw [sub_zero] at hLim
  exact hLim.congr' (Eventually.of_forall fun k => (hEq k).symm)

/-- A central maximizing sequence cannot have all endpoint masses tending to zero
and a strictly positive limiting error. -/
theorem exists_subseq_tendsto_centralError_zero_of_all_endpoints_vanish (z : ℕ → Family n)
    (h : ∀ k, centralInput (z k))
    (hEnd : ∀ i, Tendsto (fun k => endpoint (z k) i) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto
      (fun k => centralError (fun i => (centralSurvivalProfile (z (σ k)) (h (σ k)) i).unitLaw))
      atTop (𝓝 0) := by
  let s (k : ℕ) (i : Fin n) := centralSurvivalProfile (z k) (h k) i
  obtain ⟨σ, laws, _, hσ, hLaws, _, hSurv⟩ := survivalProfiles_subseq s
  have hDirac (i : Fin n) : ∃ a : unitInterval, (laws i : Measure unitInterval) = Measure.dirac a :=
    unitLaw_dirac_of_vanishing_endpoint (fun k => (h (σ k)).1 i |>.2.2)
      ((hEnd i).comp hσ.tendsto_atTop) (laws i) (hSurv i)
  choose a ha using hDirac
  have hEq (i : Fin n) : laws i = ⟨Measure.dirac (a i), inferInstance⟩ := Subtype.ext (ha i)
  have hMean (i : Fin n) :
      Tendsto (fun k => ∫ x, (s (σ k) i).value x ∂uniform01) atTop (𝓝 (a i : ℝ)) := by
    let g : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    have hConv := (ProbabilityMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp
      (hLaws i)
    simpa [g, Function.comp_def, hEq i, integral_dirac, integral_unitLaw_eq_survival] using hConv
  have hSum := tendsto_finsetSum Finset.univ (fun i _ => hMean i)
  have hA : total (cubeValues a) = 1 := tendsto_nhds_unique hSum
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (h (σ k)).2.2.2.symm))
  refine ⟨σ, hσ, tendsto_centralError_zero_of_tendsto_dirac (fun k i => (s (σ k) i).unitLaw) a hA ?_⟩
  intro i
  simpa only [hEq i] using hLaws i

end Basket
