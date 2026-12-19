import LeanProof.Proofs.ConvexOrder.ToStopLoss

/-! Stop-loss dominance with matching means implies convex order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Basket

private def gridStep (g : ℝ → ℝ) (d : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  g 0 + ∑ k ∈ Finset.range m,
    ((Ici (((k : ℝ) + 1) * d)).indicator
      (fun _ => g (((k : ℝ) + 1) * d) - g ((k : ℝ) * d))) x

private def gridPrimitive (g : ℝ → ℝ) (d : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  g 0 * max x 0 + ∑ k ∈ Finset.range m,
    (g (((k : ℝ) + 1) * d) - g ((k : ℝ) * d)) * max (x - ((k : ℝ) + 1) * d) 0

private theorem gridStep_eq (g : ℝ → ℝ) {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (m : ℕ) :
    gridStep g d m x = g ((↑(min m ⌊x / d⌋₊) : ℝ) * d) := by
  let q := min m ⌊x / d⌋₊
  have hset : (Finset.range m).filter (fun k : ℕ => ((k : ℝ) + 1) * d ≤ x) =
      Finset.range q := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, q, lt_min_iff]
    rw [← le_div_iff₀ hd, ← Nat.cast_one, ← Nat.cast_add,
      ← Nat.le_floor_iff (div_nonneg hx hd.le), Nat.add_one_le_iff]
  simp only [gridStep, indicator, mem_Ici, ← Finset.sum_filter, hset]
  have he : (∑ k ∈ Finset.range q, (g (((k : ℝ) + 1) * d) - g ((k : ℝ) * d))) =
      g ((q : ℝ) * d) - g 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] using
      Finset.sum_range_sub (fun k : ℕ => g ((k : ℝ) * d)) q
  rw [he]
  ring

private theorem measurable_gridStep (g : ℝ → ℝ) (d : ℝ) (m : ℕ) :
    Measurable (gridStep g d m) := by
  let G (k : ℕ) := (Ici (((k : ℝ) + 1) * d)).indicator
    (fun _ => g (((k : ℝ) + 1) * d) - g ((k : ℝ) * d))
  have hG (k : ℕ) : Measurable (G k) := measurable_const.indicator measurableSet_Ici
  exact measurable_const.add (Finset.measurable_fun_sum (Finset.range m) fun k _ => hG k)

private theorem integral_gridStep (g : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (m : ℕ) (X : ℝ)
    (hX : 0 ≤ X) : (∫ t in Ioc 0 X, gridStep g d m t) = gridPrimitive g d m X := by
  let μ := volume.restrict (Ioc (0 : ℝ) X)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hi (a b : ℝ) : Integrable ((Ici a).indicator (fun _ : ℝ => b)) μ :=
    (integrable_const b).indicator measurableSet_Ici
  have hterm (a b : ℝ) (ha : 0 ≤ a) :
      (∫ t, (Ici a).indicator (fun _ : ℝ => b) t ∂μ) = b * max (X - a) 0 := by
    have hc : Ioi a ∩ Ioc 0 X = Ioc a X := by
      ext t
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.trans_lt h.1, h.2⟩⟩
    have he : (Ici a).indicator (fun _ : ℝ => b) =ᵐ[μ] (Ioi a).indicator (fun _ : ℝ => b) := by
      let : NullSingletonClass μ := by dsimp [μ]; infer_instance
      filter_upwards [μ.ae_ne a] with x hx
      by_cases h : a < x
      · rw [indicator_of_mem h.le, indicator_of_mem h]
      · have hh : x ∉ Ici a := fun ha => hx (le_antisymm (le_of_not_gt h) ha)
        rw [indicator_of_notMem hh, indicator_of_notMem h]
    rw [integral_congr_ae he, integral_indicator measurableSet_Ioi, integral_const,
      measureReal_restrict_apply_univ]
    change (volume.restrict (Ioc 0 X)).real (Ioi a) • b = _
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioi, hc, ← measureReal_def,
      Real.volume_real_Ioc, smul_eq_mul, mul_comm]
  change (∫ t, gridStep g d m t ∂μ) = _
  unfold gridStep gridPrimitive
  rw [integral_add (integrable_const (g 0)) (integrable_finsetSum _ fun _ _ => hi _ _),
    integral_finsetSum _ (fun _ _ => hi _ _), integral_const]
  congr 1
  · have hμ : μ.real univ = X := by
      change (volume.restrict (Ioc 0 X)).real univ = X
      rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hX, sub_zero]
    rw [hμ, smul_eq_mul, max_eq_left hX, mul_comm]
  · apply Finset.sum_congr rfl
    intro k _
    exact hterm _ _ (by positivity)

private def stepWidth (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹
private def stepCount (m : ℕ) : ℕ := (m + 1) ^ 2

private theorem stepWidth_pos (m : ℕ) : 0 < stepWidth m := by unfold stepWidth; positivity

private theorem tendsto_stepWidth : Tendsto stepWidth atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private theorem tendsto_gridRank {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m => (↑(min (stepCount m) ⌊x / stepWidth m⌋₊) : ℝ) * stepWidth m) atTop (𝓝 x) := by
  have hlarge : ∀ᶠ m : ℕ in atTop, x ≤ (m : ℝ) + 1 :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop x)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hlarge, tendsto_stepWidth.eventually (gt_mem_nhds hε)] with m hm hδ
  have hd := stepWidth_pos m
  have hmul : (stepCount m : ℝ) * stepWidth m = (m : ℝ) + 1 := by
    simp [stepCount, stepWidth, pow_two, mul_assoc, mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)]
  have hle : x / stepWidth m ≤ (stepCount m : ℝ) := (div_le_iff₀ hd).2 (hm.trans_eq hmul.symm)
  rw [min_eq_right (Nat.floor_le_of_le hle), Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))))]
  have he := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x / stepWidth m))
  linarith

private theorem primitiveApprox_bound {g : ℝ → ℝ} (hg : Monotone g) (hg₀ : 0 ≤ g 0)
    (m : ℕ) (x : ℝ) :
    0 ≤ gridPrimitive g (stepWidth m) (stepCount m) x ∧
    gridPrimitive g (stepWidth m) (stepCount m) x ≤ ∫ t in Ioc 0 (max x 0), g t := by
  let X := max x 0
  have hX : 0 ≤ X := le_max_right _ _
  have harg (a : ℝ) (ha : 0 ≤ a) : max (x - a) 0 = max (X - a) 0 := by
    rcases le_total 0 x with h | h
    · simp [X, max_eq_left h]
    · rw [show X = 0 from max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
  have hEq : gridPrimitive g (stepWidth m) (stepCount m) x =
      gridPrimitive g (stepWidth m) (stepCount m) X := by
    unfold gridPrimitive
    rw [max_eq_left hX]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [harg _ (by have := stepWidth_pos m; positivity)]
  rw [hEq, ← integral_gridStep g (stepWidth_pos m) _ X hX]
  let μ := volume.restrict (Ioc 0 X)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hLoc : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) X := ae_restrict_mem measurableSet_Ioc
  have hBound : ∀ᵐ t ∂μ, 0 ≤ gridStep g (stepWidth m) (stepCount m) t ∧
      gridStep g (stepWidth m) (stepCount m) t ≤ g t := by
    filter_upwards [hLoc] with t ht
    have hd := stepWidth_pos m
    rw [gridStep_eq g hd ht.1.le]
    refine ⟨hg₀.trans (hg (by positivity)), hg ?_⟩
    exact (le_div_iff₀ hd).1 ((by exact_mod_cast min_le_right (stepCount m) ⌊t / stepWidth m⌋₊ :
      (↑(min (stepCount m) ⌊t / stepWidth m⌋₊) : ℝ) ≤ ⌊t / stepWidth m⌋₊).trans
        (Nat.floor_le (div_nonneg ht.1.le hd.le)))
  have hgi : Integrable g μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).1 hg.intervalIntegrable
  have hInt : Integrable (gridStep g (stepWidth m) (stepCount m)) μ :=
    hgi.mono_nonneg (measurable_gridStep _ _ _).aestronglyMeasurable
      (hBound.mono fun _ h => h.1) (hBound.mono fun _ h => h.2)
  exact ⟨integral_nonneg_of_ae (hBound.mono fun _ h => h.1),
    integral_mono_ae hInt hgi (hBound.mono fun _ h => h.2)⟩

private theorem tendsto_primitiveApprox {g : ℝ → ℝ} (hg : Monotone g) (hg₀ : 0 ≤ g 0)
    (x : ℝ) :
    Tendsto (fun m => gridPrimitive g (stepWidth m) (stepCount m) x) atTop
      (𝓝 (∫ t in Ioc 0 (max x 0), g t)) := by
  let X := max x 0
  have hX : 0 ≤ X := le_max_right _ _
  have hEq (m : ℕ) : gridPrimitive g (stepWidth m) (stepCount m) x =
      gridPrimitive g (stepWidth m) (stepCount m) X := by
    rcases le_total 0 x with h | h
    · rw [show X = x from max_eq_left h]
    · have hle (k : ℕ) : 0 ≤ ((k : ℝ) + 1) * stepWidth m := by
        have := stepWidth_pos m
        positivity
      rw [show X = 0 from max_eq_right h]
      unfold gridPrimitive
      rw [max_eq_right h, max_self, mul_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [max_eq_right (by linarith [hle k]), max_eq_right (by linarith [hle k])]
  simp_rw [hEq, ← integral_gridStep g (stepWidth_pos _) _ X hX]
  let μ := volume.restrict (Ioc 0 X)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hLoc : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) X := ae_restrict_mem measurableSet_Ioc
  change Tendsto (fun m => ∫ t, gridStep g (stepWidth m) (stepCount m) t ∂μ) atTop (𝓝 (∫ t, g t ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => g X)
  · exact Eventually.of_forall fun m => (measurable_gridStep _ _ _).aestronglyMeasurable
  · refine Eventually.of_forall fun m => hLoc.mono fun t ht => ?_
    have hd := stepWidth_pos m
    rw [gridStep_eq g hd ht.1.le, Real.norm_of_nonneg (hg₀.trans (hg (by positivity)))]
    apply hg
    exact ((le_div_iff₀ hd).1 ((by exact_mod_cast min_le_right (stepCount m) ⌊t / stepWidth m⌋₊ :
      (↑(min (stepCount m) ⌊t / stepWidth m⌋₊) : ℝ) ≤ ⌊t / stepWidth m⌋₊).trans
        (Nat.floor_le (div_nonneg ht.1.le hd.le)))).trans ht.2
  · exact integrable_const _
  · filter_upwards [hLoc, hg.countable_not_continuousAt.ae_notMem μ] with t ht hct
    have hc : ContinuousAt g t := by simpa using hct
    have hh := hc.tendsto.comp (tendsto_gridRank ht.1.le)
    simpa only [Function.comp_def, gridStep_eq g (stepWidth_pos _) ht.1.le] using hh

private def convexRightSlope (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Ioi x) x

private theorem monotone_convexRightSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    Monotone (convexRightSlope f) := by
  intro x y hxy
  exact hf.monotoneOn_rightDeriv (by simp) (by simp) hxy

private theorem integral_convexRightSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {a b : ℝ} (hab : a ≤ b) : (∫ x in a..b, convexRightSlope f x) = f b - f a := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    ((hf.continuousOn isOpen_univ).mono (subset_univ _))
    (fun x _ => hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
    (monotone_convexRightSlope hf).intervalIntegrable

private def upperDerivative (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  max (convexRightSlope f x - convexRightSlope f 0) 0

private def lowerDerivative (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  max (convexRightSlope f 0 - convexRightSlope f (-x)) 0

private theorem monotone_upperDerivative {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    Monotone (upperDerivative f) := fun _ _ h =>
  max_le_max (sub_le_sub_right (monotone_convexRightSlope hf h) _) le_rfl

private theorem monotone_lowerDerivative {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    Monotone (lowerDerivative f) := fun _ _ h =>
  max_le_max (sub_le_sub_left (monotone_convexRightSlope hf (neg_le_neg h)) _) le_rfl

private theorem convex_from_derivatives {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (x : ℝ) :
    f x = f 0 + convexRightSlope f 0 * x +
      (∫ t in Ioc 0 (max x 0), upperDerivative f t) +
      ∫ t in Ioc 0 (max (-x) 0), lowerDerivative f t := by
  let d := convexRightSlope f
  have hm := monotone_convexRightSlope hf
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), Ioc_self, setIntegral_empty, add_zero]
    have he : (∫ t in Ioc 0 x, upperDerivative f t) = ∫ t in Ioc 0 x, d t - d 0 := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact max_eq_left (sub_nonneg.mpr (hm ht.1.le))
    rw [he, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_sub hm.intervalIntegrable (continuous_const.intervalIntegrable _ _),
      integral_convexRightSlope hf hx, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), Ioc_self, setIntegral_empty, add_zero]
    have he : (∫ t in Ioc 0 (-x), lowerDerivative f t) = ∫ t in Ioc 0 (-x), d 0 - d (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact max_eq_left (sub_nonneg.mpr (hm (neg_nonpos.mpr ht.1.le)))
    have hneg : IntervalIntegrable (fun t => d (-t)) volume 0 (-x) :=
      (hm.comp_antitone (fun _ _ h => neg_le_neg h)).intervalIntegrable
    rw [he, ← intervalIntegral.integral_of_le (neg_nonneg.mpr hx),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hneg,
      intervalIntegral.integral_comp_neg, neg_neg, neg_zero, integral_convexRightSlope hf hx,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring

private theorem integral_gridPrimitive_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {v : ℝ → ℝ}
    (hμ : Integrable v μ) (hν : Integrable v ν)
    (hCalls : ∀ K : ℝ, (∫ x, max (v x - K) 0 ∂μ) ≤ ∫ x, max (v x - K) 0 ∂ν)
    {g : ℝ → ℝ} (hg : Monotone g) (hg₀ : 0 ≤ g 0)
    (m : ℕ) :
    (∫ x, gridPrimitive g (stepWidth m) (stepCount m) (v x) ∂μ) ≤
      ∫ x, gridPrimitive g (stepWidth m) (stepCount m) (v x) ∂ν := by
  let d := stepWidth m
  have hd := stepWidth_pos m
  let D (k : ℕ) := g (((k : ℝ) + 1) * d) - g ((k : ℝ) * d)
  have hD (k : ℕ) : 0 ≤ D k := sub_nonneg.mpr (hg (by dsimp [d]; nlinarith))
  have hint {η : Measure ℝ} [IsFiniteMeasure η] (hη : Integrable v η) (K : ℝ) :
      Integrable (fun x => max (v x - K) 0) η := (hη.sub (integrable_const K)).sup (integrable_const 0)
  have hid (x : ℝ) : max (v x - 0) 0 = max (v x) 0 := by rw [sub_zero]
  have hE {η : Measure ℝ} [IsFiniteMeasure η] (hη : Integrable v η) :
      (∫ x, gridPrimitive g d (stepCount m) (v x) ∂η) =
        g 0 * (∫ x, max (v x) 0 ∂η) +
        ∑ k ∈ Finset.range (stepCount m), D k * (∫ x, max (v x - ((k : ℝ) + 1) * d) 0 ∂η) := by
    unfold gridPrimitive
    have h₁ : Integrable (fun x => g 0 * max (v x) 0) η := (hη.sup (integrable_const 0)).const_mul _
    have h₂ (k : ℕ) : Integrable (fun x => D k * max (v x - ((k : ℝ) + 1) * d) 0) η :=
      (hint hη _).const_mul _
    rw [integral_add h₁ (integrable_finsetSum _ fun k _ => h₂ k),
      integral_finsetSum _ (fun k _ => h₂ k)]
    simp_rw [integral_const_mul]
  rw [hE hμ, hE hν]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by simpa only [hid] using hCalls 0) hg₀)
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hCalls _) (hD k))

private theorem integrable_gridPrimitive {μ : Measure ℝ} [IsFiniteMeasure μ] {v : ℝ → ℝ}
    (hv : Integrable v μ) (g : ℝ → ℝ) (m : ℕ) :
    Integrable (fun x => gridPrimitive g (stepWidth m) (stepCount m) (v x)) μ := by
  unfold gridPrimitive
  exact ((hv.sup (integrable_const 0)).const_mul _).add
    (integrable_finsetSum _ fun k _ =>
      (((hv.sub (integrable_const _)).sup (integrable_const 0))).const_mul _)

/-- Matching means and call comparisons suffice for every integrable finite
convex payoff. -/
theorem convexOrderLE_of_stopLoss_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    (hMean : (∫ x, x ∂μ) = ∫ x, x ∂ν)
    (hCalls : ∀ K, stopLoss μ K ≤ stopLoss ν K) :
    ConvexOrderLE μ ν := by
  intro f hf hfμ hfν
  let B (x : ℝ) := f 0 + convexRightSlope f 0 * x
  let P (m : ℕ) (x : ℝ) := gridPrimitive (upperDerivative f) (stepWidth m) (stepCount m) x
  let N (m : ℕ) (x : ℝ) := gridPrimitive (lowerDerivative f) (stepWidth m) (stepCount m) (-x)
  let F (m : ℕ) (x : ℝ) := B x + P m x + N m x
  have hplus : Monotone (upperDerivative f) := monotone_upperDerivative hf
  have hneg : Monotone (lowerDerivative f) := monotone_lowerDerivative hf
  have hp₀ : 0 ≤ upperDerivative f 0 := le_max_right _ _
  have hn₀ : 0 ≤ lowerDerivative f 0 := le_max_right _ _
  have hLower (m : ℕ) (x : ℝ) : B x ≤ F m x := by
    dsimp only [F, P, N]
    linarith [(primitiveApprox_bound hplus hp₀ m x).1,
      (primitiveApprox_bound hneg hn₀ m (-x)).1]
  have hUpper (m : ℕ) (x : ℝ) : F m x ≤ f x := by
    have hp := (primitiveApprox_bound hplus hp₀ m x).2
    have hn := (primitiveApprox_bound hneg hn₀ m (-x)).2
    rw [convex_from_derivatives hf x]
    exact add_le_add (add_le_add_right hp _) hn
  have hLim (x : ℝ) : Tendsto (fun m => F m x) atTop (𝓝 (f x)) := by
    have hp := tendsto_primitiveApprox hplus hp₀ x
    have hn := tendsto_primitiveApprox hneg hn₀ (-x)
    have hc : Tendsto (fun _ : ℕ => B x) atTop (𝓝 (B x)) := tendsto_const_nhds
    rw [convex_from_derivatives hf x]
    exact (hc.add hp).add hn
  have hAffine {η : Measure ℝ} [IsFiniteMeasure η] (hi : Integrable (fun x : ℝ => x) η) : Integrable B η :=
    (integrable_const _).add (hi.const_mul _)
  have hAffineMean : (∫ x, B x ∂μ) = ∫ x, B x ∂ν := by
    simp only [B]
    rw [integral_add (integrable_const _) (hμ.const_mul _),
      integral_add (integrable_const _) (hν.const_mul _),
      integral_const_mul, integral_const_mul, hMean]
    simp
  have hPuts (K : ℝ) :
      (∫ x, max (-x - K) 0 ∂μ) ≤ ∫ x, max (-x - K) 0 ∂ν := by
    have hEq (x : ℝ) : max (-x - K) 0 = max (x - (-K)) 0 - x - K := by
      by_cases h : 0 ≤ x + K
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    simp_rw [hEq]
    have hInt {η : Measure ℝ} [IsFiniteMeasure η] (hi : Integrable (fun x : ℝ => x) η) :
        Integrable (fun x => max (x - (-K)) 0) η :=
      (hi.sub (integrable_const (-K))).sup (integrable_const 0)
    have hL : Integrable (fun x : ℝ => max (x - (-K)) 0 - x) μ := (hInt hμ).sub hμ
    have hR : Integrable (fun x : ℝ => max (x - (-K)) 0 - x) ν := (hInt hν).sub hν
    rw [integral_sub hL (integrable_const K), integral_sub hR (integrable_const K),
      integral_sub (hInt hμ) hμ, integral_sub (hInt hν) hν,
      hMean]
    simpa [stopLoss] using sub_le_sub_right (sub_le_sub_right (hCalls (-K)) (∫ x, x ∂ν)) K
  have hPInt {η : Measure ℝ} [IsFiniteMeasure η] (hi : Integrable (fun x : ℝ => x) η) (m : ℕ) :
      Integrable (P m) η := integrable_gridPrimitive hi _ _
  have hNInt {η : Measure ℝ} [IsFiniteMeasure η] (hi : Integrable (fun x : ℝ => x) η) (m : ℕ) :
      Integrable (N m) η := integrable_gridPrimitive hi.neg _ _
  have hFInt {η : Measure ℝ} [IsFiniteMeasure η] (hi : Integrable (fun x : ℝ => x) η) (m : ℕ) :
      Integrable (F m) η := ((hAffine hi).add (hPInt hi m)).add (hNInt hi m)
  have hComp (m : ℕ) : (∫ x, F m x ∂μ) ≤ ∫ x, F m x ∂ν := by
    change (∫ x, B x + P m x + N m x ∂μ) ≤ ∫ x, B x + P m x + N m x ∂ν
    have hBP {η : Measure ℝ} [IsFiniteMeasure η] (hi : Integrable (fun x : ℝ => x) η) :
        Integrable (fun x => B x + P m x) η := (hAffine hi).add (hPInt hi m)
    rw [integral_add (hBP hμ) (hNInt hμ m),
      integral_add (hBP hν) (hNInt hν m),
      integral_add (hAffine hμ) (hPInt hμ m), integral_add (hAffine hν) (hPInt hν m), hAffineMean]
    have hp := integral_gridPrimitive_le hμ hν hCalls hplus hp₀ m
    have hn := integral_gridPrimitive_le hμ.neg hν.neg hPuts hneg hn₀ m
    exact add_le_add (add_le_add_right hp _) hn
  have hT {η : Measure ℝ} [IsFiniteMeasure η] (hi : Integrable (fun x : ℝ => x) η) (hfi : Integrable f η) :
      Tendsto (fun m => ∫ x, F m x ∂η) atTop (𝓝 (∫ x, f x ∂η)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |f x| + |B x|)
    · exact Eventually.of_forall fun m => (hFInt hi m).aestronglyMeasurable
    · refine Eventually.of_forall fun m => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hLower m x, neg_abs_le (B x), abs_nonneg (f x)],
        by linarith [hUpper m x, le_abs_self (f x), abs_nonneg (B x)]⟩
    · exact hfi.abs.add (hAffine hi).abs
    · exact Eventually.of_forall hLim
  exact le_of_tendsto_of_tendsto (hT hμ hfμ) (hT hν hfν) (Eventually.of_forall hComp)

end Basket
