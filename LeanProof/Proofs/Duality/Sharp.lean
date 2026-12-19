import LeanProof.Proofs.Duality.ContinuousDual

/-! Completion of the functional dual: approximation in marginal L¹ and
attainment using a common pointwise limit of normalised unit-slope functions. -/

noncomputable section
open scoped Classical
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

private theorem functional_approx {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    (hQi : ∀ i, Integrable (Q i) uniform01) (K v m : ℝ) (hv : v < m)
    (hm : ∀ ν : ProbabilityMeasure (RankCube n), uniformRanks ν →
      m ≤ rankPutPrice Q K ν) :
    ∃ (a : Family n) (d : ℝ), functionalFeasible K a d ∧ v ≤ functionalPutValue Q a d := by
  let ε := (m-v)/4
  let δ := ε / ((n : ℝ)+1)
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose R hR hRi using fun i => (hQi i).exists_boundedContinuous_integral_sub_le hδ
  have hdist : l1Distance Q (fun i => R i) ≤ ε := by
    calc
      _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => by
        simpa only [Real.norm_eq_abs] using hR i
      _ = (n : ℝ) * δ := by simp
      _ ≤ ε := by
        dsimp [δ]
        have hp : 0 < (n : ℝ)+1 := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hp]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hRmeas (i : Fin n) : Measurable (R i) := (R i).continuous.measurable
  obtain ⟨a, d, ha, hval⟩ := functional_approx_of_continuous R K (v+ε) (fun ν hν => by
    have h := abs_rankPutPrice_sub_le hν hQ hQi hRmeas hRi K
    rw [abs_le] at h
    dsimp [ε] at hdist ⊢
    linarith [hm ν hν, hdist, h.1])
  have h := abs_functionalPutValue_sub_le hQ hQi hRmeas hRi ha.1 d
  rw [abs_le] at h
  exact ⟨a, d, ha, by linarith [hdist]⟩

private theorem tendsto_unitSlope_integral {ι : Type*} {l : Filter ι}
    {a : ι → ℝ → ℝ} {b f : ℝ → ℝ} (ha : ∀ k, unitSlope (a k))
    (hb : unitSlope b) (h : ∀ x, Tendsto (fun k => a k x) l (𝓝 (b x)))
    (hf : Measurable f) (hfi : Integrable f uniform01) :
    Tendsto (fun k => ∫ u, a k (f u) ∂uniform01) l (𝓝 (∫ u, b (f u) ∂uniform01)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S (j : ℕ) := SimpleFunc.approxOn f hf (range f ∪ {0}) 0 (by simp) j
  have hS := tendsto_integral_norm_approxOn_sub hf hfi
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hS (ε/4) (by positivity)).exists
  let R := S j
  have hRi : Integrable R uniform01 := SimpleFunc.integrable_approxOn_range hf hfi j
  have herror : (∫ u, |R u - f u| ∂uniform01) ≤ ε/4 := by
    simpa only [S, R, Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg
      (integral_nonneg fun _ => abs_nonneg _)] using hj.le
  have error {g : ℝ → ℝ} (hg : unitSlope g) :
      |(∫ u, g (f u) ∂uniform01)-(∫ u, g (R u) ∂uniform01)| ≤ ε/4 := by
    rw [← integral_sub (unitSlope_integrable hg hf hfi)
      (unitSlope_integrable hg R.measurable hRi)]
    refine abs_integral_le_integral_abs.trans (le_trans ?_ herror)
    apply integral_mono
    · exact ((unitSlope_integrable hg hf hfi).sub (unitSlope_integrable hg R.measurable hRi)).abs
    · exact (hRi.sub hfi).abs
    · intro u
      change |g (f u) - g (R u)| ≤ |R u - f u|
      rw [abs_sub_comm (R u) (f u)]
      exact unitSlope_abs hg _ _
  have sumFormula {g : ℝ → ℝ} (hg : unitSlope g) :
      (∫ u, g (R u) ∂uniform01) =
        ∑ x ∈ R.range, (uniform01.real (R ⁻¹' {x})) * g x := by
    have hi : Integrable (R.map g) uniform01 :=
      unitSlope_integrable (a := g) (f := fun u => R u) hg R.measurable hRi
    change (∫ u, (R.map g) u ∂uniform01) = _
    rw [← (R.map g).integral_eq_integral hi]
    simpa [smul_eq_mul] using R.map_integral g hRi hg.1
  have ht : Tendsto (fun k => ∫ u, a k (R u) ∂uniform01) l
      (𝓝 (∫ u, b (R u) ∂uniform01)) := by
    have hEq (k : ι) := sumFormula (ha k)
    simp_rw [hEq, sumFormula hb]
    exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul (h x)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with k hk
  have hk1 := error (ha k)
  have hk2 := error hb
  rw [Real.dist_eq] at hk ⊢
  rw [abs_lt] at hk ⊢
  rw [abs_le] at hk1 hk2
  constructor <;> linarith

private theorem functional_approx_attains {Q : Family n} (hQ : ∀ i, Measurable (Q i))
    (hQi : ∀ i, Integrable (Q i) uniform01) (hn : 0 < n) (K m : ℝ) (hm0 : 0 ≤ m)
    (happrox : ∀ v < m, ∃ (a : Family n) (d : ℝ), functionalFeasible K a d ∧
      v ≤ functionalPutValue Q a d)
    (hupper : ∀ (a : Family n) d, functionalFeasible K a d → functionalPutValue Q a d ≤ m) :
    ∃ (a : Family n) (d : ℝ), functionalFeasible K a d ∧ functionalPutValue Q a d = m := by
  let v (k : ℕ) := m - 1 / ((k : ℝ)+1)
  have hv (k : ℕ) : v k < m := by dsimp [v]; exact sub_lt_self _ (by positivity)
  choose a d hadm hval using fun k => happrox (v k) (hv k)
  let C := ∑ i, ∫ u, |Q i u| ∂uniform01
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hdlo (k : ℕ) : -C-1 ≤ d k := by
    have h (i : Fin n) : -(∫ u, |Q i u| ∂uniform01) ≤ ∫ u, a k i (Q i u) ∂uniform01 := by
      rw [← integral_neg]
      refine integral_mono (hQi i).abs.neg (unitSlope_integrable ((hadm k).1 i) (hQ i) (hQi i)) ?_
      intro u
      exact (abs_le.mp (unitSlope_bound ((hadm k).1 i) (Q i u))).1
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    rw [Finset.sum_neg_distrib] at hs
    have hfrac : 1 / ((k : ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have hk := hval k
    unfold v functionalPutValue at hk
    change -C ≤ ∑ i, ∫ u, a k i (Q i u) ∂uniform01 at hs
    linarith
  have hdhi (k : ℕ) : d k ≤ |K| := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let x : Vec n := fun _ => K/(n : ℝ)
    have hx : total x = K := by simp [total, x, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']
    calc
      _ ≤ ∑ i, a k i (x i) := (hadm k).2 x hx
      _ ≤ ∑ i, |x i| := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (unitSlope_bound ((hadm k).1 i) (x i))
      _ = |K| := by simp [x, abs_div, abs_of_pos hn', nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let proj (i : Fin n) (x : ℝ) (k : ℕ) : Icc (-|x|) |x| :=
    ⟨a k i x, abs_le.mp (unitSlope_bound ((hadm k).1 i) x)⟩
  let b (i : Fin n) (x : ℝ) : ℝ := ((l.map (proj i x)).lim : Icc (-|x|) |x|).val
  have hlim (i : Fin n) (x : ℝ) :
      Tendsto (fun k => a k i x) (l : Filter ℕ) (𝓝 (b i x)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((l.map (proj i x)).le_nhds_lim)
  let dp (k : ℕ) : Icc (-C-1) |K| := ⟨d k, hdlo k, hdhi k⟩
  let c : ℝ := ((l.map dp).lim : Icc (-C-1) |K|).val
  have hclim : Tendsto d (l : Filter ℕ) (𝓝 c) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((l.map dp).le_nhds_lim)
  have hb (i : Fin n) : unitSlope (b i) := by
    refine ⟨?_, ?_, ?_⟩
    · have hz : (fun k => a k i 0) = fun _ : ℕ => (0 : ℝ) := funext fun k => ((hadm k).1 i).1
      have hi := hlim i 0
      rw [hz] at hi
      exact tendsto_nhds_unique hi tendsto_const_nhds
    · intro x y hxy
      exact le_of_tendsto_of_tendsto (hlim i x) (hlim i y)
        (Eventually.of_forall fun k => ((hadm k).1 i).2.1 hxy)
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      exact le_of_tendsto_of_tendsto ((hlim i x).sub (hlim i y)).abs tendsto_const_nhds
        (Eventually.of_forall fun k => unitSlope_abs ((hadm k).1 i) x y)
  have hfeas : functionalFeasible K b c := ⟨hb, fun x hx =>
    le_of_tendsto_of_tendsto hclim (tendsto_finsetSum _ fun i _ => hlim i (x i))
      (Eventually.of_forall fun k => (hadm k).2 x hx)⟩
  have hint (i : Fin n) := tendsto_unitSlope_integral (fun k => (hadm k).1 i)
    (hb i) (hlim i) (hQ i) (hQi i)
  have hvalLim : Tendsto (fun k => functionalPutValue Q (a k) (d k)) (l : Filter ℕ)
      (𝓝 (functionalPutValue Q b c)) :=
    hclim.sub (tendsto_finsetSum _ fun i _ => hint i)
  have hvlim : Tendsto v (l : Filter ℕ) (𝓝 m) := by
    have hzero : Tendsto (fun k : ℕ => (((k : ℝ)+1)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa [v, one_div] using (tendsto_const_nhds.sub hzero).mono_left hl
  exact ⟨b, c, hfeas, le_antisymm (hupper _ _ hfeas)
    (le_of_tendsto_of_tendsto hvlim hvalLim (Eventually.of_forall hval))⟩

/-- Exact functional maximisation for arbitrary integrable rank marginals.
There is a minimising joint law and a maximising family of one-dimensional
functions for each strike. -/
theorem functional_sharp (hn : 0 < n) {Q : Family n} (hQ : rankInput Q) (K : ℝ) :
    ∃ law : Measure (Vec n), couples Q law ∧
      ∃ (a : Family n) (d : ℝ), functionalFeasible K a d ∧
        call law K = functionalCallValue Q K a d ∧
        (∀ other, couples Q other → call law K ≤ call other K) ∧
        (∀ (b : Family n) c, functionalFeasible K b c →
          functionalCallValue Q K b c ≤ functionalCallValue Q K a d) := by
  obtain ⟨ν, hν, hmin⟩ := exists_min_rankPutPrice (fun i => (hQ i).1)
    (fun i => (hQ i).2.2) K
  let law := holdingsLaw Q ν
  have hl := couples_holdingsLaw (fun i => (hQ i).1) hν
  let m := rankPutPrice Q K ν
  have hm : put law K = m := put_holdingsLaw (fun i => (hQ i).1) ν K
  have hm0 : 0 ≤ m := integral_nonneg fun _ => le_max_right _ _
  have hupper (a : Family n) (d : ℝ) (ha : functionalFeasible K a d) :
      functionalPutValue Q a d ≤ m := by
    have h := functionalCallValue_le_call hn hQ hl ha
    rw [← hm, put_call_parity hQ hl]
    unfold functionalCallValue at h
    linarith
  obtain ⟨a, d, ha, he⟩ := functional_approx_attains (fun i => (hQ i).1)
    (fun i => (hQ i).2.2) hn K m hm0
    (fun v hv => functional_approx (fun i => (hQ i).1) (fun i => (hQ i).2.2) K v m hv hmin)
    hupper
  have heq : call law K = functionalCallValue Q K a d := by
    rw [functionalCallValue, he, ← hm, put_call_parity hQ hl]
    ring
  exact ⟨law, hl, a, d, ha, heq, fun other ho => heq.trans_le
    (functionalCallValue_le_call hn hQ ho ha), fun b c hb => by
      unfold functionalCallValue
      linarith [hupper b c hb, he]⟩

/-- The primal minimum and the functional maximum coincide and are attained. -/
theorem functional_extrema (hn : 0 < n) {Q : Family n} (hQ : rankInput Q) (K : ℝ) :
    ∃ law ∈ jointLaws Q, ∃ (a : Family n) (d : ℝ), functionalFeasible K a d ∧
      sInf (callValues Q K) = sSup (functionalValues Q K) ∧
      IsLeast (callValues Q K) (call law K) ∧
      IsGreatest (functionalValues Q K) (functionalCallValue Q K a d) := by
  obtain ⟨law, hl, a, d, ha, he, hmin, hmax⟩ := functional_sharp hn hQ K
  have least : IsLeast (callValues Q K) (call law K) := by
    refine ⟨⟨law, hl, rfl⟩, ?_⟩
    rintro _ ⟨other, ho, rfl⟩
    exact hmin other ho
  have greatest : IsGreatest (functionalValues Q K) (functionalCallValue Q K a d) := by
    refine ⟨⟨a, d, ha, rfl⟩, ?_⟩
    rintro _ ⟨b, c, hb, rfl⟩
    exact hmax b c hb
  exact ⟨law, hl, a, d, ha, least.csInf_eq.trans (he.trans greatest.csSup_eq.symm),
    least, greatest⟩

end Basket
