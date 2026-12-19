import LeanProof.Proofs.Duality.CompactRanks

/-! Separation proof of approximate functional duality for continuous bounded
rank functions. Compactness reduces the marginal restrictions to finitely many
continuous tests before applying geometric Hahn–Banach. -/

noncomputable section
open scoped Classical
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal BoundedContinuousFunction

namespace Basket

variable {n : ℕ}

private abbrev RankTest (n : ℕ) := Fin n × (ℝ →ᵇ ℝ)

private def testMap (t : RankTest n) : C(RankCube n, ℝ) :=
  ⟨fun x => t.2 (rankCoord t.1 x), t.2.continuous.comp (continuous_rankCoord t.1)⟩

private def testMean (t : RankTest n) : ℝ := ∫ u, t.2 u ∂uniform01

private def testIntegral (t : RankTest n) (ν : ProbabilityMeasure (RankCube n)) : ℝ :=
  ∫ x, testMap t x ∂(ν : Measure (RankCube n))

private theorem continuous_testIntegral (t : RankTest n) : Continuous (testIntegral t) :=
  ProbabilityMeasure.continuous_integral_continuousMap (testMap t)

private theorem uniformRanks_iff_tests (ν : ProbabilityMeasure (RankCube n)) :
    uniformRanks ν ↔ ∀ t : RankTest n, testIntegral t ν = testMean t := by
  constructor
  · intro h t
    change (∫ x, t.2 (rankCoord t.1 x) ∂(ν : Measure (RankCube n))) =
      ∫ u, t.2 u ∂uniform01
    rw [← integral_map (continuous_rankCoord t.1).measurable.aemeasurable
      t.2.continuous.measurable.aestronglyMeasurable, h t.1]
  · intro h i
    have : IsProbabilityMeasure ((ν : Measure (RankCube n)).map (rankCoord i)) :=
      (Measure.isProbabilityMeasure_map_iff (continuous_rankCoord i).measurable.aemeasurable).2 inferInstance
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map (continuous_rankCoord i).measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
    exact h (i, f)

private def continuousPut (R : Fin n → (ℝ →ᵇ ℝ)) (K : ℝ) : C(RankCube n, ℝ) :=
  ⟨fun u => max (K - total (rankHoldings (fun i => R i) u)) 0, by
    apply Continuous.max _ continuous_const
    exact continuous_const.sub (continuous_total.comp
      (continuous_pi fun i => (R i).continuous.comp (continuous_rankCoord i)))⟩

private abbrev Moments {n : ℕ} (s : Finset (RankTest n)) := (↥s → ℝ) × ℝ

private def momentMap (s : Finset (RankTest n)) (cost : C(RankCube n, ℝ))
    (ν : ProbabilityMeasure (RankCube n)) : Moments s :=
  (fun t => testIntegral t.val ν, ∫ u, cost u ∂(ν : Measure (RankCube n)))

private theorem continuous_momentMap (s : Finset (RankTest n)) (cost : C(RankCube n, ℝ)) :
    Continuous (momentMap s cost) :=
  (continuous_pi fun (t : ↥s) => continuous_testIntegral t.val).prodMk
    (ProbabilityMeasure.continuous_integral_continuousMap cost)

private theorem convex_range_momentMap (s : Finset (RankTest n)) (cost : C(RankCube n, ℝ)) :
    Convex ℝ (range (momentMap s cost)) := by
  rintro _ ⟨ν, rfl⟩ _ ⟨ω, rfl⟩ a b ha hb hab
  let μ : Measure (RankCube n) :=
    ENNReal.ofReal a • (ν : Measure (RankCube n)) + ENNReal.ofReal b • (ω : Measure (RankCube n))
  have hμ : IsProbabilityMeasure μ := by
    constructor
    rw [show μ univ = ENNReal.ofReal a + ENNReal.ofReal b by simp [μ],
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  let m : ProbabilityMeasure (RankCube n) := ⟨μ, hμ⟩
  have mix (f : C(RankCube n, ℝ)) :
      (∫ u, f u ∂μ) = a * (∫ u, f u ∂(ν : Measure (RankCube n))) +
        b * (∫ u, f u ∂(ω : Measure (RankCube n))) := by
    have hiν : Integrable f (ν : Measure (RankCube n)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiω : Integrable f (ω : Measure (RankCube n)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold μ
    rw [integral_add_measure (hiν.smul_measure ENNReal.ofReal_ne_top)
      (hiω.smul_measure ENNReal.ofReal_ne_top)]
    simp [ha, hb, smul_eq_mul]
  refine ⟨m, Prod.ext ?_ ?_⟩
  · funext t
    exact mix (testMap t.val)
  · exact mix cost

private def testAtom {s : Finset (RankTest n)} (t : ↥s) : Moments s :=
  (Pi.single t 1, 0)

private theorem linear_moments {s : Finset (RankTest n)}
    (L : Moments s →L[ℝ] ℝ) (z : ↥s → ℝ) (v : ℝ) :
    L (z, v) = (∑ t, z t * L (testAtom t)) + v * L (0, 1) := by
  classical
  have he : (z, v) = (∑ t, z t • testAtom t) + v • ((0, 1) : Moments s) := by
    apply Prod.ext
    · funext j
      simp [testAtom, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [testAtom, Prod.snd_sum]
  conv_lhs => rw [he]
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Finite-coordinate hedge functions for a continuous cost on the compact rank cube.
The approximation is to the *value* of the minimum; the marginal tests removed by
compactness do not appear as assumptions. -/
private theorem exists_continuous_hedge (cost : C(RankCube n, ℝ)) (v : ℝ)
    (hv : ∀ ν : ProbabilityMeasure (RankCube n), uniformRanks ν →
      v < ∫ u, cost u ∂(ν : Measure (RankCube n))) :
    ∃ (f : Fin n → (ℝ →ᵇ ℝ)) (b : ℝ),
      (∀ u : RankCube n, b + ∑ i, f i (rankCoord i u) ≤ cost u) ∧
      b + (∑ i, ∫ u, f i u ∂uniform01) = v := by
  classical
  let low := {ν : ProbabilityMeasure (RankCube n) |
    (∫ u, cost u ∂(ν : Measure (RankCube n))) ≤ v}
  have hlow : IsCompact low :=
    (isClosed_le (ProbabilityMeasure.continuous_integral_continuousMap cost) continuous_const).isCompact
  let U (t : RankTest n) := {ν : ProbabilityMeasure (RankCube n) |
    testIntegral t ν ≠ testMean t}
  have hU (t : RankTest n) : IsOpen (U t) :=
    (isClosed_eq (continuous_testIntegral t) continuous_const).isOpen_compl
  have hcover : low ⊆ ⋃ t, U t := by
    intro ν hν
    have hbad : ¬ uniformRanks ν := fun h => not_lt_of_ge hν (hv ν h)
    rw [uniformRanks_iff_tests] at hbad
    push Not at hbad
    obtain ⟨t, ht⟩ := hbad
    exact mem_iUnion.mpr ⟨t, ht⟩
  obtain ⟨s, hs⟩ := hlow.elim_finite_subcover U hU hcover
  let m : ↥s → ℝ := fun t => testMean t.val
  let S := range (momentMap s cost)
  have hclosed : IsClosed S := by
    simpa [S, image_univ] using (isCompact_univ.image (continuous_momentMap s cost)).isClosed
  -- The point with correct marginal tests and a cost below every feasible cost
  -- is outside the image of the probability measures.
  have hout : (m, v) ∉ S := by
    rintro ⟨ν, hν⟩
    have hl : ν ∈ low := (congrArg Prod.snd hν).le
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hs hl)
    obtain ⟨hts, htne⟩ := mem_iUnion.mp ht
    exact htne (congrFun (congrArg Prod.fst hν) ⟨t, hts⟩)
  obtain ⟨L, c, hc, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_range_momentMap s cost) hclosed hout
  let e := L (0, (1 : ℝ))
  let coeff (t : ↥s) := L (testAtom t)
  obtain ⟨ν, hν⟩ := uniformRanks_nonempty n
  have hm : (momentMap s cost ν).1 = m :=
    funext fun t => (uniformRanks_iff_tests ν).mp hν t.val
  have hcost := hv ν hν
  have hL : L (m, v) < L (m, ∫ u, cost u ∂(ν : Measure (RankCube n))) := by
    have h := hc.trans (hsep _ (mem_range_self ν))
    rwa [show momentMap s cost ν = (m, ∫ u, cost u ∂(ν : Measure (RankCube n))) from
      Prod.ext hm rfl] at h
  have he : 0 < e := by
    rw [linear_moments L m v, linear_moments L m (∫ u, cost u ∂(ν : Measure (RankCube n)))] at hL
    change (∑ t, m t * coeff t) + v * e <
      (∑ t, m t * coeff t) + (∫ u, cost u ∂(ν : Measure (RankCube n))) * e at hL
    by_contra! h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hcost.le) h]
  let f (i : Fin n) : ℝ →ᵇ ℝ :=
    (-1 / e) • ∑ t : ↥s, if t.val.1 = i then coeff t • t.val.2 else 0
  let b := L (m, v) / e
  have hf (i : Fin n) (u : ℝ) :
      f i u = (-1 / e) * ∑ t : ↥s, if t.val.1 = i then coeff t * t.val.2 u else 0 := by
    simp only [f, smul_apply, sum_apply, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp [smul_apply, smul_eq_mul]
  have hsum (u : RankCube n) :
      ∑ i, f i (rankCoord i u) =
        (-1 / e) * ∑ t : ↥s, coeff t * testMap t.val u := by
    simp_rw [hf, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single t.val.1]
    · simp [testMap]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hmean_i (i : Fin n) :
      (∫ u, f i u ∂uniform01) =
        (-1 / e) * ∑ t : ↥s, if t.val.1 = i then coeff t * m t else 0 := by
    simp_rw [hf, integral_const_mul]
    rw [integral_finsetSum _ (fun t _ => by
      by_cases ht : t.val.1 = i
      · simp only [ht, ite_true]
        exact (t.val.2.integrable uniform01).const_mul _
      · simp [ht])]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.val.1 = i
    · simp [ht, m, testMean, integral_const_mul]
    · simp [ht]
  have hmean :
      ∑ i, ∫ u, f i u ∂uniform01 = (-1 / e) * ∑ t : ↥s, coeff t * m t := by
    simp_rw [hmean_i, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single t.val.1]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

  refine ⟨f, b, ?_, ?_⟩
  · intro u
    let δ : ProbabilityMeasure (RankCube n) := ⟨Measure.dirac u, inferInstance⟩
    have h := hc.trans (hsep _ (mem_range_self δ))
    have hδ : momentMap s cost δ = (fun t => testMap t.val u, cost u) := by
      apply Prod.ext
      · funext t
        simp [momentMap, testIntegral, δ]
      · simp [momentMap, δ]
    rw [hδ, linear_moments L (fun t => testMap t.val u) (cost u)] at h
    have hb : b * e = L (m, v) := by dsimp [b]; field_simp [he.ne']
    rw [hsum]
    apply (mul_le_mul_iff_left₀ he).mp
    calc
      (b + (-1 / e) * ∑ t : ↥s, coeff t * testMap t.val u) * e =
          L (m, v) - ∑ t : ↥s, coeff t * testMap t.val u := by
        rw [add_mul, hb]
        field_simp [he.ne']
        <;> ring
      _ ≤ cost u * e := by
        change L (m, v) < (∑ t, testMap t.val u * coeff t) + cost u * e at h
        have heq : (∑ t : ↥s, testMap t.val u * coeff t) =
            ∑ t : ↥s, coeff t * testMap t.val u := by
          apply Finset.sum_congr rfl
          intro t _
          ring
        rw [heq] at h
        linarith
  · rw [hmean]
    dsimp [b]
    rw [linear_moments L m v]
    have heq : (∑ t : ↥s, m t * L (testAtom t)) = ∑ t : ↥s, coeff t * m t := by
      apply Finset.sum_congr rfl
      intro t _
      unfold coeff
      ring
    rw [heq]
    change ((∑ t : ↥s, coeff t * m t) + v * e) / e +
      (-1 / e) * ∑ t : ↥s, coeff t * m t = v
    field_simp [he.ne']
    <;> ring

end Basket

namespace Basket

/-- The all-real extension of a rank hedge by a nonincreasing unit-slope function. -/
private def hedgeExtension (R f : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  sSup ((fun u => f u - max (x - R u) 0) '' Icc (0 : ℝ) 1)

private theorem hedgeExtension_attains (R f : ℝ →ᵇ ℝ) (x : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) 1, hedgeExtension R f x = f u - max (x - R u) 0 ∧
      ∀ v ∈ Icc (0 : ℝ) 1, f v - max (x - R v) 0 ≤ hedgeExtension R f x := by
  let g : ℝ → ℝ := fun u => f u - max (x - R u) 0
  have hc : Continuous g := f.continuous.sub
    ((continuous_const.sub R.continuous).max continuous_const)
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hc.continuousOn
  have hGreatest : IsGreatest (g '' Icc (0 : ℝ) 1) (g u) :=
    ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩
  have he : hedgeExtension R f x = g u := hGreatest.csSup_eq
  exact ⟨u, hu, he, fun v hv => (hmax hv).trans_eq he.symm⟩

private theorem hedgeExtension_monotone (R f : ℝ →ᵇ ℝ) :
    Antitone (hedgeExtension R f) := by
  intro x y hxy
  obtain ⟨u, hu, he, -⟩ := hedgeExtension_attains R f y
  obtain ⟨_, _, _, hx⟩ := hedgeExtension_attains R f x
  rw [he]
  exact (sub_le_sub_left (max_le_max (sub_le_sub_right hxy _) le_rfl) _).trans (hx u hu)

private theorem hedgeExtension_lipschitz (R f : ℝ →ᵇ ℝ) :
    LipschitzWith 1 (hedgeExtension R f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨u, hu, he, hx⟩ := hedgeExtension_attains R f x
  obtain ⟨v, hv, hf, hy⟩ := hedgeExtension_attains R f y
  have h₁ := abs_max_sub_max_le_abs (x - R u) (y - R u) 0
  have h₂ := abs_max_sub_max_le_abs (y - R v) (x - R v) 0
  rw [sub_sub_sub_cancel_right] at h₁ h₂
  have hleft : hedgeExtension R f x - hedgeExtension R f y ≤ |x-y| := by
    have hh := hy u hu
    rw [he]
    rw [abs_le] at h₁
    linarith
  have hright : hedgeExtension R f y - hedgeExtension R f x ≤ |x-y| := by
    have hh := hx v hv
    rw [hf]
    rw [abs_le, abs_sub_comm y x] at h₂
    linarith
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  exact ⟨by linarith, hleft⟩

/-- Approximate the sharp put value for bounded continuous rank inputs by
normalised monotone unit-slope functions. -/
theorem functional_approx_of_continuous {n : ℕ} (R : Fin n → (ℝ →ᵇ ℝ)) (K v : ℝ)
    (hv : ∀ ν : ProbabilityMeasure (RankCube n), uniformRanks ν →
      v < rankPutPrice (fun i => R i) K ν) :
    ∃ (a : Family n) (d : ℝ), functionalFeasible K a d ∧
      v ≤ functionalPutValue (fun i => R i) a d := by
  obtain ⟨f, b, hf, hb⟩ := exists_continuous_hedge (continuousPut R K) v hv
  let g (i : Fin n) := hedgeExtension (R i) (f i)
  let a : Family n := fun i x => g i 0 - g i x
  let d := b + ∑ i, g i 0
  have ha (i : Fin n) : unitSlope (a i) := by
    refine ⟨by simp [a], fun x y hxy => sub_le_sub_left (hedgeExtension_monotone _ _ hxy) _, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (hedgeExtension_lipschitz (R i) (f i)).dist_le_mul x y
    change dist (g i 0 - g i x) (g i 0 - g i y) ≤ (1 : ℝ) * dist x y
    rw [Real.dist_eq, show g i 0 - g i x - (g i 0 - g i y) = g i y - g i x by ring, abs_sub_comm]
    simpa [Real.dist_eq] using h
  have hpoint (x : Vec n) : b + ∑ i, g i (x i) ≤ max (K - total x) 0 := by
    choose u hu he _ using fun i => hedgeExtension_attains (R i) (f i) (x i)
    let y : RankCube n := fun i => ⟨u i, hu i⟩
    have h := hf y
    change b + (∑ i, f i (u i)) ≤ max (K - ∑ i, R i (u i)) 0 at h
    have ht : K - (∑ i, R i (u i)) ≤
        max (K - ∑ i, x i) 0 + ∑ i, max (x i - R i (u i)) 0 := by
      have h₁ := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
        le_max_left (x i - R i (u i)) 0)
      rw [Finset.sum_sub_distrib] at h₁
      linarith [le_max_left (K - ∑ i, x i) 0]
    have ht' := max_le ht (add_nonneg (le_max_right _ _)
      (Finset.sum_nonneg fun i _ => le_max_right _ _))
    simp only [g, he, Finset.sum_sub_distrib]
    unfold total
    linarith
  have hadm : functionalFeasible K a d := by
    refine ⟨ha, fun x hx => ?_⟩
    have h := hpoint x
    rw [hx, sub_self, max_self] at h
    simp only [a, d, Finset.sum_sub_distrib]
    linarith
  refine ⟨a, d, hadm, ?_⟩
  have hi (i : Fin n) :
      (∫ u, a i (R i u) ∂uniform01) ≤ g i 0 - ∫ u, f i u ∂uniform01 := by
    have hmono : ∀ᵐ u ∂uniform01, a i (R i u) ≤ g i 0 - f i u := by
      filter_upwards [ae_rank_mem] with u hu
      obtain ⟨_, _, _, h⟩ := hedgeExtension_attains (R i) (f i) (R i u)
      have h' := h u (Ioo_subset_Icc_self hu)
      simp only [sub_self, max_self, sub_zero] at h'
      exact sub_le_sub_left h' _
    have h := integral_mono_ae (unitSlope_integrable (ha i) (R i).continuous.measurable
      ((R i).integrable uniform01)) ((integrable_const _).sub ((f i).integrable uniform01)) hmono
    change (∫ u, a i (R i u) ∂uniform01) ≤
      ∫ u, g i 0 - f i u ∂uniform01 at h
    rw [integral_sub (integrable_const _) ((f i).integrable uniform01)] at h
    simpa using h
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.sum_sub_distrib] at hsum
  unfold functionalPutValue d
  linarith

end Basket
