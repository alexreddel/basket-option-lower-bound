import LeanProof.Proofs.Gaussian.NormalDistribution
import LeanProof.Proofs.Ranks.RankLaws

/-! Smooth one-sided averages of truncated score transforms. -/

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Interval

namespace Basket

/-- Regularity required by the critical-cut construction. -/
def smoothScore (G : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 G ∧ (∀ z, 0 < deriv G z) ∧ StrictConvexOn ℝ univ G ∧
    BddBelow (range G) ∧ Tendsto G atTop atTop

private def width (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹

private theorem width_pos (m : ℕ) : 0 < width m := by
  unfold width
  positivity

private theorem width_le_one (m : ℕ) : width m ≤ 1 := by
  unfold width
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])

private theorem tendsto_width : Tendsto width atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private def truncateScore (G : ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  max (G z) (-((m : ℝ) + 1))

private theorem continuous_truncateScore {G : ℝ → ℝ} (hc : Continuous G) (m : ℕ) :
    Continuous (truncateScore G m) := hc.max continuous_const

private theorem monotone_truncateScore {G : ℝ → ℝ} (hm : Monotone G) (m : ℕ) :
    Monotone (truncateScore G m) :=
  fun _ _ h => max_le_max (hm h) le_rfl

private theorem convexOn_truncateScore {G : ℝ → ℝ} (h : ConvexOn ℝ univ G) (m : ℕ) :
    ConvexOn ℝ univ (truncateScore G m) :=
  h.sup (convexOn_const _ convex_univ)

private def scoreAverage (G : ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  (∫ u in 0..width m, truncateScore G m (z - u)) / width m

def smoothedScore (G : ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  scoreAverage G m z + width m * Real.exp z

private theorem scoreAverage_lower {G : ℝ → ℝ} (hc : Continuous G) {m : ℕ} {z c : ℝ}
    (h : ∀ u ∈ Icc 0 (width m), c ≤ truncateScore G m (z - u)) :
    c ≤ scoreAverage G m z := by
  unfold scoreAverage
  rw [le_div_iff₀ (width_pos m)]
  have he := intervalIntegral.integral_mono_on (μ := volume) (width_pos m).le
    (continuous_const.intervalIntegrable _ _)
    ((continuous_truncateScore hc m).comp (continuous_const.sub continuous_id)
      |>.intervalIntegrable _ _) h
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using he

private theorem scoreAverage_upper {G : ℝ → ℝ} (hc : Continuous G) {m : ℕ} {z c : ℝ}
    (h : ∀ u ∈ Icc 0 (width m), truncateScore G m (z - u) ≤ c) :
    scoreAverage G m z ≤ c := by
  unfold scoreAverage
  rw [div_le_iff₀ (width_pos m)]
  have he := intervalIntegral.integral_mono_on (μ := volume) (width_pos m).le
    ((continuous_truncateScore hc m).comp (continuous_const.sub continuous_id)
      |>.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) h
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using he

private theorem hasDerivAt_scoreAverage {G : ℝ → ℝ} (hc : Continuous G) (m : ℕ) (z : ℝ) :
    HasDerivAt (scoreAverage G m)
      ((truncateScore G m z - truncateScore G m (z - width m)) / width m) z := by
  let g := truncateScore G m
  have hg := continuous_truncateScore hc m
  have hp (y : ℝ) : HasDerivAt (fun x => ∫ u in 0..x, g u) (g y) y :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable 0 y)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).hasDerivAt
  have hs := (hp (z - width m)).comp z ((hasDerivAt_id z).sub_const (width m))
  have h := ((hp z).sub hs).div_const (width m)
  simp only [mul_one] at h
  convert h using 1
  funext x
  unfold scoreAverage
  rw [intervalIntegral.integral_comp_sub_left _ (d := x), sub_zero]
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 (x - width m)) (hg.intervalIntegrable (x - width m) x)
  congr 1
  simp only [Pi.sub_apply, Function.comp_apply, id_eq]
  linarith

private theorem convexOn_scoreAverage {G : ℝ → ℝ} (hc : Continuous G)
    (hG : ConvexOn ℝ univ G) (m : ℕ) : ConvexOn ℝ univ (scoreAverage G m) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hg := continuous_truncateScore hc m
  simp only [scoreAverage, smul_eq_mul]
  apply (div_le_iff₀ (width_pos m)).2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (width_pos m).le
    (f := fun u => truncateScore G m (a * x + b * y - u))
    (g := fun u => a * truncateScore G m (x - u) + b * truncateScore G m (y - u))
    (by exact (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    (by
      exact ((continuous_const.mul (hg.comp (continuous_const.sub continuous_id))).add
        (continuous_const.mul (hg.comp (continuous_const.sub continuous_id)))).intervalIntegrable _ _)
    (fun u _ => by
      have h := (convexOn_truncateScore hG m).2 (mem_univ (x - u)) (mem_univ (y - u))
        ha hb hab
      simp only [smul_eq_mul] at h
      have he : a * x + b * y - u = a * (x - u) + b * (y - u) := by
        linear_combination u * hab
      rwa [he])
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  · convert hmono using 1
    field_simp [(width_pos m).ne']
  · exact ((hg.comp (continuous_const.sub continuous_id)).const_mul _).intervalIntegrable _ _
  · exact ((hg.comp (continuous_const.sub continuous_id)).const_mul _).intervalIntegrable _ _

theorem smoothScore_smoothedScore {G : ℝ → ℝ} (hG : ConvexOn ℝ univ G)
    (hm : Monotone G) (m : ℕ) : smoothScore (smoothedScore G m) := by
  have hc : Continuous G := continuousOn_univ.mp (hG.continuousOn isOpen_univ)
  have hD (z : ℝ) : HasDerivAt (smoothedScore G m)
      ((truncateScore G m z - truncateScore G m (z - width m)) / width m +
        width m * Real.exp z) z :=
    (hasDerivAt_scoreAverage hc m z).add ((Real.hasDerivAt_exp z).const_mul _)
  have hderiv := fun z => (hD z).deriv
  have hg := continuous_truncateScore hc m
  have hlow : ∀ z, -((m : ℝ) + 1) ≤ scoreAverage G m z :=
    fun z => scoreAverage_lower hc fun _ _ => le_max_right _ _
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun z => (hD z).differentiableAt, ?_⟩,
    fun z => ?_, ?_, ?_, ?_⟩
  · rw [show deriv (smoothedScore G m) = _ from funext hderiv]
    exact ((hg.sub (hg.comp (continuous_id.sub continuous_const))).div_const _).add
      (continuous_const.mul Real.continuous_exp)
  · rw [hderiv]
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (sub_nonneg.mpr (monotone_truncateScore hm m (by linarith [width_pos m])))
        (width_pos m).le)
      (mul_pos (width_pos m) (Real.exp_pos z))
  · have he : StrictConvexOn ℝ univ (fun z => width m * Real.exp z) := by
      refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab => ?_⟩
      have hh := strictConvexOn_exp.2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at hh ⊢
      calc
        _ < width m * (a * Real.exp x + b * Real.exp y) :=
          mul_lt_mul_of_pos_left hh (width_pos m)
        _ = _ := by ring
    exact (convexOn_scoreAverage hc hG m).add_strictConvexOn he
  · refine ⟨-((m : ℝ) + 1), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (hlow z).trans (le_add_of_nonneg_right (mul_nonneg (width_pos m).le (Real.exp_pos z).le))
  · have h := tendsto_atTop_add_const_left atTop (-((m : ℝ) + 1))
      (Real.tendsto_exp_atTop.const_mul_atTop (width_pos m))
    exact tendsto_atTop_mono (fun z => by unfold smoothedScore; linarith [hlow z]) h

private theorem tendsto_smoothedScore {G : ℝ → ℝ} (hc : Continuous G) (hm : Monotone G)
    (z : ℝ) : Tendsto (fun m => smoothedScore G m z) atTop (𝓝 (G z)) := by
  have hbot (m : ℕ) : G (z - width m) ≤ scoreAverage G m z := by
    apply scoreAverage_lower hc
    intro u hu
    exact (hm (by linarith [hu.2])).trans (le_max_left _ _)
  have htop (m : ℕ) : scoreAverage G m z ≤ truncateScore G m z := by
    apply scoreAverage_upper hc
    intro u hu
    exact monotone_truncateScore hm m (by linarith [hu.1])
  have hclamp : ∀ᶠ m : ℕ in atTop, -((m : ℝ) + 1) ≤ G z := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-G z)
    filter_upwards [eventually_ge_atTop N] with m hm'
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm'
    linarith
  have hlow : Tendsto (fun m => G (z - width m)) atTop (𝓝 (G z)) :=
    hc.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub tendsto_width)
  have hAverage : Tendsto (fun m => scoreAverage G m z) atTop (𝓝 (G z)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    · exact Eventually.of_forall hbot
    · filter_upwards [hclamp] with m h
      simpa only [truncateScore, max_eq_left h] using htop m
  simpa [smoothedScore] using hAverage.add (tendsto_width.mul_const (Real.exp z))

private theorem smoothedScore_bound {G : ℝ → ℝ} (hc : Continuous G) (hm : Monotone G)
    {a b : ℝ} (hline : ∀ z, a * z + b ≤ G z) (m : ℕ) (z : ℝ) :
    |smoothedScore G m z - G z| ≤
      abs (a * z + b - |a|) + max (G z) 0 + Real.exp z + |G z| := by
  have hlow : a * z + b - |a| ≤ scoreAverage G m z := by
    apply scoreAverage_lower hc
    intro u hu
    have hum : u ≤ 1 := hu.2.trans (width_le_one m)
    have hAu : a * u ≤ |a| :=
      (mul_le_mul_of_nonneg_right (le_abs_self a) hu.1).trans
        (mul_le_of_le_one_right (abs_nonneg _) hum)
    have h : a * (z - u) + b ≤ truncateScore G m (z - u) :=
      (hline (z - u)).trans (le_max_left _ _)
    linarith [show a * (z - u) = a * z - a * u by ring]
  have hhigh : scoreAverage G m z ≤ max (G z) 0 := by
    apply scoreAverage_upper hc
    intro u hu
    exact max_le (le_max_of_le_left (hm (by linarith [hu.1])))
      (le_max_of_le_right (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have he := Real.exp_pos z
  have hupper := mul_le_of_le_one_left he.le (width_le_one m)
  have hlower := mul_nonneg (width_pos m).le he.le
  have habs : |smoothedScore G m z| ≤ abs (a * z + b - |a|) + max (G z) 0 + Real.exp z := by
    rw [abs_le]
    constructor
    · unfold smoothedScore
      linarith [neg_abs_le (a * z + b - |a|), le_max_right (G z) 0]
    · unfold smoothedScore
      linarith [abs_nonneg (a * z + b - |a|)]
  exact (abs_sub _ _).trans (add_le_add_left habs _)

private theorem smoothedScore_integral_data {G : ℝ → ℝ} (hc : Continuous G) (hm : Monotone G)
    (hcv : ConvexOn ℝ univ G) (hi : Integrable G (gaussianReal 0 1)) :
    (∀ m, Integrable (smoothedScore G m) (gaussianReal 0 1)) ∧
      Tendsto (fun m => ∫ z, |smoothedScore G m z - G z| ∂(gaussianReal 0 1)) atTop (𝓝 0) := by
  obtain ⟨a, b, hab⟩ := ConvexOn.exists_affine_le_real isClosed_univ
    (hc.lowerSemicontinuous.lowerSemicontinuousOn univ) hcv
  let bound (z : ℝ) := abs (a * z + b - |a|) + max (G z) 0 + Real.exp z + |G z|
  have hx : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    exact (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1))
  have ha := ((hx.const_mul a).add (integrable_const b)).sub (integrable_const |a|)
  have he : Integrable Real.exp (gaussianReal 0 1) := by
    simpa only [one_mul] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
  have hbi : Integrable bound (gaussianReal 0 1) :=
    ((ha.abs.add (hi.sup (integrable_const 0))).add he).add hi.abs
  have hdom m : ∀ z, |smoothedScore G m z - G z| ≤ bound z :=
    smoothedScore_bound hc hm (fun z => hab z (mem_univ _)) m
  have hCont (m : ℕ) : Continuous (smoothedScore G m) :=
    (smoothScore_smoothedScore hcv hm m).1.continuous
  have hDiff (m : ℕ) : Integrable (fun z => smoothedScore G m z - G z) (gaussianReal 0 1) :=
    hbi.mono' ((hCont m).sub hc).aestronglyMeasurable <|
      Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hdom m z
  refine ⟨fun m => (hDiff m).add hi |>.congr (Eventually.of_forall fun z =>
    sub_add_cancel (smoothedScore G m z) (G z)), ?_⟩
  have hlim := tendsto_integral_of_dominated_convergence (μ := gaussianReal 0 1)
    (F := fun m z => |smoothedScore G m z - G z|) (f := fun _ => 0) bound
    (fun m => (hDiff m).abs.aestronglyMeasurable) hbi
    (fun m => Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_abs] using hdom m z)
    (Eventually.of_forall fun z => by
      simpa using ((tendsto_smoothedScore hc hm z).sub_const (G z)).abs)
  simpa using hlim

/-- The paper's approximants are smooth, admissible and converge in marginal L¹. -/
theorem exists_smooth_approximation {n : ℕ} {Q : Family n}
    (hQ : rankInput Q) (hcv : scoreConvex Q) :
    ∃ Qs : ℕ → Family n, (∀ m, rankInput (Qs m)) ∧
      (∀ m i, smoothScore (Qs m i ∘ Phi)) ∧
      Tendsto (fun m => l1Distance (Qs m) Q) atTop (𝓝 0) := by
  let G (i : Fin n) := Q i ∘ Phi
  have hG (i : Fin n) : ConvexOn ℝ univ (G i) := hcv i
  have hc (i : Fin n) : Continuous (G i) :=
    continuousOn_univ.mp ((hG i).continuousOn isOpen_univ)
  have hm (i : Fin n) : Monotone (G i) := fun x y h =>
    (hQ i).2.1 (Phi_mem_Ioo x) (Phi_mem_Ioo y) (strictMono_Phi.monotone h)
  have hi (i : Fin n) : Integrable (G i) (gaussianReal 0 1) := by
    apply (integrable_map_measure (hQ i).1.aestronglyMeasurable
      continuous_Phi.measurable.aemeasurable).1
    rw [map_Phi_gaussianReal]
    exact (hQ i).2.2
  have hsm m i := smoothScore_smoothedScore (hG i) (hm i) m
  have hdata i := smoothedScore_integral_data (hc i) (hm i) (hG i) (hi i)
  let Qs (m : ℕ) (i : Fin n) := smoothedScore (G i) m ∘ Z
  refine ⟨Qs, ?_, fun m i => ?_, ?_⟩
  · intro m i
    have hc' := (hsm m i).1.continuous
    refine ⟨hc'.measurable.comp measurable_Z, ?_, ?_⟩
    · exact (strictMono_of_deriv_pos (hsm m i).2.1)
        |>.monotone.comp_monotoneOn strictMonoOn_Z.monotoneOn
    · apply (integrable_map_measure hc'.measurable.aestronglyMeasurable measurable_Z.aemeasurable).1
      rw [map_Z_uniform01]
      exact (hdata i).1 m
  · have he : Qs m i ∘ Phi = smoothedScore (G i) m := funext fun z => by
      simp [Qs, Z_Phi]
    rw [he]
    exact hsm m i
  · have hlim (i : Fin n) :
        Tendsto (fun m => ∫ u, |Qs m i u - Q i u| ∂uniform01) atTop (𝓝 0) := by
      have he (m : ℕ) : (∫ u, |Qs m i u - Q i u| ∂uniform01) =
          ∫ z, |smoothedScore (G i) m z - G i z| ∂(gaussianReal 0 1) := by
        rw [← map_Phi_gaussianReal, integral_map continuous_Phi.measurable.aemeasurable]
        · simp only [Qs, Function.comp_apply, Z_Phi, G]
        · exact ((((hsm m i).1.continuous.measurable.comp measurable_Z).sub
            (hQ i).1).abs).aestronglyMeasurable
      simpa only [he] using (hdata i).2
    simpa only [l1Distance, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ => hlim i

end Basket
