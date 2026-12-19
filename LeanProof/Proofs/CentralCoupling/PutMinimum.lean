import LeanProof.Definitions

/-! Compactness and the zero-cost criterion for the central coupling problem. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Basket

/-- The state space for a family of bounded coordinates. -/
abbrev Cube (n : ℕ) := Fin n → unitInterval

variable {n : ℕ}

/-- Couplings on the compact cube, with prescribed probability marginals on the closed interval. -/
def cubeCouplings (marginal : Fin n → ProbabilityMeasure unitInterval) :
    Set (ProbabilityMeasure (Cube n)) :=
  {law | ∀ i, law.map (fun x => x i) = marginal i}

theorem isClosed_cubeCouplings (marginal : Fin n → ProbabilityMeasure unitInterval) :
    IsClosed (cubeCouplings marginal) := by
  rw [show cubeCouplings marginal = ⋂ i, {law | law.map (fun x => x i) = marginal i} by
    ext law
    simp [cubeCouplings]]
  exact isClosed_iInter fun i =>
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_apply i)) continuous_const

theorem isCompact_cubeCouplings (marginal : Fin n → ProbabilityMeasure unitInterval) :
    IsCompact (cubeCouplings marginal) :=
  (isClosed_cubeCouplings marginal).isCompact

theorem cubeCouplings_nonempty (marginal : Fin n → ProbabilityMeasure unitInterval) :
    (cubeCouplings marginal).Nonempty := by
  let μ : Fin n → Measure unitInterval := fun i => (marginal i : Measure unitInterval)
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => (marginal i).prop
  let law : ProbabilityMeasure (Cube n) := ⟨Measure.pi μ, Measure.pi.instIsProbabilityMeasure μ⟩
  refine ⟨law, fun i => ?_⟩
  apply Subtype.ext
  change (Measure.pi μ).map (Function.eval i) = μ i
  exact (measurePreserving_eval μ i).map_eq

/-- Any continuous cost on the cube attains its minimum among the specified couplings. -/
theorem exists_min_cubeCouplings (marginal : Fin n → ProbabilityMeasure unitInterval)
    (cost : C(Cube n, ℝ)) :
    ∃ law ∈ cubeCouplings marginal, ∀ other ∈ cubeCouplings marginal,
      (∫ x, cost x ∂(law : Measure (Cube n))) ≤ ∫ x, cost x ∂other := by
  exact (isCompact_cubeCouplings marginal).exists_isMinOn
    (cubeCouplings_nonempty marginal)
    (ProbabilityMeasure.continuous_integral_continuousMap cost).continuousOn

/-- The cube embedding into the real holdings space. -/
def cubeValues (x : Cube n) : Vec n := fun i => (x i : ℝ)

theorem continuous_cubeValues : Continuous (cubeValues : Cube n → Vec n) := by
  unfold cubeValues
  fun_prop

/-- The put payoff at one, as a continuous function on the compact cube. -/
def cubePut : C(Cube n, ℝ) :=
  ⟨fun x => max (1 - total (cubeValues x)) 0, by
    unfold total cubeValues
    fun_prop⟩

/-- The central put minimum, for arbitrary bounded marginals. -/
def centralError (marginal : Fin n → ProbabilityMeasure unitInterval) : ℝ :=
  sInf ((fun law : ProbabilityMeasure (Cube n) => ∫ x, cubePut x ∂(law : Measure (Cube n))) ''
    cubeCouplings marginal)

theorem exists_centralError (marginal : Fin n → ProbabilityMeasure unitInterval) :
    ∃ law ∈ cubeCouplings marginal, (∫ x, cubePut x ∂(law : Measure (Cube n))) = centralError marginal := by
  obtain ⟨law, hMem, hMin⟩ := exists_min_cubeCouplings marginal cubePut
  refine ⟨law, hMem, ?_⟩
  symm
  apply IsLeast.csInf_eq
  exact ⟨⟨law, hMem, rfl⟩, by
    rintro _ ⟨other, hOther, rfl⟩
    exact hMin other hOther⟩

theorem centralError_le {marginal : Fin n → ProbabilityMeasure unitInterval}
    {law : ProbabilityMeasure (Cube n)} (hlaw : law ∈ cubeCouplings marginal) :
    centralError marginal ≤ ∫ x, cubePut x ∂(law : Measure (Cube n)) := by
  obtain ⟨best, hBest, hCost⟩ := exists_min_cubeCouplings marginal cubePut
  have hEq : centralError marginal = ∫ x, cubePut x ∂(best : Measure (Cube n)) := by
    exact IsLeast.csInf_eq ⟨⟨best, hBest, rfl⟩, by
      rintro _ ⟨other, hOther, rfl⟩
      exact hCost other hOther⟩
  exact hEq.trans_le (hCost law hlaw)

theorem centralError_nonneg (marginal : Fin n → ProbabilityMeasure unitInterval) :
    0 ≤ centralError marginal := by
  obtain ⟨law, _, hCost⟩ := exists_centralError marginal
  rw [← hCost]
  exact integral_nonneg fun _ => le_max_right _ _

/-- Mix two probability laws with weights `a` and `1 - a`. -/
def probabilityMix {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (μ ν : ProbabilityMeasure Ω) :
    ProbabilityMeasure Ω :=
  ⟨ENNReal.ofReal a • (μ : Measure Ω) + ENNReal.ofReal (1 - a) • (ν : Measure Ω), by
    constructor
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha.1 (sub_nonneg.mpr ha.2), add_sub_cancel, ENNReal.ofReal_one]⟩

theorem map_probabilityMix {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (μ ν : ProbabilityMeasure Ω)
    {f : Ω → Ω'} (hf : Measurable f) :
    (probabilityMix a ha μ ν).map f = probabilityMix a ha (μ.map f) (ν.map f) := by
  apply Subtype.ext
  change Measure.map f
      (ENNReal.ofReal a • (μ : Measure Ω) + ENNReal.ofReal (1 - a) • (ν : Measure Ω)) = _
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable]
  rfl

theorem integral_probabilityMix {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) {μ ν : ProbabilityMeasure Ω}
    {f : Ω → ℝ} (hμ : Integrable f (μ : Measure Ω)) (hν : Integrable f (ν : Measure Ω)) :
    (∫ x, f x ∂(probabilityMix a ha μ ν : Measure Ω)) =
      a * (∫ x, f x ∂(μ : Measure Ω)) + (1 - a) * (∫ x, f x ∂(ν : Measure Ω)) := by
  change (∫ x, f x ∂(ENNReal.ofReal a • (μ : Measure Ω) +
    ENNReal.ofReal (1 - a) • (ν : Measure Ω))) = _
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2), smul_eq_mul]

/-- The minimum put cost is convex under mixing the marginal laws. -/
theorem centralError_probabilityMix_le
    (μ ν : Fin n → ProbabilityMeasure unitInterval)
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    centralError (fun i => probabilityMix a ha (μ i) (ν i)) ≤
      a * centralError μ + (1 - a) * centralError ν := by
  obtain ⟨law, hLaw, hCost⟩ := exists_centralError μ
  obtain ⟨other, hOther, hCost'⟩ := exists_centralError ν
  have hMix : probabilityMix a ha law other ∈
      cubeCouplings (fun i => probabilityMix a ha (μ i) (ν i)) := by
    intro i
    rw [map_probabilityMix a ha law other (measurable_pi_apply i), hLaw i, hOther i]
  have hIntegrable (l : ProbabilityMeasure (Cube n)) :
      Integrable (fun x => cubePut (n := n) x) (l : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _
  exact (centralError_le hMix).trans_eq
    ((integral_probabilityMix a ha (hIntegrable law) (hIntegrable other)).trans
      (by rw [hCost, hCost']))

/-- Vanishing put cost and a basket mean of one give the desired constant sum. -/
theorem ae_total_eq_one_of_cubePut_eq_zero
    (law : ProbabilityMeasure (Cube n))
    (hMean : (∫ x, total (cubeValues x) ∂(law : Measure (Cube n))) = 1)
    (hCost : (∫ x, cubePut x ∂(law : Measure (Cube n))) = 0) :
    ∀ᵐ x ∂(law : Measure (Cube n)), total (cubeValues x) = 1 := by
  have putInt : Integrable (fun x => cubePut (n := n) x) (law : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _
  have aePut := (integral_eq_zero_iff_of_nonneg
    (fun x => le_max_right (1 - total (cubeValues x)) 0) putInt).1 hCost
  have aeBound : ∀ᵐ x ∂(law : Measure (Cube n)), 1 ≤ total (cubeValues x) := by
    filter_upwards [aePut] with x hx
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx)
  have sumContinuous : Continuous fun x : Cube n => total (cubeValues x) := by
    unfold total cubeValues
    fun_prop
  have sumInt : Integrable (fun x : Cube n => total (cubeValues x))
      (law : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ ⟨_, sumContinuous⟩).integrable _
  have hIntegral : (∫ x, total (cubeValues x) - 1 ∂(law : Measure (Cube n))) = 0 := by
    simp [integral_sub sumInt (integrable_const _), hMean]
  have aeDiff := (integral_eq_zero_iff_of_nonneg_ae
    (aeBound.mono fun x hx => sub_nonneg.mpr hx) (sumInt.sub (integrable_const _))).1 hIntegral
  filter_upwards [aeDiff] with x hx
  exact sub_eq_zero.mp hx

end Basket
