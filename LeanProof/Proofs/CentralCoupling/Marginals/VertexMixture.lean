import LeanProof.Proofs.CentralCoupling.PutMinimum
import LeanProof.Proofs.Elementary

/-! The vertex construction for the first inequality in. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Basket

variable {n : ℕ}

/-- Vertex with coordinate one at `i` and zero at all other coordinates. -/
def cubeVertex (i : Fin n) : Cube n := fun j => if j = i then 1 else 0

@[simp] theorem total_cubeVertex (i : Fin n) : total (cubeValues (cubeVertex i)) = 1 := by
  simp [total, cubeValues, cubeVertex, apply_ite]

@[simp] theorem cubePut_cubeVertex (i : Fin n) : cubePut (cubeVertex i) = 0 := by
  change max (1 - total (cubeValues (cubeVertex i))) 0 = 0
  simp

/-- Place mass `p i` at each unit vertex and use the conditional law for the remaining mass. -/
def vertexMixture (p : Vec n) (hp : feasible p) (law : ProbabilityMeasure (Cube n)) :
    ProbabilityMeasure (Cube n) :=
  ⟨(∑ i, ENNReal.ofReal (p i) • Measure.dirac (cubeVertex i)) +
    ENNReal.ofReal (1 - total p) • (law : Measure (Cube n)), by
    constructor
    rw [add_apply, sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => hp.1 i) (sub_nonneg.mpr hp.2)]
    simp [total]⟩

theorem vertexMixture_put (p : Vec n) (hp : feasible p) (law : ProbabilityMeasure (Cube n)) :
    (∫ x, cubePut x ∂(vertexMixture p hp law : Measure (Cube n))) =
      (1 - total p) * ∫ x, cubePut x ∂(law : Measure (Cube n)) := by
  have hd (i : Fin n) :
      Integrable (fun x => cubePut (n := n) x)
        (ENNReal.ofReal (p i) • Measure.dirac (cubeVertex i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hLaw : Integrable (fun x => cubePut (n := n) x) (law : Measure (Cube n)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _
  change (∫ x, cubePut x ∂((∑ i, ENNReal.ofReal (p i) • Measure.dirac (cubeVertex i)) +
    ENNReal.ofReal (1 - total p) • (law : Measure (Cube n)))) = _
  rw [integral_add_measure (integrable_finsetSum_measure.mpr fun i _ => hd i)
    (hLaw.smul_measure ENNReal.ofReal_ne_top), integral_finsetSum_measure (fun i _ => hd i)]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), smul_eq_mul]

theorem vertexMixture_tail (p : Vec n) (hp : feasible p) (law : ProbabilityMeasure (Cube n))
    (i : Fin n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (vertexMixture p hp law : Measure (Cube n)).real {y | x < (y i : ℝ)} =
      p i + (1 - total p) * (law : Measure (Cube n)).real {y | x < (y i : ℝ)} := by
  let tail : Set (Cube n) := {y | x < (y i : ℝ)}
  have hCoord : Measurable (fun y : Cube n => (y i : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hTail : MeasurableSet tail := (measurableSet_Ioi (a := x)).preimage hCoord
  have hVertex :
      (∑ j, ENNReal.ofReal (p j) • Measure.dirac (cubeVertex j)) tail =
      ENNReal.ofReal (p i) := by
    rw [sum_apply, Finset.sum_eq_single i]
    · rw [smul_apply, Measure.dirac_apply_of_mem]
      · simp
      · simp [tail, cubeVertex, hx.2]
    · intro j _ hj
      rw [smul_apply, Measure.dirac_apply' _ hTail]
      have hc : cubeVertex j ∉ tail := by
        simp [tail, cubeVertex, Ne.symm hj, hx.1.le]
      simp [indicator_of_notMem hc]
    · simp
  change (((∑ j, ENNReal.ofReal (p j) • Measure.dirac (cubeVertex j)) +
    ENNReal.ofReal (1 - total p) • (law : Measure (Cube n))) tail).toReal = _
  rw [add_apply, hVertex, smul_apply, smul_eq_mul,
    ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hp.1 i), ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  rfl

/-- The event retained before conditioning in the converse direction of C1. -/
def noUpperEndpoint : Set (Cube n) := {y | ∀ i, (y i : ℝ) < 1}

theorem measurableSet_noUpperEndpoint : MeasurableSet (noUpperEndpoint (n := n)) := by
  rw [show noUpperEndpoint (n := n) =
    ⋂ i : Fin n, (fun y : Cube n => (y i : ℝ)) ⁻¹' Iio 1 by aesop]
  exact MeasurableSet.iInter fun i => measurableSet_Iio.preimage
    (measurable_subtype_coe.comp (measurable_pi_apply i))

/-- The retained event has mass at least one minus the total probability of upper endpoints. -/
theorem one_sub_endpointMass_le_noUpperEndpoint (law : ProbabilityMeasure (Cube n)) :
    1 - (∑ i, (law : Measure (Cube n)).real {y | (y i : ℝ) = 1}) ≤
      (law : Measure (Cube n)).real noUpperEndpoint := by
  let μ : Measure (Cube n) := law
  have hCompl : (noUpperEndpoint (n := n))ᶜ = ⋃ i : Fin n, {y | (y i : ℝ) = 1} := by
    ext y
    simp only [noUpperEndpoint, mem_compl_iff, mem_ofPred_eq, mem_iUnion]
    push Not
    exact exists_congr fun i => ⟨fun h => ((y i).prop.2).antisymm h, fun h => h.ge⟩
  have hUnion := measure_iUnion_le (μ := μ) (fun i : Fin n => {y | (y i : ℝ) = 1})
  rw [tsum_fintype, ← hCompl] at hUnion
  have hSum := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) hUnion
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hSum
  have hMass := measure_add_measure_compl (μ := μ) measurableSet_noUpperEndpoint
  rw [measure_univ] at hMass
  have hReal := congrArg ENNReal.toReal hMass
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hReal
  change 1 - (∑ i, (μ {y | (y i : ℝ) = 1}).toReal) ≤ (μ noUpperEndpoint).toReal
  linarith

/-- Restricting to the retained event removes all the mass of coordinate `i` at one. -/
theorem retained_tail_le_tail_sub_endpoint (law : ProbabilityMeasure (Cube n))
    (i : Fin n) {x : ℝ} (hx : x < 1) :
    ((law : Measure (Cube n)).restrict noUpperEndpoint).real {y | x < (y i : ℝ)} ≤
      (law : Measure (Cube n)).real {y | x < (y i : ℝ)} -
        (law : Measure (Cube n)).real {y | (y i : ℝ) = 1} := by
  let A : Set (Cube n) := {y | x < (y i : ℝ)}
  let U : Set (Cube n) := {y | (y i : ℝ) = 1}
  let μ : Measure (Cube n) := law
  have hMeas : Measurable (fun u : Cube n => (u i : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have ha : MeasurableSet A := (measurableSet_Ioi (a := x)).preimage hMeas
  have hu : MeasurableSet U := (measurableSet_singleton (1 : ℝ)).preimage hMeas
  have hus : U ⊆ A := fun y hy => by simpa [A, U, show (y i : ℝ) = 1 from hy] using hx
  have hs : A ∩ noUpperEndpoint ⊆ A \ U := fun y hy =>
    ⟨hy.1, fun hyU => (ne_of_lt (hy.2 i)) hyU⟩
  have hle := ENNReal.toReal_mono (measure_ne_top μ (A \ U)) (measure_mono (μ := μ) hs)
  change (μ.restrict noUpperEndpoint A).toReal ≤ (μ A).toReal - (μ U).toReal
  rw [Measure.restrict_apply ha]
  rw [measure_sdiff hus hu.nullMeasurableSet (measure_ne_top μ U),
    ENNReal.toReal_sub_of_le (measure_mono hus) (measure_ne_top μ A)] at hle
  exact hle

/-- Normalize the retained event. Its tails are bounded by the target conditional tails,
and its cost weighted by the retained mass required in C1 is bounded by the original cost. -/
theorem exists_retained_law (law : ProbabilityMeasure (Cube n)) {r : ℝ} (hr : 0 < r)
    (hMass : r ≤ 1 - (∑ i, (law : Measure (Cube n)).real {y | (y i : ℝ) = 1})) :
    ∃ retained : ProbabilityMeasure (Cube n),
      (∀ (i : Fin n) (x : ℝ), x < 1 →
        (retained : Measure (Cube n)).real {y | x < (y i : ℝ)} ≤
          ((law : Measure (Cube n)).real {y | x < (y i : ℝ)} -
            (law : Measure (Cube n)).real {y | (y i : ℝ) = 1}) / r) ∧
      r * (∫ y, cubePut y ∂(retained : Measure (Cube n))) ≤
        ∫ y, cubePut y ∂(law : Measure (Cube n)) := by
  let μ : Measure (Cube n) := law
  let m := μ.real noUpperEndpoint
  have hmr : r ≤ m := hMass.trans (one_sub_endpointMass_le_noUpperEndpoint law)
  have hm : 0 < m := hr.trans_le hmr
  have hE : μ noUpperEndpoint = ENNReal.ofReal m :=
    (ENNReal.ofReal_toReal (measure_ne_top μ noUpperEndpoint)).symm
  let retained : ProbabilityMeasure (Cube n) :=
    ⟨ENNReal.ofReal m⁻¹ • μ.restrict noUpperEndpoint, by
      constructor
      rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul, hE,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]⟩
  refine ⟨retained, ?_, ?_⟩
  · intro i x hx
    have hBound := retained_tail_le_tail_sub_endpoint law i hx
    let a := μ.real {y | x < (y i : ℝ)} - μ.real {y | (y i : ℝ) = 1}
    have ha : 0 ≤ a := (by positivity : 0 ≤ (μ.restrict noUpperEndpoint).real {y | x < (y i : ℝ)}).trans hBound
    change ((ENNReal.ofReal m⁻¹ • μ.restrict noUpperEndpoint) {y | x < (y i : ℝ)}).toReal ≤ a / r
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le)]
    calc
      m⁻¹ * ((μ.restrict noUpperEndpoint) {y | x < (y i : ℝ)}).toReal ≤ m⁻¹ * a :=
        mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hm.le)
      _ = a / m := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ a / r := div_le_div_of_nonneg_left ha hr hmr
  · change r * (∫ y, cubePut y ∂(ENNReal.ofReal m⁻¹ • μ.restrict noUpperEndpoint)) ≤ _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le), smul_eq_mul, ← mul_assoc]
    have hPos : 0 ≤ (∫ y, cubePut y ∂μ.restrict noUpperEndpoint) :=
      integral_nonneg fun _ => le_max_right _ _
    have hScale : r * m⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hm).mpr hmr
    refine (mul_le_of_le_one_left hPos hScale).trans ?_
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => le_max_right _ _)
      ((ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _)

/-- Coordinatewise affine contraction towards a point of the cube. -/
def contractCoordinates (c : Cube n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (y : Cube n) : Cube n := fun i =>
  ⟨t * (c i : ℝ) + (1 - t) * (y i : ℝ), by
    constructor
    · exact add_nonneg (mul_nonneg ht.1 (c i).prop.1)
        (mul_nonneg (sub_nonneg.mpr ht.2) (y i).prop.1)
    · have h₁ := mul_le_mul_of_nonneg_left (c i).prop.2 ht.1
      have h₂ := mul_le_mul_of_nonneg_left (y i).prop.2 (sub_nonneg.mpr ht.2)
      linarith⟩

theorem continuous_contractCoordinates (c : Cube n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous (contractCoordinates c t ht) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  change Continuous fun y : Cube n => t * (c i : ℝ) + (1 - t) * (y i : ℝ)
  fun_prop

theorem cubePut_contractCoordinates {c : Cube n} (hc : total (cubeValues c) = 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Cube n) :
    cubePut (contractCoordinates c t ht y) = (1 - t) * cubePut y := by
  have hTotal : total (cubeValues (contractCoordinates c t ht y)) =
      t + (1 - t) * total (cubeValues y) := by
    change (∑ i, (t * (c i : ℝ) + (1 - t) * (y i : ℝ))) =
      t + (1 - t) * (∑ i, (y i : ℝ))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change t * total (cubeValues c) + _ = _
    rw [hc, mul_one]
  change max (1 - total (cubeValues (contractCoordinates c t ht y))) 0 =
    (1 - t) * max (1 - total (cubeValues y)) 0
  rw [hTotal]
  exact Elementary.put_contract _ t ht.2

/-- Contract the conditional coordinates and leave the vertex masses fixed, as in H. -/
theorem vertexMixture_contract_put (p : Vec n) (hp : feasible p)
    (law : ProbabilityMeasure (Cube n)) {c : Cube n} (hc : total (cubeValues c) = 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x, cubePut x ∂(vertexMixture p hp (law.map (contractCoordinates c t ht)) :
        Measure (Cube n))) =
      (1 - t) * (∫ x, cubePut x ∂(vertexMixture p hp law : Measure (Cube n))) := by
  rw [vertexMixture_put, vertexMixture_put]
  change (1 - total p) *
    (∫ x, cubePut x ∂((law : Measure (Cube n)).map (contractCoordinates c t ht))) = _
  rw [integral_map (continuous_contractCoordinates c t ht).measurable.aemeasurable
    cubePut.continuous.aestronglyMeasurable]
  simp_rw [cubePut_contractCoordinates hc]
  rw [integral_const_mul]
  ring

end Basket
