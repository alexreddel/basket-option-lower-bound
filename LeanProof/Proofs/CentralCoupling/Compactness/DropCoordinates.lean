import LeanProof.Proofs.CentralCoupling.PutMinimum

/-! Removing nonnegative coordinates from the central put problem. -/

noncomputable section

open Function MeasureTheory Set
open scoped BigOperators

namespace Basket

variable {m n : ℕ}

private def fillRetained (j : Fin m ↪ Fin n) (x : Cube m × Cube n) : Cube n :=
  Function.extend j x.1 x.2

private theorem measurable_fillRetained (j : Fin m ↪ Fin n) : Measurable (fillRetained j) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ range j
  · obtain ⟨k, rfl⟩ := hi
    simpa only [fillRetained, j.injective.extend_apply, Function.comp_def] using
      (measurable_pi_apply k).comp (measurable_fst : Measurable (Prod.fst : Cube m × Cube n → Cube m))
  · simp only [mem_range] at hi
    simpa only [fillRetained, extend_apply' _ _ _ hi, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : Cube m × Cube n → Cube n))

private theorem total_le_total_fillRetained (j : Fin m ↪ Fin n) (x : Cube m × Cube n) :
    total (cubeValues x.1) ≤ total (cubeValues (fillRetained j x)) := by
  calc
    _ = ∑ i ∈ Finset.univ.map j, (fillRetained j x i : ℝ) := by
      rw [Finset.sum_map]
      simp [total, cubeValues, fillRetained, j.injective.extend_apply]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (fillRetained j x i).prop.1)

/-- The extended basket has weakly smaller minimum put cost than any selected subbasket
of its nonnegative coordinates. -/
theorem centralError_le_retained (marginal : Fin n → ProbabilityMeasure unitInterval)
    (j : Fin m ↪ Fin n) : centralError marginal ≤ centralError (marginal ∘ j) := by
  obtain ⟨law, hLaw, hCost⟩ := exists_centralError (marginal ∘ j)
  obtain ⟨full, hFull⟩ := cubeCouplings_nonempty marginal
  let pairLaw : Measure (Cube m × Cube n) :=
    (law : Measure (Cube m)).prod (full : Measure (Cube n))
  let pairProb : ProbabilityMeasure (Cube m × Cube n) := ⟨pairLaw, inferInstance⟩
  let out := pairProb.map (fillRetained j)
  have hFst := (measurePreserving_fst (μ := (law : Measure (Cube m)))
    (ν := (full : Measure (Cube n)))).map_eq
  have hSnd := (measurePreserving_snd (μ := (law : Measure (Cube m)))
    (ν := (full : Measure (Cube n)))).map_eq
  have hOut : out ∈ cubeCouplings marginal := by
    intro i
    apply Subtype.ext
    change Measure.map (fun y : Cube n => y i) (Measure.map (fillRetained j) pairLaw) = marginal i
    rw [Measure.map_map (measurable_pi_apply i) (measurable_fillRetained j)]
    by_cases hi : i ∈ range j
    · obtain ⟨k, rfl⟩ := hi
      have heq : (fun y : Cube n => y (j k)) ∘ fillRetained j =
          (fun y : Cube m => y k) ∘ Prod.fst := by
        funext x
        exact j.injective.extend_apply _ _ _
      rw [heq, ← Measure.map_map (measurable_pi_apply k) measurable_fst]
      change Measure.map (fun y : Cube m => y k)
        (Measure.map Prod.fst ((law : Measure (Cube m)).prod (full : Measure (Cube n)))) = _
      rw [hFst]
      exact congrArg (fun p : ProbabilityMeasure unitInterval => (p : Measure unitInterval)) (hLaw k)
    · have heq : (fun y : Cube n => y i) ∘ fillRetained j =
          (fun y : Cube n => y i) ∘ Prod.snd := by
        funext x
        exact extend_apply' _ _ _ hi
      rw [heq, ← Measure.map_map (measurable_pi_apply i) measurable_snd]
      change Measure.map (fun y : Cube n => y i)
        (Measure.map Prod.snd ((law : Measure (Cube m)).prod (full : Measure (Cube n)))) = _
      rw [hSnd]
      exact congrArg (fun p : ProbabilityMeasure unitInterval => (p : Measure unitInterval)) (hFull i)
  have hInt (l : ProbabilityMeasure (Cube m)) : Integrable (cubePut (n := m)) (l : Measure (Cube m)) :=
    (ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable _
  have hIntFill : Integrable (fun x => cubePut (fillRetained j x)) pairLaw :=
    (integrable_map_measure cubePut.continuous.aestronglyMeasurable
      (measurable_fillRetained j).aemeasurable).mp
      ((ContinuousMap.equivBoundedOfCompact _ _ cubePut).integrable (out : Measure (Cube n)))
  have hIntFst : Integrable (fun x : Cube m × Cube n => cubePut x.1) pairLaw :=
    (integrable_map_measure cubePut.continuous.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hFst.symm ▸ hInt law)
  refine (centralError_le hOut).trans ?_
  change (∫ y, cubePut y ∂(Measure.map (fillRetained j) pairLaw)) ≤ _
  rw [integral_map (measurable_fillRetained j).aemeasurable cubePut.continuous.aestronglyMeasurable,
    ← hCost]
  calc
    _ ≤ ∫ x : Cube m × Cube n, cubePut x.1 ∂pairLaw :=
      integral_mono hIntFill hIntFst fun x => max_le_max
        (sub_le_sub_left (total_le_total_fillRetained j x) 1) le_rfl
    _ = _ := by
      rw [← integral_map measurable_fst.aemeasurable cubePut.continuous.aestronglyMeasurable]
      exact congrArg (fun μ : Measure (Cube m) => ∫ x, cubePut x ∂μ) hFst

/-- In one dimension on the unit interval the put is affine, so its cost is determined
by the marginal mean. -/
theorem centralError_one_eq_one_sub_mean (p : ProbabilityMeasure unitInterval) :
    centralError (fun _ : Fin 1 => p) = 1 - ∫ x : unitInterval, (x : ℝ) ∂(p : Measure unitInterval) := by
  obtain ⟨law, hLaw, hCost⟩ := exists_centralError (fun _ : Fin 1 => p)
  have hPoint (x : Cube 1) : cubePut x = 1 - (x 0 : ℝ) := by
    change max (1 - total (cubeValues x)) 0 = 1 - (x 0 : ℝ)
    simp [total, cubeValues, Fin.sum_univ_one, max_eq_left (sub_nonneg.mpr (x 0).prop.2)]
  have hInt : Integrable (fun x : Cube 1 => (x 0 : ℝ)) (law : Measure (Cube 1)) :=
    (ContinuousMap.equivBoundedOfCompact _ _
      ⟨_, continuous_subtype_val.comp (continuous_apply 0)⟩).integrable _
  have heq := congrArg (fun l : ProbabilityMeasure unitInterval => (l : Measure unitInterval)) (hLaw 0)
  change Measure.map (fun x : Cube 1 => x 0) (law : Measure (Cube 1)) = p at heq
  rw [← hCost]
  simp_rw [hPoint]
  rw [integral_sub (integrable_const _) hInt, integral_const]
  have hMean : (∫ x : Cube 1, (x 0 : ℝ) ∂(law : Measure (Cube 1))) =
      ∫ x : unitInterval, (x : ℝ) ∂(p : Measure unitInterval) := by
    rw [← heq, integral_map (measurable_pi_apply 0).aemeasurable measurable_subtype_coe.aestronglyMeasurable]
  simp [hMean]

end Basket
