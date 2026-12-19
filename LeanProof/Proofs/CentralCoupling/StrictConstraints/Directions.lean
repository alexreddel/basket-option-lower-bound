import LeanProof.Proofs.CentralCoupling.StrictConstraints.Perturbation
import LeanProof.Proofs.CentralCoupling.Marginals.MeanCriterion

/-! Choosing balanced first-order coefficients and a common scale. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Basket

variable {n : ℕ}

theorem exists_nonzero_balanced_coefficients (hn : 2 ≤ n) (A : Vec n) (hA : ∀ i, 0 < A i) :
    ∃ B : Vec n, (∀ i, B i ≠ 0) ∧ (∑ i, B i * A i) = 0 := by
  classical
  let j : Fin n := ⟨0, by omega⟩
  let S := ∑ i ∈ Finset.univ.erase j, A i
  have hS : 0 < S := by
    apply Finset.sum_pos (fun i _ => hA i)
    exact ⟨⟨1, by omega⟩, by simp [j]⟩
  let B : Vec n := fun i => if i = j then - S / A j else 1
  refine ⟨B, fun i => ?_, ?_⟩
  · by_cases hi : i = j
    · simp only [B, hi, ite_true]
      exact div_ne_zero (neg_ne_zero.mpr hS.ne') (hA j).ne'
    · simp [B, hi]
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have he : (∑ i ∈ Finset.univ.erase j, B i * A i) = S := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [B, Finset.ne_of_mem_erase hi]
    rw [he]
    simp only [B, ite_true, div_mul_cancel₀ _ (hA j).ne', add_neg_cancel]

/-- A common positive scaling preserves balancing and makes all the
second-order corrections concave. -/
theorem exists_balanced_concave_slackQuadratic {A : Vec n} (hA : ∀ i, 0 < A i)
    (hn : 2 ≤ n) (κ ε L U η : ℝ) (hη : 0 < η)
    (hCurv : ∀ u ∈ Icc L U, -2 * ε + 3 * ε ^ 2 * u ≤ -η) :
    ∃ B : Vec n, (∑ i, B i * A i) = 0 ∧
      ∀ i, ConcaveOn ℝ (Icc L U) (slackQuadratic κ (B i) ε) := by
  obtain ⟨B, hB, hsum⟩ := exists_nonzero_balanced_coefficients hn A hA
  choose R hR hR' using fun i => exists_slackQuadratic_concave κ (B i) ε L U η (hB i) hη hCurv
  let r := ∑ i, R i
  refine ⟨fun i => r * B i, ?_, fun i => hR' i r ?_⟩
  · simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hsum, mul_zero]
  · exact Finset.single_le_sum (fun i _ => zero_le_one.trans (hR i)) (Finset.mem_univ i)

theorem exists_slack_epsilon (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε > 0, (∀ u ∈ Icc (-M) M, (1 / 2 : ℝ) ≤ 1 - ε * u) ∧
      ∀ u ∈ Icc (-M) M, -2 * ε + 3 * ε ^ 2 * u ≤ -ε := by
  let ε := 1 / (4 * (1 + M))
  have hden : 0 < 4 * (1 + M) := by positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h1 : ε * M ≤ 1 / 4 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    linarith
  have hu (u : ℝ) (h : u ∈ Icc (-M) M) : ε * u ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left h.2 hε.le).trans h1
  refine ⟨ε, hε, fun u h => by linarith [hu u h], fun u h => ?_⟩
  have he := mul_le_mul_of_nonneg_left (hu u h) hε.le
  nlinarith

end Basket
