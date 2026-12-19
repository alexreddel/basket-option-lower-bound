import LeanProof.Algorithm.Threshold
import LeanProof.Definitions

/-! A finite probability-grid search for the simplex objective. It is a
globally convergent alternative to the threshold iteration. The search is
over all feasible grid cuts; no local optimality condition is assumed. -/

noncomputable section
open scoped Classical
open Set MeasureTheory Filter
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

def gridCut (m : ℕ) (q : Fin n → Fin (m+1)) : Vec n :=
  fun i => (q i : ℕ) / (m : ℝ)

def gridCuts (n m : ℕ) : Finset (Fin n → Fin (m+1)) :=
  Finset.univ.filter fun q => feasible (gridCut m q)

theorem gridCuts_nonempty (n m : ℕ) : (gridCuts n m).Nonempty := by
  classical
  refine ⟨fun _ => 0, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  simp [gridCut, feasible, total]

/-- The finite algorithm selects a largest objective value on a probability grid. -/
def gridMaximum (Q : Family n) (K : ℝ) (m : ℕ) : ℝ :=
  ((gridCuts n m).image (fun q => cutObjective Q K (gridCut m q))).max'
    ((gridCuts_nonempty n m).image _)

theorem gridMaximum_attained (Q : Family n) (K : ℝ) (m : ℕ) :
    ∃ q ∈ gridCuts n m, cutObjective Q K (gridCut m q) = gridMaximum Q K m ∧
      ∀ r ∈ gridCuts n m, cutObjective Q K (gridCut m r) ≤ gridMaximum Q K m := by
  classical
  obtain ⟨q, hq, he⟩ := Finset.mem_image.mp
    (Finset.max'_mem ((gridCuts n m).image (fun q => cutObjective Q K (gridCut m q)))
      ((gridCuts_nonempty n m).image _))
  refine ⟨q, hq, he, fun r hr => ?_⟩
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun q => cutObjective Q K (gridCut m q)) hr)

/-- Rounding each probability down gives a feasible grid point at distance
less than 1/m from the original feasible cut. -/
theorem exists_gridCut_near {p : Vec n} (hp : feasible p) {m : ℕ} (hm : 0 < m) :
    ∃ q ∈ gridCuts n m, dist (gridCut m q) p < 1/(m : ℝ) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp₁ (i : Fin n) : p i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans hp.2
  let q : Fin n → Fin (m+1) := fun i =>
    ⟨⌊(m : ℝ)*p i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
      (by simpa using mul_le_mul_of_nonneg_left (hp₁ i) hm'.le))⟩
  have hle (i : Fin n) : gridCut m q i ≤ p i := by
    apply (div_le_iff₀ hm').2
    simpa [gridCut, q, mul_comm] using Nat.floor_le (mul_nonneg hm'.le (hp.1 i))
  have hfeas : feasible (gridCut m q) := ⟨fun i => div_nonneg (Nat.cast_nonneg _) hm'.le,
    (Finset.sum_le_sum fun i _ => hle i).trans hp.2⟩
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas⟩, ?_⟩
  rw [dist_pi_lt_iff (one_div_pos.mpr hm')]
  intro i
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle i))]
  change -(↑(⌊(m : ℝ)*p i⌋₊) / (m : ℝ) - p i) < 1/(m : ℝ)
  have h := Nat.lt_floor_add_one ((m : ℝ)*p i)
  apply (lt_div_iff₀ hm').2
  have hprod : -((↑(⌊(m : ℝ)*p i⌋₊) : ℝ) / (m : ℝ) - p i) * (m : ℝ) =
      (m : ℝ)*p i - ⌊(m : ℝ)*p i⌋₊ := by
    field_simp [hm'.ne']
    <;> ring
  rw [hprod]
  linarith

/-- The grid search approximates the global maximum arbitrarily closely.
This follows from continuity on the compact feasible simplex. -/
theorem gridMaximum_approximates {Q : Family n} (hQ : rankInput Q) (K : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧
      ∀ p : Vec n, feasible p → cutObjective Q K p ≤ gridMaximum Q K m + ε := by
  obtain ⟨p, hp, hmax⟩ := objective_attains_max hQ K
  obtain ⟨δ, hδ, hδp⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_objective hQ K p hp) ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1/δ)
  have hm' : (0 : ℝ) < m := (one_div_pos.mpr hδ).trans hm
  have hm₀ : 0 < m := by exact_mod_cast hm'
  have hmd : 1/(m : ℝ) < δ := by
    rw [div_lt_iff₀ hδ] at hm
    exact (div_lt_iff₀ hm').mpr (by simpa [mul_comm] using hm)
  obtain ⟨q, hq, hclose⟩ := exists_gridCut_near hp hm₀
  have hqf : feasible (gridCut m q) := (Finset.mem_filter.mp hq).2
  have hnear := hδp (x := gridCut m q) hqf (hclose.trans hmd)
  rw [Real.dist_eq, abs_lt] at hnear
  obtain ⟨r, hr, hre, hgrid⟩ := gridMaximum_attained Q K m
  exact ⟨m, hm₀, fun z hz => (hmax z hz).trans (by linarith [hgrid q hq, hnear.1])⟩

/-- The finite grid approximates the minimum over joint laws within ε. -/
theorem grid_approximates_minimum (hn : 0 < n) (Q : Family n)
    (hQ : rankInput Q) (hConvex : scoreConvex Q) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ law ∈ jointLaws Q,
      (∀ other ∈ jointLaws Q, call law K ≤ call other K) ∧
      gridMaximum Q K m ≤ call law K ∧ call law K ≤ gridMaximum Q K m + ε := by
  obtain ⟨law, hl, hw⟩ := theoremA n hn Q hQ hConvex
  obtain ⟨p, hp, he, hmax, hmin⟩ := hw K
  obtain ⟨m, hm, hgrid⟩ := gridMaximum_approximates hQ K hε
  obtain ⟨q, hq, heq, _⟩ := gridMaximum_attained Q K m
  have hqf : feasible (gridCut m q) := (Finset.mem_filter.mp hq).2
  refine ⟨m, hm, law, hl, hmin, ?_, he.le.trans (hgrid p hp)⟩
  rw [← heq, he]
  exact hmax _ hqf

end Basket
