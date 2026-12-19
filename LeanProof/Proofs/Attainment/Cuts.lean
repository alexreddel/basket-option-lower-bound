import LeanProof.Definitions

/-! Rank cuts and the sum along an outer branch. -/

noncomputable section

open scoped BigOperators

namespace Basket

variable {n : ℕ}

/-- Lower rank cut in coordinate `i`. -/
def lowerRank (p : Vec n) (i : Fin n) : ℝ := ∑ j ∈ Finset.univ.erase i, p j

theorem lowerRank_eq_total_sub (p : Vec n) (i : Fin n) : lowerRank p i = total p - p i := by
  unfold lowerRank total
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]

theorem lowerRank_mono {p q : Vec n} (h : p ≤ q) (i : Fin n) :
    lowerRank p i ≤ lowerRank q i :=
  Finset.sum_le_sum fun j _ => h j

theorem lowerRank_lt_upperRank {p : Vec n} (h : total p < 1) (i : Fin n) :
    lowerRank p i < 1 - p i := by
  rw [lowerRank_eq_total_sub]
  linarith

theorem lowerRank_pos {p : Vec n} (hn : 2 ≤ n) (hp : ∀ i, 0 < p i) (i : Fin n) :
    0 < lowerRank p i := by
  have hi : (Finset.univ.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  exact Finset.sum_pos (fun j _ => hp j) hi

/-- Value at the lower rank cut. -/
def lowerCut (Q : Family n) (p : Vec n) (i : Fin n) : ℝ := Q i (lowerRank p i)

/-- Value at the upper rank cut. -/
def upperCut (Q : Family n) (p : Vec n) (i : Fin n) : ℝ := Q i (1 - p i)

/-- Sum at the upper cut of coordinate `i` and the lower cuts of the other coordinates. -/
def tailLevel (Q : Family n) (p : Vec n) (i : Fin n) : ℝ :=
  upperCut Q p i + ∑ j ∈ Finset.univ.erase i, lowerCut Q p j

theorem continuous_lowerRank (i : Fin n) : Continuous fun p : Vec n => lowerRank p i := by
  unfold lowerRank
  exact continuous_finsetSum _ (fun j _ => continuous_apply j)

theorem continuousOn_tailLevel (Q : Family n) {D : Set (Vec n)}
    (hQ : ∀ i, ContinuousOn (Q i) (Set.Ioo 0 1))
    (hl : ∀ p ∈ D, ∀ i, lowerRank p i ∈ Set.Ioo 0 1)
    (hu : ∀ p ∈ D, ∀ i, 1 - p i ∈ Set.Ioo 0 1) (i : Fin n) :
    ContinuousOn (fun p => tailLevel Q p i) D := by
  unfold tailLevel upperCut lowerCut
  apply ContinuousOn.add
  · exact (hQ i).comp ((continuous_const.sub (continuous_apply i)).continuousOn) fun p hp => hu p hp i
  · exact continuousOn_finsetSum (Finset.univ.erase i) (f := fun j p => Q j (lowerRank p j)) fun j _ =>
      (hQ j).comp (continuous_lowerRank j).continuousOn fun p hp => hl p hp j

end Basket
