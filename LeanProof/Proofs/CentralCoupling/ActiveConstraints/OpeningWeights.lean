import LeanProof.Proofs.CentralCoupling.ActiveConstraints.DirectionContradiction
import LeanProof.Proofs.CentralCoupling.ActiveConstraints.EndpointSlopes

/-! Choosing weights for the active endpoint inequalities. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

def activeRows (z : Family n) : Finset (Fin n) :=
  Finset.univ.filter fun i => survival z i 0 + lowerRank (endpoint z) i = 1

def finiteActiveRows (z : Family n) : Finset (Fin n) :=
  open Classical in
  (activeRows z).filter fun i => BddAbove (slope (z i) 0 '' Ioo (0 : ℝ) 1)

theorem mem_activeRows {z : Family n} {i : Fin n} :
    i ∈ activeRows z ↔ survival z i 0 + lowerRank (endpoint z) i = 1 := by
  simp [activeRows]

theorem mem_finiteActiveRows {z : Family n} {i : Fin n} :
    i ∈ finiteActiveRows z ↔ i ∈ activeRows z ∧ BddAbove (slope (z i) 0 '' Ioo (0 : ℝ) 1) := by
  simp [finiteActiveRows]

private theorem exists_positive_simplex {J : Finset (Fin n)} (hJ : J.Nonempty) :
    ∃ d ∈ supportedSimplex J, ∀ j ∈ J, 0 < d j := by
  classical
  let d : Vec n := fun j => if j ∈ J then 1 / (J.card : ℝ) else 0
  have hcard : 0 < (J.card : ℝ) := by exact_mod_cast (Finset.card_pos.2 hJ)
  have hdp (j : Fin n) (hj : j ∈ J) : 0 < d j := by
    simpa only [d, ite_eq_left hj] using div_pos one_pos hcard
  refine ⟨d, ⟨fun j => ?_, ?_, fun j hj => by simp [d, hj]⟩, hdp⟩
  · by_cases hj : j ∈ J
    · exact (hdp j hj).le
    · simp [d, hj]
  · unfold total d
    have he : Finset.univ.filter (fun i => i ∈ J) = J := by ext i; simp
    rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard.ne']

/-- The chosen weights have strictly positive finite-row directional scores.
The left derivative is needed only on rows where the initial slope is finite. -/
theorem exists_opening_weights {z : Family n} (hz : centralInput z) (hn : 3 ≤ n)
    (hactive : (activeRows z).Nonempty) :
    ∃ (c l b : Vec n), c ∈ supportedSimplex (activeRows z) ∧
      (∀ i ∈ activeRows z, 0 < c i) ∧
      (∀ i, 0 ≤ b i ∧ HasDerivWithinAt (z i) (b i) (Iio 1) 1) ∧
      (∀ i ∈ finiteActiveRows z, HasDerivWithinAt (z i) (l i) (Ioi 0) 0) ∧
      (∀ i ∈ finiteActiveRows z,
        0 < directionGradient (fun j => phi (z j 0) * l j) (fun j => phi (z j 1) * b j) c i) := by
  classical
  let J := activeRows z
  let F := finiteActiveRows z
  have hsub : F ⊆ J := fun _ hi => (mem_finiteActiveRows.1 hi).1
  have hzactive (i : Fin n) (hi : i ∈ J) : z i 0 < z i 1 := by
    have h := mem_activeRows.1 hi
    rw [lowerRank_eq_total_sub] at h
    have hlt : endpoint z i < survival z i 0 := by linarith [hz.2.1]
    exact neg_lt_neg_iff.1 (strictMono_Phi.lt_iff_lt.1 hlt)
  have hL (i : Fin n) (hi : i ∈ F) : ∃ l > 0, HasDerivWithinAt (z i) l (Ioi 0) 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, z i x ≤ z i 0 + l * x :=
    exists_leftSupportingSlope (hz.1 i).2.2 (mem_finiteActiveRows.1 hi).2 (hzactive i (hsub hi))
  choose l hlpos hlD hlLine using hL
  let L : Vec n := fun i => if hi : i ∈ F then l i hi else 0
  have hLpos (i : Fin n) (hi : i ∈ F) : 0 < L i := by
    simpa only [L, dite_eq_left hi] using hlpos i hi
  have hLD (i : Fin n) (hi : i ∈ F) : HasDerivWithinAt (z i) (L i) (Ioi 0) 0 := by
    simpa only [L, dite_eq_left hi] using hlD i hi
  have hLline (i : Fin n) (hi : i ∈ F) : ∀ x ∈ Icc (0 : ℝ) 1, z i x ≤ z i 0 + L i * x := by
    simpa only [L, dite_eq_left hi] using hlLine i hi
  choose b hb hbD hbLine using fun i => exists_rightSupportingSlope (hz.1 i).2.1 (hz.1 i).2.2
  obtain ⟨d, hd, hdpos⟩ := exists_positive_simplex hactive
  by_cases hf : F.Nonempty
  · obtain ⟨c, hc, hcmin⟩ := exists_directionQuadratic_minimizer hf
      (fun j => phi (z j 0) * L j) (fun j => phi (z j 1) * b j)
    rcases directionGradient_cases hc hcmin with hgood | hbad
    · obtain ⟨w, hw, hwpos, hWgood⟩ := exists_positive_supported_direction hsub hc hd hdpos hgood
      exact ⟨w, L, b, hw, hwpos, fun i => ⟨hb i, hbD i⟩, hLD, hWgood⟩
    · exact False.elim (not_nonpositive_directionGradient hz hn hc
        (fun i hi => mem_activeRows.1 (hsub hi)) hLpos hLline hb hbLine hbad)
  · refine ⟨d, L, b, hd, hdpos, fun i => ⟨hb i, hbD i⟩, hLD, fun i hi => ?_⟩
    exact False.elim (hf ⟨i, hi⟩)

end Basket
