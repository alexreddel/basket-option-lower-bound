import LeanProof.Proofs.CentralCoupling.ActiveConstraints.DirectionBounds
import LeanProof.Proofs.CentralCoupling.ActiveConstraints.LevelContinuity

/-! The finite active rows cannot all have nonpositive directional scores. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Basket

variable {n : ℕ}

/-- The bad alternative of the simplex minimization contradicts the mean equation,
given the left and right supporting slopes on the appropriate rows. -/
theorem not_nonpositive_directionGradient {z : Family n} (hz : centralInput z) (hn : 3 ≤ n)
    {J : Finset (Fin n)} {c l b : Vec n} (hc : c ∈ supportedSimplex J)
    (hactive : ∀ j ∈ J, survival z j 0 + lowerRank (endpoint z) j = 1)
    (hlpos : ∀ j ∈ J, 0 < l j)
    (hleft : ∀ j ∈ J, ∀ x ∈ Icc 0 1, z j x ≤ z j 0 + l j * x)
    (hbnonneg : ∀ j, 0 ≤ b j)
    (hright : ∀ j x, x ∈ Icc 0 1 → z j x ≤ z j 1 - b j * (1 - x))
    (hbad : ∀ j, 0 < c j →
      directionGradient (fun i => phi (z i 0) * l i) (fun i => phi (z i 1) * b i) c j ≤ 0) :
    False := by
  let p := endpoint z
  let u : Vec n := fun i => phi (z i 1) * b i * (1 - c i)
  let P := directionPath p u
  let V := directionVelocity p u
  let R : Family n := fun i => survivalLength (survival z i)
  let q (t : ℝ) (i : Fin n) := 1 - lowerRank (P t) i
  have hp (i : Fin n) : p i ∈ Ioo (0 : ℝ) 1 := Phi_mem_Ioo _
  have hP₀ : P 0 = p := directionPath_zero hp u
  have hu (i : Fin n) : 0 ≤ u i :=
    mul_nonneg (mul_nonneg (phi_pos _).le (hbnonneg i)) (sub_nonneg.mpr (supportedSimplex_le_one hc i))
  have hmove : ∃ i, 0 < u i :=
    exists_pos_endpoint_velocity hc (fun j hj => mul_pos (phi_pos _) (hlpos j hj)) hbad
  obtain ⟨T, ⟨hT, hstop⟩, _⟩ := exists_directionPath_stop (by omega : 2 ≤ n) hp hz.2.1 hu hmove
  have hmono : Monotone P := directionPath_mono p hu
  have hstrict := total_directionPath_strictMono p hu hmove
  have htop t (ht : t ∈ Ioo 0 T) : total (P t) < 1 := (hstrict ht.2).trans_eq hstop
  have hsupp {j : Fin n} (hj : 0 < c j) : j ∈ J := by
    by_contra h
    exact hj.ne' (hc.2.2 j h)
  have hR (i : Fin n) : ContinuousOn (R i) (Icc (P 0 i) (q 0 i)) := by
    rw [hP₀]
    exact continuousOn_survivalLength_score (hz.1 i).1 (hz.1 i).2.1 (hz.1 i).2.2 _
  have hqT (i : Fin n) : q T i = P T i := by
    unfold q
    rw [lowerRank_eq_total_sub, hstop]
    ring
  have hPbound (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin n) : P t i ∈ Icc (P 0 i) (q 0 i) := by
    refine ⟨hmono ht.1 i, (hmono ht.2 i).trans ?_⟩
    rw [← hqT]
    exact sub_le_sub_left (lowerRank_mono (hmono hT.le) i) 1
  have hqbound (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin n) : q t i ∈ Icc (P 0 i) (q 0 i) := by
    refine ⟨(hmono hT.le i).trans ?_, sub_le_sub_left (lowerRank_mono (hmono ht.1) i) 1⟩
    rw [← hqT]
    exact sub_le_sub_left (lowerRank_mono (hmono ht.2) i) 1
  have hcont : ContinuousOn (fun t => ∑ i, V t i * (R i (P t i) +
      ∑ j ∈ Finset.univ.erase i, R j (q t j))) (Icc 0 T) := by
    have hP (i : Fin n) : Continuous (fun t => P t i) :=
      (continuous_apply i).comp (continuous_directionPath p u)
    have hq (i : Fin n) : Continuous (fun t => q t i) := continuous_const.sub
      ((continuous_lowerRank i).comp (continuous_directionPath p u))
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      (continuous_directionVelocity p u i).continuousOn.mul
        (((hR i).comp (hP i).continuousOn (fun t ht => hPbound t ht i)).add
          (continuousOn_finsetSum (Finset.univ.erase i) fun j _ =>
            (hR j).comp (hq j).continuousOn (fun t ht => hqbound t ht j)))
  have hArea : (∑ i, ∫ v in P 0 i..q 0 i, R i v) = 1 - total (P 0) := by
    let := uniform01_probability
    have hi (i : Fin n) : (∫ v in P 0 i..q 0 i, R i v) =
        (∫ x, survival z i x ∂uniform01) - P 0 i := by
      have hb : P 0 i ≤ q 0 i := (hPbound 0 ⟨le_rfl, hT.le⟩ i).2
      have hC : ContinuousOn (survival z i) (Icc 0 1) :=
        continuous_Phi.comp_continuousOn (hz.1 i).1.neg
      have hI : Integrable (survival z i) uniform01 :=
        hC.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hlo : ∀ᵐ x ∂uniform01, P 0 i ≤ survival z i x := by
        rw [hP₀]
        filter_upwards [ae_rank_mem] with x hx
        exact strictMono_Phi.monotone (neg_le_neg
          ((hz.1 i).2.1 (Ioo_subset_Icc_self hx) (by norm_num) hx.2.le))
      have hhi : ∀ᵐ x ∂uniform01, survival z i x ≤ q 0 i := by
        filter_upwards [ae_rank_mem] with x hx
        have hx0 : survival z i x ≤ survival z i 0 :=
          strictMono_Phi.monotone (neg_le_neg
            ((hz.1 i).2.1 (by norm_num) (Ioo_subset_Icc_self hx) hx.1.le))
        have hslack := hz.2.2.1 i
        unfold q
        rw [hP₀, lowerRank_eq_total_sub]
        exact hx0.trans (by linarith)
      rw [← integral_survival_sub_eq_survivalLength hb (hI.sub (integrable_const _)) hlo hhi,
        integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul]
    simp_rw [hi, Finset.sum_sub_distrib, hz.2.2.2, total]
  have hpoint (t : ℝ) (ht : t ∈ Ioo 0 T) :
      total (V t) < ∑ i, V t i * (R i (P t i) + ∑ j ∈ Finset.univ.erase i, R j (q t j)) := by
    have hV (i : Fin n) : 0 ≤ V t i :=
      mul_nonneg (phi_pos _).le (div_nonneg (hu i) (phi_pos _).le)
    have hVpos (i : Fin n) (hi : 0 < u i) : 0 < V t i :=
      mul_pos (phi_pos _) (div_pos hi (phi_pos _))
    have hlen (i : Fin n) (hi : 0 < u i) :
        1 < R i (P t i) + ∑ j ∈ Finset.univ.erase i, R j (q t j) := by
      have hb : 0 < b i := by
        by_contra! h
        have hz : b i = 0 := h.antisymm (hbnonneg i)
        simp [u, hz] at hi
      have hci : c i < 1 := by
        by_contra! h
        have hz : c i = 1 := (supportedSimplex_le_one hc i).antisymm h
        simp [u, hz] at hi
      have hUp := survivalLength_directionPath_upper i hci.le hb (hright i) ht.1.le
      have hlower (j : Fin n) (hj : 0 < c j) : t * c j < R j (q t j) := by
        have hJs := hsupp hj
        apply survivalLength_directionPath_lower hn (hz.1 j).1 (hz.1 j).2.1
          (hactive j hJs) hu (hlpos j hJs) hj ht.1 (htop t ht) (hleft j hJs)
        have h := hbad j hj
        change phi (z j 0) * l j * c j - lowerRank u j ≤ 0 at h
        nlinarith
      obtain ⟨j, hji, hjpos⟩ := exists_other_pos_direction_coordinate hc hci
      have hsum : (∑ j ∈ Finset.univ.erase i, t * c j) <
          ∑ j ∈ Finset.univ.erase i, R j (q t j) := by
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hlower j hjpos⟩
        rcases (hc.1 k).eq_or_lt with h | h
        · rw [← h, mul_zero]
          unfold R survivalLength
          exact ENNReal.toReal_nonneg
        · exact (hlower k h).le
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)] at hsum
      change t * (total c - c i) < _ at hsum
      rw [hc.2.1] at hsum
      change 1 - (1 - c i) * t ≤ R i (P t i) at hUp
      linarith
    unfold total
    apply Finset.sum_lt_sum
    · intro i _
      rcases (hu i).eq_or_lt with h | h
      · have hzero : V t i = 0 := by simp [V, directionVelocity, ← h]
        rw [hzero, zero_mul]
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hlen i h).le (hV i)
    · obtain ⟨i, hi⟩ := hmove
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simpa only [mul_one] using mul_lt_mul_of_pos_left (hlen i hi) (hVpos i hi)
  exact not_strict_movingSurvivalLengths hT (hmono.monotoneOn _) hstop
    (fun t _ i => directionPath_hasDerivAt p u t i)
    (fun i => (continuous_directionVelocity p u i).continuousOn) hR hArea hcont hpoint

end Basket
