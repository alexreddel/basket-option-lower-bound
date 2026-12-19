import LeanProof.Proofs.CentralCoupling.ActiveConstraints.OpeningWeights
import LeanProof.Proofs.CentralCoupling.ActiveConstraints.OpeningSlopes
import LeanProof.Proofs.CentralCoupling.ActiveConstraints.Contraction

/-! The chosen weights open every active endpoint constraint. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Basket

variable {n : ℕ}

private theorem contracted_slack_rate {z : Family n} {c : Cube n} {t : ℝ} (ht : t ≠ 0)
    (j : Fin n) :
    1 - survival (contractedScore z c t) j 0 - lowerRank (endpoint (contractedScore z c t)) j =
      (1 - survival z j 0 - lowerRank (endpoint z) j) +
      t * (initialSurvivalRate (z j) (c j : ℝ) t -
        lowerRank (fun i => terminalSurvivalRate (z i) (c i : ℝ) t) j) := by
  have hE (i : Fin n) : t * terminalSurvivalRate (z i) (c i : ℝ) t =
      endpoint (contractedScore z c t) i - endpoint z i := by
    rw [terminalSurvivalRate, ← mul_div_assoc, mul_div_cancel_left₀ _ ht]
    unfold endpoint survival contractedScore
    have he : 1 - t * (1 - (c i : ℝ)) = t * (c i : ℝ) + (1 - t) * 1 := by ring
    rw [he]
  have hA : t * initialSurvivalRate (z j) (c j : ℝ) t =
      survival z j 0 - survival (contractedScore z c t) j 0 := by
    rw [initialSurvivalRate, ← mul_div_assoc, mul_div_cancel_left₀ _ ht]
    simp [survival, contractedScore]
  have hsum : t * lowerRank (fun i => terminalSurvivalRate (z i) (c i : ℝ) t) j =
      lowerRank (endpoint (contractedScore z c t)) j - lowerRank (endpoint z) j := by
    unfold lowerRank
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hE i
  rw [mul_sub, hsum, hA]
  ring

/-- If any endpoint constraint is active, there is a contraction whose slacks
are eventually bounded below by one positive multiple of the contraction time. -/
theorem exists_contractOpening {z : Family n} (hz : centralInput z) (hn : 3 ≤ n)
    (hactive : (activeRows z).Nonempty) : ∃ c : Cube n, ContractOpening z c := by
  classical
  obtain ⟨c, l, b, hc, hcpos, hbD, hlD, hgood⟩ := exists_opening_weights hz hn hactive
  let w : Cube n := fun i => ⟨c i, hc.1 i, supportedSimplex_le_one hc i⟩
  let A (t : ℝ) (i : Fin n) := initialSurvivalRate (z i) (c i) t
  let E (t : ℝ) (i : Fin n) := terminalSurvivalRate (z i) (c i) t
  let B : Vec n := fun i => phi (z i 1) * b i * (1 - c i)
  let S (t : ℝ) (i : Fin n) :=
    1 - survival (contractedScore z w t) i 0 - lowerRank (endpoint (contractedScore z w t)) i
  let s : Vec n := fun i => 1 - survival z i 0 - lowerRank (endpoint z) i
  have hS (t : ℝ) (ht : 0 < t) (i : Fin n) : S t i = s i + t * (A t i - lowerRank (E t) i) :=
    contracted_slack_rate ht.ne' i
  have hE : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 B) :=
    tendsto_pi_nhds.2 fun i => tendsto_terminalSurvivalRate (supportedSimplex_le_one hc i) (hbD i).2
  have hQ (i : Fin n) :
      Tendsto (fun t => lowerRank (E t) i) (𝓝[>] (0 : ℝ)) (𝓝 (lowerRank B i)) :=
    ((continuous_lowerRank i).continuousAt : ContinuousAt (fun p => lowerRank p i) B).tendsto.comp hE
  have hpositiveTime : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hrow (i : Fin n) : ∃ δ > 0, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), δ * t ≤ S t i := by
    by_cases ha : i ∈ activeRows z
    · have hs : s i = 0 := by
        have he := mem_activeRows.1 ha
        dsimp [s]
        linarith
      by_cases hf : i ∈ finiteActiveRows z
      · let D := directionGradient (fun j => phi (z j 0) * l j) (fun j => phi (z j 1) * b j) c i
        have hD : 0 < D := hgood i hf
        have hA : Tendsto (fun t => A t i) (𝓝[>] (0 : ℝ)) (𝓝 (phi (z i 0) * l i * c i)) :=
          tendsto_initialSurvivalRate (hcpos i ha) (hlD i hf)
        have hDlim : Tendsto (fun t => A t i - lowerRank (E t) i) (𝓝[>] (0 : ℝ)) (𝓝 D) :=
          hA.sub (hQ i)
        refine ⟨D / 2, half_pos hD, ?_⟩
        filter_upwards [hpositiveTime, hDlim.eventually_const_lt (half_lt_self hD)] with t ht hlt
        rw [hS t ht i, hs, zero_add, mul_comm (D / 2)]
        exact mul_le_mul_of_nonneg_left hlt.le ht.le
      · have hinf : ¬ BddAbove (slope (z i) 0 '' Ioo (0 : ℝ) 1) :=
          fun h => hf (mem_finiteActiveRows.2 ⟨ha, h⟩)
        have hA : Tendsto (fun t => A t i) (𝓝[>] (0 : ℝ)) atTop :=
          tendsto_initialSurvivalRate_of_unbounded (hcpos i ha) (supportedSimplex_le_one hc i)
            (hz.1 i).2.1 (hz.1 i).2.2 hinf
        have hlarge := (tendsto_atTop.1 hA) (lowerRank B i + 2)
        have hQsmall := (hQ i).eventually_lt_const (lt_add_one (lowerRank B i))
        refine ⟨1, zero_lt_one, ?_⟩
        filter_upwards [hpositiveTime, hlarge, hQsmall] with t ht h₁ h₂
        rw [hS t ht i, hs, zero_add, one_mul]
        exact le_mul_of_one_le_right ht.le (by linarith)
    · have hci : c i = 0 := hc.2.2 i ha
      have hnot := hz.2.2.1 i
      rw [← lowerRank_eq_total_sub] at hnot
      have hlt : survival z i 0 + lowerRank (endpoint z) i < 1 :=
        hnot.lt_of_ne fun h => ha (mem_activeRows.2 h)
      have hs : 0 < s i := by dsimp [s]; linarith
      have hAQ (t : ℝ) : A t i = 0 := by simp [A, initialSurvivalRate, hci]
      have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (lowerRank (E t) i + 1) < s i := by
        have ht := hid.mul ((hQ i).add_const 1)
        rw [zero_mul] at ht
        exact ht.eventually_lt_const hs
      refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [hpositiveTime, hsmall] with t ht hx
      rw [hS t ht i, hAQ, zero_sub, one_mul]
      linarith
  choose δ hδ hnear using hrow
  let L := Finset.univ.image δ
  have hL : L.Nonempty := by
    let := Fin.pos_iff_nonempty.1 (by omega : 0 < n)
    exact Finset.univ_nonempty.image δ
  let d := L.min' hL
  have hmem : d ∈ L := Finset.min'_mem _ _
  have hd : 0 < d := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem
    rw [← hi]
    exact hδ i
  have hle (i : Fin n) : d ≤ δ i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨w, hc.2.1, fun i hi => ?_, d, hd, ?_⟩
  · apply hc.2.2 i
    intro h
    have he := mem_activeRows.1 h
    rw [lowerRank_eq_total_sub] at he
    exact hi.ne he
  · filter_upwards [hpositiveTime, eventually_all.2 hnear] with t ht hN i
    rw [← lowerRank_eq_total_sub]
    exact (mul_le_mul_of_nonneg_right (hle i) ht.le).trans (hN i)

end Basket
