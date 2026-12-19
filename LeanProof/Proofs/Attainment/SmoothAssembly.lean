import LeanProof.Proofs.Attainment.CriticalCut.CentralLaw
import LeanProof.Proofs.Attainment.Tails.OuterLaw
import LeanProof.Proofs.Attainment.CriticalCut.SmoothMinimum
import LeanProof.Proofs.Attainment.Tails.InitialCut

/-! Smooth simultaneous attainment from the constant-sum lemma. -/

noncomputable section
open MeasureTheory Set Filter

namespace Basket

variable {n : ℕ}

private theorem continuousOn_rank_of_smooth {Q : Family n}
    (hG : ∀ i, smoothScore (Q i ∘ Phi)) (i : Fin n) :
    ContinuousOn (Q i) (Ioo (0 : ℝ) 1) := by
  have hZ : ContinuousOn Z (Ioo (0 : ℝ) 1) :=
    fun _ hu => (continuousAt_Z hu).continuousWithinAt
  exact ((hG i).1.continuous.comp_continuousOn hZ).congr
    (fun _ hu => congrArg (Q i) (Phi_Z hu).symm)

private theorem scoreConvex_of_smooth {Q : Family n}
    (hG : ∀ i, smoothScore (Q i ∘ Phi)) : scoreConvex Q :=
  fun i => (hG i).2.2.1.convexOn

/-- The smooth construction obtains one rank law for all strikes from C. -/
theorem rankExact_smooth_of_lemmaC (hC : LemmaC) (hn : 3 ≤ n)
    {Q : Family n} (hQ : rankInput Q) (hG : ∀ i, smoothScore (Q i ∘ Phi)) :
    RankExact Q := by
  have hn₀ : 0 < n := by omega
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨top, htop, hmin, hlevels⟩ := exists_criticalStrike_of_smoothScore hQ hn hG
  let a := middleAverage Q top
  have hQcont := continuousOn_rank_of_smooth hG
  have hQconv := scoreConvex_of_smooth hG
  have hBot (i : Fin n) : ∃ B, ∀ u ∈ Ioo 0 1, B ≤ Q i u := by
    obtain ⟨B, hB⟩ := (hG i).2.2.2.1
    refine ⟨B, fun u hu => ?_⟩
    have he := hB (mem_range_self (Z u))
    simpa only [Function.comp_apply, Phi_Z hu] using he
  choose B hB using hBot
  have hdiv (i : Fin n) (K : ℝ) : ∃ δ > 0, ∀ u ∈ Ioo 0 δ, K < Q i (1 - u) := by
    obtain ⟨z, hz⟩ := ((hG i).2.2.2.2.eventually (eventually_gt_atTop K)).exists
    refine ⟨1 - Phi z, sub_pos.mpr (Phi_lt_one _), fun u hu => ?_⟩
    have hu' : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2, Phi_pos z], by linarith [hu.1]⟩
    exact hz.trans ((strictMonoOn_rank_of_smooth hG i) (Phi_mem_Ioo z) hu' (by linarith [hu.2]))
  have htopA : top ∈ tailFeasible (tailLevel Q) top a :=
    ⟨⟨htop.1, le_rfl⟩, fun i => (hlevels i).le⟩
  obtain ⟨p, hp, hpc, hpz, hptight, hpanti⟩ :=
    exists_continuous_tailCurve hn htop.2 hQcont hQconv (fun i => (hQ i).2.1) B hB hdiv htopA
  have hp0 : p a = top :=
    eq_critical_of_tailFeasible hQ hQcont (fun i => (hG i).2.2.1) hn htop hmin hlevels
      (hp a self_mem_Ici).1
  have hCurve : TailRankCurve p a :=
    ⟨fun s hs => (hp s hs).1.1.1, hpc, hpz, hpanti⟩
  have hBounds := interiorCuts_rank_bounds hn₂ htop
  have hMass : (∑ i, ∫ u in Ioo (lowerRank top i) (1 - top i), Q i u) =
      a * (1 - total top) := by
    change middleMass Q top = a * (1 - total top)
    exact (div_eq_iff (sub_ne_zero.mpr htop.2.ne')).mp rfl
  have hInput := centralInput_middleScore hQ hG (fun i => (hBounds i).1)
    (fun i => (hBounds i).2) htop.2 hlevels hMass hn₀
  obtain ⟨μ, _, hMiddle, hSum⟩ := exists_middleRank_measure hQ hG (fun i => (hBounds i).1)
    (fun i => (hBounds i).2) htop.2 hlevels (hC n hn₀ _ hInput)
  have ht : total (p a) < 1 := hp0 ▸ htop.2
  apply rankExact_of_middle_outer hQ hn₀ (interiorCuts_feasible htop) μ (outerCubeLaw p a)
    hMiddle (fun i => by simpa only [hp0] using outerCubeLaw_marginal hCurve hn₂ ht i)
    hSum (outerCubeLaw_sum_ge hCurve hQ hptight hn₂ ht)
  intro K hK
  have hBox := (hp K hK).1.1
  refine ⟨p K, ⟨fun i => (hBox.1 i).le, ?_⟩, hBox.2,
    fun i => outerCubeLaw_exercise hCurve hQ hptight hn₂ ht hK i⟩
  exact (Finset.sum_le_sum fun i _ => hBox.2 i).trans htop.2.le

end Basket
