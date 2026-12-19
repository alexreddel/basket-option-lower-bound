import LeanProof.Proofs.Attainment.Approximation
import LeanProof.Proofs.Ranks.LowerBound
import LeanProof.Proofs.Ranks.SmallDimension
import LeanProof.Proofs.Attainment.Smoothing
import LeanProof.Proofs.Attainment.SmoothAssembly

/-! The reduction from smooth higher-dimensional attainment
to the full statement with one minimizing law for every strike. -/

noncomputable section
open MeasureTheory Set

namespace Basket

/-- The remaining smooth case needed by the general approximation argument. -/
def SmoothAttainment : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ Q : Family n, rankInput Q →
    (∀ i, smoothScore (Q i ∘ Phi)) → RankExact Q

theorem theoremA_of_smoothAttainment (hSmooth : SmoothAttainment) : TheoremA := by
  intro n hn Q hQ hcv
  by_cases h1 : n = 1
  · subst n
    exact one_holding hQ
  by_cases h2 : n = 2
  · subst n
    exact two_holdings hQ hcv
  have hn' : 3 ≤ n := by omega
  obtain ⟨Qs, hQs, hSmoothQs, hL1⟩ := exists_smooth_approximation hQ hcv
  apply simultaneous_of_rankExact hQ (lowerBound n hn Q hQ)
  exact rankExact_of_l1_approx hQ hQs hL1 (fun m => lowerBound n hn (Qs m) (hQs m))
    (fun m => hSmooth n hn' (Qs m) (hQs m) (hSmoothQs m))


/-- Theorem A follows from the paper's constant-sum coupling lemma. -/
theorem theoremA_of_lemmaC (hC : LemmaC) : TheoremA :=
  theoremA_of_smoothAttainment fun _ hn _ hQ hG => rankExact_smooth_of_lemmaC hC hn hQ hG

end Basket
