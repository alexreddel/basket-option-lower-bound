import LeanProof.Proofs.CentralCoupling.Compactness.Maximum
import LeanProof.Proofs.CentralCoupling.ActiveConstraints.Maximum
import LeanProof.Proofs.CentralCoupling.ActiveConstraints.Opening
import LeanProof.Proofs.CentralCoupling.StrictConstraints.MeanCorrection

/-! Constant-sum central coupling via the two perturbation arguments. -/

noncomputable section

namespace Basket

/-- The conditional marginals in Lemma C admit a common constant-sum coupling. -/
theorem lemmaC : LemmaC := by
  apply lemmaC_of_nonpositive_central_maxima
  intro n hn z hz hmax
  by_cases hs : ∀ i, survival z i 0 + (total (endpoint z) - endpoint z i) < 1
  · exact (centralError_eq_zero_of_strict_slack_max hz (by omega) hs hmax).le
  · push_neg at hs
    obtain ⟨i, hi⟩ := hs
    have he := (hz.2.2.1 i).antisymm hi
    have hactive : (activeRows z).Nonempty :=
      ⟨i, mem_activeRows.mpr (by simpa [lowerRank_eq_total_sub] using he)⟩
    obtain ⟨c, hc⟩ := exists_contractOpening hz hn hactive
    exact centralError_nonpos_of_max_of_opening hz (by omega) hc hmax

end Basket
