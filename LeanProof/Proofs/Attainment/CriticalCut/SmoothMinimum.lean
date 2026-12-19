import LeanProof.Proofs.Attainment.CriticalCut.Minimum
import LeanProof.Proofs.Attainment.Smoothing

/-! Critical cuts for the paper's smooth score quantiles. -/

noncomputable section
open Set Filter
open scoped Topology

namespace Basket

theorem exists_criticalStrike_of_smoothScore {n : ℕ} {Q : Family n}
    (hQ : rankInput Q) (hn : 3 ≤ n) (hG : ∀ i, smoothScore (Q i ∘ Phi)) :
    ∃ p : Vec n, interiorCuts p ∧
      (∀ q, feasible q → total q < 1 → middleAverage Q p ≤ middleAverage Q q) ∧
      (∀ i, tailLevel Q p i = middleAverage Q p) := by
  let d (i : Fin n) (u : ℝ) := deriv (Q i ∘ Phi) (Z u) * (phi (Z u))⁻¹
  refine exists_criticalStrike hQ hn d ?_ ?_ ?_
  · intro i u hu
    have hdif : DifferentiableAt ℝ (Q i ∘ Phi) (Z u) :=
      (hG i).1.differentiable (by norm_num) _
    have hd := hdif.hasDerivAt.comp u (hasDerivAt_Z hu)
    refine ⟨?_, mul_pos ((hG i).2.1 _) (inv_pos.mpr (phi_pos _))⟩
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact congrArg (Q i) (Phi_Z hv).symm
  · intro i
    obtain ⟨c, hc⟩ := (hG i).2.2.2.1
    refine ⟨c, fun u hu => ?_⟩
    have he := hc (mem_range_self (Z u))
    simpa only [Function.comp_apply, Phi_Z hu] using he
  · intro i M
    have hev := (hG i).2.2.2.2.eventually (eventually_ge_atTop M)
    obtain ⟨z, hz⟩ := hev.exists
    exact ⟨Phi z, Phi_mem_Ioo z, hz⟩

end Basket
