# Lean formalisation

Start with [MainTheorems.lean](MainTheorems.lean) for the principal formal results and [Definitions.lean](Definitions.lean) for their mathematical notation. The [paper](../paper/basket-option-lower-bound.pdf) explains the results and proofs in ordinary mathematical language.

## Main theorems

| Result | Lean statement |
| --- | --- |
| Least sum in convex order | [`least_sum_in_convex_order`](MainTheorems.lean#L21-L37) |
| Finite-dimensional sharp basket price | [`sharp_basket_call_price`](MainTheorems.lean#L39-L54) |
| Algorithm at fixed numerical accuracy | [`convex_basket_algorithms`](MainTheorems.lean#L56-L75) |
| Variational maximum for arbitrary marginals | [`arbitrary_marginals_exact_maximum`](MainTheorems.lean#L77-L90) |
| Explicit lognormal pricing corollary | [`sharp_lognormal_basket_call_price`](MainTheorems.lean#L92-L111) |

The theorem statements give the expected payoff and optimisation objectives explicitly. The hypotheses are measurable, nondecreasing, integrable quantiles, with the additional normal-scale convexity assumption where required.

## Supporting proofs

The central probability argument follows Sections 2–4 of the paper.

| Topic | Source |
| --- | --- |
| Universal cut lower bound and attainment of the cut maximum | [LowerBound](Proofs/Ranks/LowerBound.lean), [UniformRanks](Proofs/Ranks/UniformRanks.lean) |
| Convexity of adding probabilities on the normal scale | [Addition](Proofs/Gaussian/Addition.lean), [FiniteAddition](Proofs/Gaussian/FiniteAddition.lean) |
| Central constant-sum coupling | [Central coupling theorem](Proofs/CentralCoupling/Theorem.lean) |
| Critical middle intervals | [Average](Proofs/Attainment/CriticalCut/Average.lean), [Minimum](Proofs/Attainment/CriticalCut/Minimum.lean), [CentralLaw](Proofs/Attainment/CriticalCut/CentralLaw.lean) |
| Tail curves and the outer coupling | [Tails](Proofs/Attainment/Tails/), [Assembly](Proofs/Attainment/Assembly.lean) |
| Simultaneous attainment for general marginals | [Smoothing](Proofs/Attainment/Smoothing.lean), [Approximation](Proofs/Attainment/Approximation.lean), [Simultaneous](Proofs/Attainment/Simultaneous.lean) |
| Convex order, uniqueness of the least sum and its distribution | [LeastSum](Proofs/ConvexOrder/LeastSum.lean) |
| Arbitrary-marginal functional duality and attainment | [ContinuousDual](Proofs/Duality/ContinuousDual.lean), [Sharp](Proofs/Duality/Sharp.lean) |
| Threshold iteration and probability-grid search | [Threshold](Algorithm/Threshold.lean), [Floor](Algorithm/Floor.lean), [Convergence](Algorithm/Convergence.lean), [Accuracy](Algorithm/Accuracy.lean), [Costed](Algorithm/Costed.lean), [Grid](Algorithm/Grid.lean) |
| Basket pricing and lognormal quantile integrals | [BasketPricing](Proofs/Finance/BasketPricing.lean), [LognormalMarginals](Proofs/Finance/LognormalMarginals.lean), [LognormalPricing](Proofs/Finance/LognormalPricing.lean) |

### Central coupling

The central lemma is the most technical part of the proof. It reformulates the constant-sum problem as minimising an expected put payoff at one, then excludes a positive maximum over admissible marginal families.

- [Put minimum](Proofs/CentralCoupling/PutMinimum.lean) defines the compact coupling problem.
- [Marginals](Proofs/CentralCoupling/Marginals/) covers survival functions, the vertex decomposition and continuity of the put minimum.
- [Compactness](Proofs/CentralCoupling/Compactness/) handles limits of score profiles and dimension reduction.
- [Strict constraints](Proofs/CentralCoupling/StrictConstraints/) proves the second-order perturbation for strict endpoint inequalities.
- [Active constraints](Proofs/CentralCoupling/ActiveConstraints/) proves the contraction argument for tight endpoint inequalities.

The final proof is [Theorem.lean](Proofs/CentralCoupling/Theorem.lean).

## Further results and examples

- The least-sum proof also gives the theorem for [prescribed probability marginals](Proofs/ConvexOrder/LeastSum.lean#L109) via their generalised quantiles and [recovers the distribution](Proofs/ConvexOrder/LeastSum.lean#L87) from the right derivative of the call curve.
- The [discounted put bound](Proofs/Finance/BasketPricing.lean#L74) is $e^{-rT}(B(K)+K-M)$, where $M$ and $B$ use the weighted holding quantiles. The same coupling [minimises upper expected shortfall](Proofs/Finance/BasketPricing.lean#L27) and [maximises expected concave utility](Proofs/Finance/BasketPricing.lean#L18) when the expectations are defined.
- [Normal.lean](Examples/Normal.lean) gives a constant-sum coupling of two normal marginals with equal variance. Their least sum is the point mass at the sum of their means, giving the call payoff $\max(\mu_1+\mu_2-K,0)$.
- [Bernoulli.lean](Examples/Bernoulli.lean) shows that the universal finite-dimensional bound can be strictly below the true minimum. Three fair Bernoulli marginals at strike $3/2$ have cut maximum zero and minimum expected payoff $1/4$.
- [Converse.lean](Examples/Converse.lean) characterises normal-scale convexity by sharpness against every lognormal second marginal at every positive strike.

## Verification

See the [repository README](../README.md#lean-formalisation-and-verification) for the standard build and axiom audit commands. The threshold iteration, floor error, convergence and bracket correctness are formalised in Lean. [Costed.lean](Algorithm/Costed.lean) executes each scalar operation and marginal oracle call in a cost-accumulating monad. Its proofs establish equality with the mathematical threshold step and bracket, a per-iteration upper bound of $16n+13$, and a complete bound of $12n+23+k(16n+13)$ for the fixed-accuracy evaluator with iteration limit $k$. The principal theorem combines these with convergence to bound the accumulated cost by $128(1+A/\varepsilon)n^2$ under the normal-scale convexity, nonnegativity and mean-bound assumptions. Integer floor, scalar comparisons and the full integrated marginal mean are included in the unit-cost model. Vector storage and structural recursion are bookkeeping. This is an exact-real arithmetic bound, with bit complexity and floating-point runtime outside the model. The separate grid approximation is also formalised. The Gamma convexity and homogeneous cutoff arguments are proved in the manuscript.
