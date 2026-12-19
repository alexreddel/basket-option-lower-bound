# Least sums in convex order and sharp lower bounds for basket options

[![Lean build](https://github.com/alexreddel/basket-option-lower-bound/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/alexreddel/basket-option-lower-bound/actions/workflows/lean.yml)

[Paper (PDF)](paper/basket-option-lower-bound.pdf) · [Main theorems in Lean](LeanProof/MainTheorems.lean) · [Definitions](LeanProof/Definitions.lean) · [Proof guide](LeanProof/README.md) · [Numerical example](numerics/README.md)

## The problem

A European basket call pays the amount by which the value of a basket of stocks at expiry exceeds a given strike, or zero if the basket is below the strike. Suppose we know the individual risk-neutral distributions of the stocks and leave their dependence unrestricted. What is the cheapest possible basket call?

Let $X_1,\ldots,X_n$ be the terminal stock prices for $n\ge1$, with marginal distributions $F_1,\ldots,F_n$ and finite absolute first moments. Write $w_i\ge0$ for the basket weights, $K$ for the strike, $T$ for the time to expiry and $r$ for the constant risk-free rate. The lowest possible price is

```math
C_{\min}(K)=e^{-rT}\min_{\pi\in\Pi(F_1,\ldots,F_n)}
\mathbb E_\pi\left[\max\left(\sum_{i=1}^n w_iX_i-K,0\right)\right],
```

where $\Pi(F_1,\ldots,F_n)$ is the set of all joint distributions with the prescribed marginals. For any integrable marginals the minimum exists, by weak compactness and lower semicontinuity of the expected payoff.

For example, take two stocks worth &#36;100 each today, with equal risk-neutral probabilities of doubling or falling to zero by expiry. At zero interest rates and with no dividends, a call on their sum with strike &#36;200 is worth &#36;100 if the stocks always move together, and &#36;0 if they always move in opposite directions. The lowest possible price is therefore zero.

## Main results

### Finite-dimensional maximisation

Let $Q_i$ denote the quantile function of $F_i$, and $\Phi$ the standard normal CDF. For arbitrary integrable marginals,

```math
\begin{aligned}
C_{\min}(K)&\ge e^{-rT}B(K),\\
B(K)&=\max_{\substack{p_i\ge0\\\sum_i p_i\le1}}
\left\{
\sum_{i=1}^n w_i\left[\mathbb E[X_i]-
\int_{\sum_j p_j-p_i}^{1-p_i}Q_i(u)\,du\right]
-K\sum_i p_i
\right\}.
\end{aligned}
```

The maximum exists. If $Q_i\circ\Phi$ is convex for every $i$, $C_{\min}(K)=e^{-rT}B(K)$ for every strike. This condition holds for lognormal and Gamma distributions, with arbitrary individual parameters. The lognormal case is formalised in Lean. [Theorem](LeanProof/MainTheorems.lean#L39-L54)

### Algorithm

Under the same convexity condition, suppose $n\ge2$, the holdings $w_iX_i$ are nonnegative and their means are bounded by $A$. The threshold algorithm computes the minimum expected payoff (before discounting) to absolute accuracy $\varepsilon>0$ in at most $n(\lfloor 2A/\varepsilon\rfloor+1)$ evaluations.

The total cost is at most $128(1+A/\varepsilon)n^2$ arithmetic operations, hence $O(n^2)$ for fixed $A$ and $\varepsilon$. This counts scalar arithmetic, comparisons and marginal oracle evaluations at unit cost. Bit complexity and actual floating-point runtime depend on the cost of those operations.

For integrable holdings satisfying the convexity condition, choose a probability floor $\eta>0$ with $s=n\eta<1$ and set $c=(n-1)\eta$. After at most $k\ge1$ evaluations the algorithm returns lower and upper bounds on the unrestricted minimum expected payoff, with width at most

```math
\frac{1}{k}\sum_i w_i\left[\int_c^1Q_i(u)\,du-(1-c)Q_i(c)\right]
+\max(K,0)s+\sum_i w_i\int_0^s\max(-Q_i(u),0)\,du.
```

[Theorem](LeanProof/MainTheorems.lean#L56-L75) · [Costed implementation](LeanProof/Algorithm/Costed.lean) · [Accuracy proof](LeanProof/Algorithm/Accuracy.lean)

### Arbitrary integrable marginals

For arbitrary integrable marginal distributions,

```math
C_{\min}(K)=e^{-rT}\left\{
\sum_i w_i\mathbb E[X_i]-K+
\max_{a_1,\ldots,a_n,d}
\left[d-\sum_i\mathbb E[a_i(w_iX_i)]\right]\right\},
```

where each $a_i$ is nondecreasing, 1-Lipschitz and satisfies $a_i(0)=0$. The real number $d$ must satisfy $d\le\sum_i a_i(x_i)$ whenever $\sum_i x_i=K$. Both the minimum over joint distributions and the variational maximum are attained for every strike. [Theorem](LeanProof/MainTheorems.lean#L77-L90)

### Least sum in convex order

Under the convexity condition on $Q_i\circ\Phi$, the same joint distribution minimises the basket call price at every strike. In fact, its weighted sum $S^\star$ satisfies

```math
\mathbb E[f(S^\star)]\le \mathbb E[f(S)]
```

for every attainable sum $S$ and every convex function $f$ integrable under both laws. The distribution of $S^\star$ is unique and satisfies $\Pr(S^\star\le K)=1+B'_+(K)$, where $B'_+$ is the right derivative. [Theorem](LeanProof/MainTheorems.lean#L21-L37)

### Lognormal marginals

If $\log X_i\sim N(\mu_i,\sigma_i^2)$, with $\sigma_i>0$, the finite-dimensional formula becomes

```math
\begin{aligned}
C_{\min}(K)= e^{-rT}
\max_{\substack{p_i\ge0\\\sum_i p_i\le1}}
\left\{
\sum_{i=1}^n w_i e^{\mu_i+\sigma_i^2/2}
\bigl[\Phi(\Phi^{-1}(p_i)+\sigma_i)
+\Phi(\Phi^{-1}(\sum_j p_j-p_i)-\sigma_i)\bigr]
-K\sum_i p_i
\right\}.
\end{aligned}
```

Here $\mu_i$ and $\sigma_i$ are the mean and standard deviation of the terminal log price. In a Black–Scholes model $\sigma_i$ is the annualised volatility multiplied by $\sqrt T$. Interpret $\Phi(\Phi^{-1}(u)+a)$ as 0 at $u=0$ and 1 at $u=1$ for finite $a$. [Corollary](LeanProof/MainTheorems.lean#L92-L111)

## Numerical example

Abou Daya, Bernard and Vanduffel (2026) obtain bounds of 0.32733 and 0.32737 on the minimum call price for a basket of six lognormal stocks at strike 100. For the same basket the formula above gives the certified interval

```math
[0.32732971521880621949,\ 0.32732971521880621950].
```

This is consistent with their bounds, which are rounded to five decimal places. The computed cut probabilities are floor-restricted approximations. The interval encloses the unrestricted minimum, including the error from the floor. [Their Table 3, p. 22](https://arxiv.org/pdf/2611.26119#page=22) · [Numerical results and reproduction](numerics/README.md)

## Lean formalisation and verification

The main statements are in [MainTheorems.lean](LeanProof/MainTheorems.lean), with definitions in [Definitions.lean](LeanProof/Definitions.lean). See the [proof guide](LeanProof/README.md) for the supporting proofs and examples.

The project uses Lean 4.36.0 and Mathlib. To build the library (including the examples), install Elan and run

```sh
lake exe cache get
lake build
```

All five principal theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The [GitHub Actions workflow](.github/workflows/lean.yml) builds the library and reports the axiom dependencies.

```sh
lake env lean --stdin <<'LEAN'
import LeanProof.MainTheorems

#print axioms Basket.least_sum_in_convex_order
#print axioms Basket.sharp_basket_call_price
#print axioms Basket.convex_basket_algorithms
#print axioms Basket.arbitrary_marginals_exact_maximum
#print axioms Basket.sharp_lognormal_basket_call_price
LEAN
```

## Acknowledgement

This is a research project of Alex Reddel. ChatGPT and Codex were used extensively to develop the mathematical arguments, formalise the proofs in Lean and implement the numerical calculations. ChatGPT wrote the manuscript.

[Apache License, Version 2.0](LICENSE).
