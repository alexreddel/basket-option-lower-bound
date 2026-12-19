# Six-stock benchmark

This reproduces Example 2 of [Abou Daya, Bernard and Vanduffel (2026), *Feasible sub-replicating portfolios for basket options via the block rearrangement algorithm*](https://arxiv.org/pdf/2611.26119#page=22), using the marginal inputs in Table 1 and the published bounds in Table 3 (p. 22).

All six stocks have spot price of 100 dollars, weight $1/6$, maturity $T=0.5$ years and annualised volatilities of 91.5%, 75.5%, 82.5%, 35.5%, 20% and 15%, respectively. The basket forward is 100 dollars and the comparison uses a discount factor of one, as in their example.

## Results

| Strike | Published lower bound | Published upper bound | Computed minimum |
| ---: | ---: | ---: | ---: |
| 100 | 0.32733 | 0.32737 | **0.3273297152** |
| 110 | 0.14114 | 0.14114 | 0.1411424752 |
| 120 | 0.06983 | 0.06984 | 0.0698447881 |
| 130 | 0.03758 | 0.03758 | 0.0375809525 |
| 140 | 0.02146 | 0.02146 | 0.0214615464 |

The published columns are $HV^{\mathrm{ex}}$ and $BV^{\mathrm{ex}}$ from [Table 3](https://arxiv.org/pdf/2611.26119#page=22), rounded there to five decimal places. Each computed minimum is consistent with the corresponding bounds at their reported precision. At strike 100 our certified interval for the unrestricted optimum is $[0.32732971521880621949,\ 0.32732971521880621950]$.

[Price data and certified intervals](prices.csv) · [Figure (PDF)](prices.pdf)

## Reproduction

Use Python 3.12 or later and a TeX installation with latexmk, pdfLaTeX, standalone, Latin Modern and PGFPlots. From the repository root:

```sh
work=$(mktemp -d)
python3 -m venv "$work/venv"
"$work/venv/bin/python" -m pip install -r numerics/requirements.txt
"$work/venv/bin/python" numerics/basket.py
"$work/venv/bin/python" numerics/crosscheck.py
(cd numerics && latexmk -pdf -halt-on-error -outdir="$work" prices.tex && cp "$work/prices.pdf" .)
(cd paper && latexmk -pdf -halt-on-error -outdir="$work" basket-option-lower-bound.tex && cp "$work/basket-option-lower-bound.pdf" .)
```

[basket.py](basket.py) uses 192-bit Arb interval arithmetic and the threshold iteration with a positive probability floor. It evaluates the cut objective and checks the branch-level residual directly, which gives a certified upper endpoint using the ordered-cut inequality in the manuscript. The cut probabilities printed by the script are approximate floor-restricted iterates at or above $\eta=2^{-100}$. The floor error is at most $K_+n\eta$ for nonnegative holdings and is included in the upper endpoint of every certified interval for the unrestricted optimum. It checks that each interval rounds to the displayed price and encloses the minimum to 20 decimal places in the CSV. The interval checks rely on Arb and the formal mathematical theorem, with assertions enabled.

[crosscheck.py](crosscheck.py) independently solves the stationarity equations numerically in normal-score coordinates and evaluates the complementary central integrals at all 41 strikes. The floating-point check corroborates the interval calculation. At strike 100 the sixth cut in the floor-restricted iterate equals $2^{-100}\approx 7.88860905221\times10^{-31}$. The independent stationarity calculation, without imposing a floor, estimates the unrestricted optimal sixth cut as $7.49306740996\times10^{-38}$. Both cut vectors are numerical estimates. The certified price interval includes the floor correction and is valid for the unrestricted problem.
