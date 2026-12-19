"""Independent floating-point check of the six-stock prices in prices.csv."""
import csv
from pathlib import Path

import numpy as np
from scipy.optimize import root
from scipy.special import ndtr, ndtri

# ABV (2026), Example 2, Tables 1 and 3. Start again from the marginal laws.
n = 6
T = 0.5
v = np.array([0.915, 0.755, 0.825, 0.355, 0.20, 0.15]) * np.sqrt(T)
means = np.full(n, 100.0 / n)
scales = means * np.exp(-v**2 / 2)


def corner_levels(scores):
    p = ndtr(scores)
    ell = np.array([sum(p[j] for j in range(n) if j != i) for i in range(n)])
    lower = scales * np.exp(v * ndtri(ell))
    return scales * np.exp(-v * scores) + lower.sum() - lower


def check_minimum(strike, tol=1e-11):
    # Solve the stationarity equations in normal-score coordinates, then
    # evaluate the objective using the complementary central integrals.
    result = root(lambda scores: corner_levels(scores) - strike,
                  np.log(scales / strike) / v, tol=tol)
    assert result.success and np.max(np.abs(corner_levels(result.x) - strike)) < 1e-9
    p = ndtr(result.x)
    assert np.all(p > 0) and p.sum() < 1
    ell = np.array([sum(p[j] for j in range(n) if j != i) for i in range(n)])
    middle = ndtr(-result.x - v) - ndtr(ndtri(ell) - v)
    return means @ (1 - middle) - strike * p.sum(), p


def main():
    with Path(__file__).with_name("prices.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert [int(row["strike"]) for row in rows] == list(range(100, 141))
    largest_difference = 0.0
    for row in rows:
        strike = float(row["strike"])
        price, p = check_minimum(strike, tol=1e-13 if strike == 100 else 1e-11)
        difference = abs(price - float(row["minimum"]))
        largest_difference = max(largest_difference, difference)
        if row["strike"] == "100":
            print(f"Independent minimum estimate at K=100: {price:.12f}")
            print("Estimated unrestricted cut probabilities (no floor):",
                  [f"{x:.12g}" for x in p])
            print(f"Sixth unrestricted cut estimate: {p[-1]:.12g}")
            print(f"Probability floor in basket.py: {2**-100:.12g}")
            assert p[-1] < 2**-100
            assert np.isclose(p[-1], 7.49306740996e-38, rtol=1e-10, atol=0)
    print("Largest difference from the rounded CSV:", largest_difference)
    assert largest_difference < 1e-10


if __name__ == "__main__":
    main()
