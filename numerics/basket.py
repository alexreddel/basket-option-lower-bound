"""Price the six-stock benchmark of Abou Daya, Bernard and Vanduffel (2026).
Inputs from Table 1, published bounds from Table 3 (p. 22).
https://arxiv.org/pdf/2611.26119#page=22
Run without -O so that the interval checks remain active.
"""
import csv
from pathlib import Path

from flint import arb, ctx

ctx.prec = 192
T = arb("0.5")
VOLATILITIES = ("0.915", "0.755", "0.825", "0.355", "0.20", "0.15")
PUBLISHED_BOUNDS = {
    100: ("0.32733", "0.32737"),
    110: ("0.14114", "0.14114"),
    120: ("0.06983", "0.06984"),
    130: ("0.03758", "0.03758"),
    140: ("0.02146", "0.02146"),
}
sqrt2 = arb(2).sqrt()


def normal_cdf(x):
    return (-x / sqrt2).erfc() / 2


def z(u):
    return -sqrt2 * (2 * u).erfcinv()


def excluding_sum(values):
    total = sum(values)
    return [total - value for value in values]


def lower(strike, means, deviations, discount):
    """Enclose the minimum over joint laws of positive lognormal holdings.

    Use the floor-restricted threshold iteration and the ordered-cut
    objective certificate of the manuscript. Outward-rounded lower cuts
    remain below a restricted maximiser whenever the face is suboptimal.
    The residual at the last feasible cut is checked directly. The returned
    cuts are approximate floor-restricted iterates. The returned price interval
    accounts for the floor error and encloses the unrestricted minimum.
    """
    n = len(means)
    scales = [mean * (-sd**2 / 2).exp() for mean, sd in zip(means, deviations)]

    def lower_quantiles(p):
        return [scale * (sd * z(u)).exp() for scale, sd, u in
                zip(scales, deviations, excluding_sum(p))]

    # An exact dyadic floor avoids evaluating the inverse CDF at zero.
    eta = arb(2)**(-100)
    p = [eta] * n
    for _ in range(160):
        thresholds = [strike - x for x in excluding_sum(lower_quantiles(p))]
        assert all(h > 0 for h in thresholds)
        p = [max(eta, normal_cdf((scale / h).log() / sd).lower())
             for scale, h, sd in zip(scales, thresholds, deviations)]
        assert all(x >= eta for x in p) and sum(p) < 1

    P = sum(p)
    objective = sum(mean * (normal_cdf(z(x) + sd) + normal_cdf(z(ell) - sd))
                    for mean, sd, x, ell in
                    zip(means, deviations, p, excluding_sum(p))) - strike * P
    levels = [scale * (-sd * z(x)).exp() + tail for scale, sd, x, tail in
              zip(scales, deviations, p, excluding_sum(lower_quantiles(p)))]
    residual = max([arb(0)] + [(level - strike).upper() for level in levels])
    face = sum(means) - strike
    lo = max(face.lower(), objective.lower())
    hi = max(face.upper(), (objective + (1 - P) * residual).upper())
    # Only nonnegative holdings are used, so the floor error is K_+ n eta.
    hi = (hi + max(strike, 0) * n * eta).upper()
    assert hi >= lo
    return p, (discount * lo).union(discount * hi)


def rounded(x, digits):
    """Check that the entire ball rounds to the printed decimal."""
    s = f"{float(x):.{digits}f}"
    assert abs(x - arb(s)) < arb(1) / (2 * 10**digits)
    return s


def outward_decimal(x, digits, upper=False):
    """Convert an interval endpoint to an outward-rounded decimal."""
    factor = 10**digits
    scaled = (x * factor).upper() if upper else (x * factor).lower()
    integer = int((scaled.ceil() if upper else scaled.floor()).fmpz())
    whole, fractional = divmod(integer, factor)
    return f"{whole}.{fractional:0{digits}d}"


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required for the enclosure checks")
    n = len(VOLATILITIES)
    means = [arb(100) / n] * n  # Equal weights, zero carry and discounting.
    deviations = [arb(vol) * T.sqrt() for vol in VOLATILITIES]
    rows = []
    print("ABV (2026), Example 2, Tables 1 and 3")
    print("Six equally weighted stocks, each with spot 100, T = 0.5 years")
    print("Strike  Minimum (10 d.p.)  Published lower and upper (5 d.p.)")
    for strike in range(100, 141):
        p, price = lower(strike, means, deviations, arb(1))
        certified_lower = outward_decimal(price, 20)
        certified_upper = outward_decimal(price, 20, upper=True)
        assert arb(certified_lower) <= price.lower()
        assert price.upper() <= arb(certified_upper)
        assert arb(certified_upper) - arb(certified_lower) < arb("1e-19")
        value = rounded(price, 10)
        published = PUBLISHED_BOUNDS.get(strike, ("", ""))
        if published[0]:
            # Their endpoints are displayed to five decimal places.
            tolerance = arb("0.000005")
            assert arb(published[0]) - tolerance < price < arb(published[1]) + tolerance
            print(f"{strike:3d}     {value}         {published[0]}   {published[1]}")
        if strike == 100:
            print("Certified unrestricted price interval:", certified_lower, certified_upper)
            print("Approximate floor-restricted cut iterate (floor = 2^-100):",
                  [f"{float(x):.12g}" for x in p])
            assert p[-1] == arb(2)**(-100)
            print("Sixth cut equals the probability floor.")
        rows.append([strike, value, certified_lower, certified_upper, *published])
    with Path(__file__).with_name("prices.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["strike", "minimum", "certified_lower", "certified_upper",
                         "published_lower", "published_upper"])
        writer.writerows(rows)
    print(f"Verified {len(rows)} certified unrestricted price intervals.")


if __name__ == "__main__":
    main()
