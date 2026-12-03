"""Check saved QP path certificates using exact rational arithmetic only.

This checker makes no LP or QP calls. It certifies full segments, continuity,
maximality, and coverage of the entire requested interval in the four supplied
examples. General instances with an infeasible portion of the requested interval
also need the parameter-domain LP certificates described in the paper.
"""
import argparse
import json
from pathlib import Path
import sympy as S


def require(condition, message):
    if not condition:
        raise ValueError(message)


def matrix(values):
    return S.Matrix(values).applyfunc(S.Rational)


def check(record):
    data = record["problem"]
    Q, A = matrix(data["Q"]), matrix(data["A"])
    c0, c1 = matrix(data["c0"]), matrix(data["c1"])
    b0, b1 = matrix(data["b0"]), matrix(data["b1"])
    left, right = map(S.Rational, data["interval"])
    n, m = Q.rows, A.rows
    require(Q == Q.T, "Hessian is not symmetric")
    require(all(Q[:k, :k].det() > 0 for k in range(1, n + 1)),
            "Hessian is not positive definite")
    segments = record["segments"]
    require(bool(segments), "Empty segment list")
    previous_right, previous_x, previous_slope = left, None, None
    endpoints = 0
    for segment in segments:
        ell, r = S.Rational(segment["left"]), S.Rational(segment["right"])
        x, v = matrix(segment["x_left"]), matrix(segment["slope"])
        require(ell == previous_right and ell < r <= right, "Gap or bad interval")
        if previous_x is not None:
            require(x == previous_x, "Discontinuous primal path")
            require(v != previous_slope, "Adjacent pieces are not maximal")
        mu0 = matrix(segment["certificate_mu_left"])
        mu1 = matrix(segment["certificate_mu_right"])
        require(mu0.shape == mu1.shape == (m, 1), "Wrong multiplier dimension")
        for parameter, mu in ((ell, mu0), (r, mu1)):
            z = x + (parameter - ell) * v
            slack = b0 + parameter * b1 - A * z
            require(all(s >= 0 for s in slack), "Primal infeasibility")
            require(all(s >= 0 for s in mu), "Negative multiplier")
            require(Q * z + c0 + parameter * c1 + A.T * mu == S.zeros(n, 1),
                    "Stationarity failed")
            require(all(slack[i] * mu[i] == 0 for i in range(m)),
                    "Complementarity failed")
            endpoints += 1
        # A multiplier that can be nonzero anywhere along the interpolation
        # must be supported on a constraint tight along the entire segment.
        for i in range(m):
            if mu0[i] != 0 or mu1[i] != 0:
                require((A * x)[i] == b0[i] + ell * b1[i]
                        and (A * v)[i] == b1[i], "Support is not persistent")
        previous_right, previous_x, previous_slope = r, x + (r - ell) * v, v
    require(previous_right == right, "Incomplete requested-interval coverage")
    return {"name": record["name"], "segments": len(segments),
            "endpoint_certificates": endpoints,
            "entire_segments_certified": True,
            "coverage_continuity_maximality": "passed"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    base = Path(__file__).resolve().parents[1]
    parser.add_argument("--input", type=Path, default=base / "checks/quadratic_paths.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    records = json.loads(args.input.read_text(encoding="utf-8"))["results"]
    result = {"arithmetic": "exact rational", "optimization_calls": 0,
              "results": [check(record) for record in records], "all_passed": True}
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
