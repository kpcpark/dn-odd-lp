"""
Standalone verification runner for DnOddLP.
Executes exact symbolic (SymPy), exact rational (fractions.Fraction), and
independent HiGHS LP cross-checks in `dn_odd_lp_verify.py`, exiting non-zero
if any check fails.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import dn_odd_lp_verify as dv


def main() -> int:
    summary = dv.run_all_dn_odd_lp_verifications()
    s1 = summary["sections"]["section1"]
    s2 = summary["sections"]["section2"]
    s3 = summary["sections"]["section3"]
    s4 = summary["sections"]["section4"]
    s5 = summary["sections"]["section5"]
    print(
        json.dumps(
            {
                "passed": summary["passed"],
                "max_abs_error": summary["max_abs_error"],
                "highs_max_rel_err": summary["highs_max_rel_err"],
                "section_passed": {
                    f"section{i}": summary["sections"][f"section{i}"]["passed"]
                    for i in range(1, 6)
                },
                "counts": {
                    "rational_nq_pairs": s1["rational_nq_pairs_checked"],
                    "rational_odd_cases": s3["cases_checked"],
                    "rational_2phi1_pairs": s2["rational_2phi1_pairs"],
                    "highs_odd_instances": s4["odd_instances_checked"],
                    "t1_sharpness_witnesses": s5["sharpness_t1_witnesses_checked"],
                },
                "observed_margins": summary["observed_margins"],
                "out_of_scope_D4_2_d3": s4["out_of_scope_even_n_odd_d"],
            },
            indent=2,
        )
    )
    if not (
        summary["passed"]
        and summary["max_abs_error"] == "0"
        and float(summary["highs_max_rel_err"]) < 1e-9
    ):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
