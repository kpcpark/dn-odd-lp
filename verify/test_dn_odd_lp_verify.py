"""Deterministic pytest suite for verify/dn_odd_lp_verify.py.

Verifies all 5 sections of the independent exact 0-error & HiGHS LP verifier for
Kai-Uwe Schmidt & Charlene Weiss, arXiv:2508.12806v2 Section 3 Conjecture
(odd-n, odd-d D_n(q) Delsarte LP optimum & missing odd-n, odd-t_ekr EKR bound),
enforcing exact scope boundaries throughout.
"""

from __future__ import annotations

from fractions import Fraction
import json

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from dn_odd_lp_verify import (
    SCOPE_STATEMENT,
    GRID,
    Q_RATS,
    Q_SYM,
    card_X,
    dual_vector_y,
    primal_vector_x,
    run_all_dn_odd_lp_verifications,
    scheme_data,
    two_beta,
    verify_section1_scheme_and_identities,
    verify_section2_moments_lagrange_dual,
    verify_section3_primal_gamma_bounds,
    verify_section4_highs_lp_crosscheck,
    verify_section5_corollary2_ekr,
)


def test_grid_and_scope_metadata() -> None:
    assert len(GRID) == 52
    total_odd_cases = sum((n + 1) // 2 for n, _ in GRID)
    assert total_odd_cases == 198
    assert card_X(0, Q_SYM) == 1
    for q in Q_RATS:
        assert card_X(0, q) == Fraction(1)
    assert any("Corollary 3.2(2)" in c for c in SCOPE_STATEMENT["resolved_claims"])
    open_families = set(SCOPE_STATEMENT["open_table1_families_out_of_scope"])
    assert "B_n(q) / C_n(q) for even d" in open_families
    assert "D_n(q) for even n and odd d" in open_families
    assert "^2A_{2n}(q)" in open_families
    assert "^2D_{n+1}(q)" in open_families


def test_section1_scheme_and_identities() -> None:
    res = verify_section1_scheme_and_identities()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["base_case_n0_checked"] == 1 + len(Q_RATS)
    assert res["symbolic_n_checked"] == [1, 3, 5, 7]
    assert res["rational_nq_pairs_checked"] == 52


def test_section2_moments_lagrange_dual() -> None:
    res = verify_section2_moments_lagrange_dual()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["symbolic_2phi1_pairs"] == 15
    assert res["rational_2phi1_pairs"] == 224
    assert res["symbolic_matrix_m_checked"] == [0, 1, 2, 3, 4]
    assert res["rational_nq_pairs_checked"] == 52
    assert res["rational_dual_cases_checked"] == 198


def test_section3_primal_gamma_bounds() -> None:
    res = verify_section3_primal_gamma_bounds()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["cases_checked"] == 198
    assert res["generic_cases_checked"] > 0
    assert res["z_identity_checks"] > 0

    m = res["observed_margins"]
    assert Fraction(1) < Fraction(m["L0"]["min_exact"]) <= Fraction(m["L0"]["max_exact"]) < Fraction(6, 5)
    assert Fraction(31, 64) <= Fraction(m["S_even"]["min_exact"]) <= Fraction(m["S_even"]["max_exact"]) < Fraction(6, 5)
    assert Fraction(m["x_n"]["min_exact"]) == Fraction(100, 7)
    assert Fraction(m["A_ratio"]["min_exact"]) > Fraction(6)
    assert Fraction(m["T_ratio"]["min_exact"]) > Fraction(2)
    assert Fraction(m["tri5"]["max_exact"]) == Fraction(1, 8)
    assert Fraction(m["tri7"]["max_exact"]) == Fraction(95, 704)
    assert Fraction(m["tri7"]["max_exact"]) <= Fraction(351, 640)
    assert Fraction(m["S_odd_abs_n7"]["max_exact"]) <= Fraction(39, 160) < Fraction(4, 9)


def test_section4_highs_odd_lp_crosscheck() -> None:
    res = verify_section4_highs_lp_crosscheck()
    assert res["passed"] is True
    assert res["exact_closed_form_max_abs_error"] == "0"
    assert res["odd_instances_checked"] == 31
    assert res["max_primal_rel_err"] < 1e-9
    assert res["max_dual_rel_err"] < 1e-9
    assert res["max_overall_rel_err"] < 1e-9


def test_section4_scope_diagnostics() -> None:
    res = verify_section4_highs_lp_crosscheck()
    cor32 = {item["d"]: item for item in res["cor32_even_d_sanity"]}
    assert cor32[2]["cor32_exact_beta"] == "2295"
    assert cor32[4]["cor32_exact_beta"] == "255/7"
    assert cor32[2]["primal_rel_err"] < 1e-9 and cor32[2]["dual_rel_err"] < 1e-9
    assert cor32[4]["primal_rel_err"] < 1e-9 and cor32[4]["dual_rel_err"] < 1e-9

    d4 = res["out_of_scope_even_n_odd_d"]
    assert d4["scheme"] == "D_4(2)"
    assert d4["n"] == 4 and d4["d"] == 3
    assert d4["observed_rational_match"] == "90/7"
    assert d4["cor34d_two_beta_4_2"] == "18"
    assert d4["scope_status"] == "OUTSIDE_THEOREM_1_SCOPE_OPEN_IN_TABLE_1"
    assert d4["highs_primal_dual_rel_gap"] < 1e-9


def test_section5_corollary2_ekr_and_sharpness() -> None:
    res = verify_section5_corollary2_ekr()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["cases_checked"] == 198
    assert res["sharpness_t1_witnesses_checked"] == 52

    m = res["observed_margins"]
    assert Fraction(m["ekr_over_q_nK"]["max_exact"]) <= Fraction(12, 5)
    assert Fraction(m["weierstrass_den_prod"]["min_exact"]) > Fraction(5, 12)


def test_explicit_t1_sharpness_witness_direct() -> None:
    for n in (1, 3, 5, 7):
        for q in (Fraction(2), Fraction(3), Fraction(5, 2)):
            X, v, _, _, _, Q = scheme_data(n, q)
            z = [v[i] if i % 2 == 0 else Fraction(0) for i in range(n + 1)]
            assert z[0] == Fraction(1)
            assert z[n] == Fraction(0)
            assert sum(z) == X / 2
            Qz = [sum(Q[k][i] * z[i] for i in range(n + 1)) for k in range(n + 1)]
            assert Qz[0] == X / 2 and Qz[n] == X / 2
            assert all(Qz[k] == Fraction(0) for k in range(1, n))


def test_primal_dual_strong_duality_edge_and_generic_cases() -> None:
    sample_cases = [
        (1, 1, Fraction(2)),
        (5, 1, Fraction(5, 2)),
        (5, 3, Fraction(2)),
        (5, 5, Fraction(3)),
        (7, 3, Fraction(5, 2)),
        (7, 5, Fraction(2)),
        (7, 7, Fraction(5, 2)),
    ]
    for n, d, q in sample_cases:
        _, _, mu, _, _, Q = scheme_data(n, q)
        opt = two_beta(n, (d + 1) // 2, q)
        x = primal_vector_x(n, d, q)
        y = dual_vector_y(n, d, q)
        assert sum(x) == opt
        assert sum(mu[k] * y[k] for k in range(n + 1)) == opt
        # Complementary slackness: sum_k y_k (Q x)_k == sum_i x_i == opt
        Qx = [sum(Q[k][i] * x[i] for i in range(n + 1)) for k in range(n + 1)]
        assert sum(y[k] * Qx[k] for k in range(n + 1)) == opt


def test_run_all_dn_odd_lp_verifications_summary_and_json() -> None:
    summary = run_all_dn_odd_lp_verifications()
    assert summary["passed"] is True
    assert summary["max_abs_error"] == "0"
    assert summary["highs_max_rel_err"] < 1e-9
    for idx in range(1, 6):
        assert summary["sections"][f"section{idx}"]["passed"] is True

    serialized = json.dumps(summary, sort_keys=True)
    reloaded = json.loads(serialized)
    assert reloaded["passed"] is True
    assert reloaded["max_abs_error"] == "0"
    assert reloaded["sections"]["section4"]["odd_instances_checked"] == 31
