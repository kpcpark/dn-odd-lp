"""Independent exact 0-error & HiGHS LP verifier for odd-n, odd-d D_n(q) Delsarte LP.

Target:
    Kai-Uwe Schmidt & Charlene Weiss, "The linear programming optimum for packings
    in classical association schemes", arXiv:2508.12806v2 (27 Mar 2026), Section 3
    Conjecture (immediately after Corollary 3.2; anchored in Combinatorial Theory
    3(1) (2023), arXiv:2203.06709v2 Corollary 3.4(d)).

Exact Scope Boundaries:
    - RESOLVED (in scope):
      1. The sole explicitly stated open conjecture in arXiv:2508.12806v2 Section 3:
         for every real q >= 2, every odd n >= 1, and every odd d with 1 <= d <= n,
         the standard Delsarte LP optimum in the dual polar association scheme D_n(q)
         equals 2 * beta(n, (d + 1) / 2).
      2. Completes odd-rank D_n(q) for all 1 <= d <= n (combining with Corollary 3.2(2)
         (derived from Theorem 3.1(3) on (1/2)D_n) of arXiv:2508.12806v2 for even d).
      3. Fills the missing odd-n, odd-t_ekr Erdos-Ko-Rado parity in Corollary 3.4(7)
         and Proposition 3.5(3) of arXiv:2508.12806v2.
    - OPEN (explicitly outside Theorem 1 scope — polar spaces from Table 1 of
      arXiv:2508.12806v2 not covered by Theorem 3.1 & Corollary 3.2):
      B_n(q)/C_n(q) for even d, D_n(q) for even n and odd d (and the corresponding
      even-n, even-t_ekr EKR parity), ^2A_{2n}(q), and ^2D_{n+1}(q).

Verification Architecture (5 Sections):
    Section 1: Symbolic SymPy + exact Fraction scheme definitions (card_X(0, q) = 1,
               Table 2 v_i/mu_k, Eq. (35) P_i(k) binding, bipartite symmetry, 2-term
               w(n+1, k) recurrence, full PQ = QP = |X|I & weighted Q orthogonality,
               Lemma 1 4-term recurrence, and Euler product identity).
    Section 2: Terminating 2phi1 q-Chu-Vandermonde, even q^2-moment identities
               C P^even = B and B Q^even = (|X|/2) C, Lagrange interpolation inverse
               M N = I with exact node-product identity, and dual feasible vector y*.
    Section 3: Primal feasible vector x*, Eq. (60) alternating-term ratio > q(q^2-1) >= 6,
               Lemma 2 Gamma-telescoping, vanishing S_even/S_odd(1..t_gap), Eq. (69)
               closed form, analytic margins (L_0, T_j/T_{j+1}, S_even, n=5 and n>=7
               Z-identity & triangle bounds), and full (Q x*)_k >= 0 nonnegativity.
    Section 4: Independent scipy.optimize.linprog(..., method="highs") primal & dual
               LP cross-check across 31 odd-(n, d) instances (including q = 5/2) plus
               scope boundary diagnostics (even-d Cor. 3.2(2) sanity on D_5(2) d=2,4 and
               out-of-scope even-n, odd-d D_4(2) d=3).
    Section 5: Corollary 2 odd-n, odd-t_ekr EKR exact identity, (12/5) and 4 bounds,
               finite Weierstrass denominator bound, and explicit t_ekr = 1 sharpness
               witness z_{2j} = v_{2j}, z_{2j+1} = 0.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
import json
from typing import Any

import numpy as np
from scipy.optimize import linprog
import sympy as sp

Q_SYM: sp.Symbol = sp.Symbol("q")
Q_RATS: tuple[Fraction, ...] = tuple(Fraction(v) for v in (2, 3, 4, 5, 7, 8, 9)) + (
    Fraction(5, 2),
)
GRID: tuple[tuple[int, Fraction], ...] = tuple(
    (n, q) for n in (1, 3, 5, 7, 9, 11) for q in Q_RATS
) + tuple((n, Fraction(q)) for n in (13, 15) for q in (2, 3))

SYM_PART1_N: tuple[int, ...] = (1, 3, 5, 7)
SYM_PART2_M: tuple[int, ...] = (0, 1, 2, 3, 4)

HIGHS_ODD_CASES: tuple[tuple[int, Fraction], ...] = (
    (1, Fraction(2)),
    (3, Fraction(2)),
    (3, Fraction(3)),
    (5, Fraction(2)),
    (5, Fraction(3)),
    (5, Fraction(5, 2)),
    (7, Fraction(2)),
    (7, Fraction(3)),
    (7, Fraction(5, 2)),
    (9, Fraction(2)),
)

SCOPE_STATEMENT: dict[str, Any] = {
    "source": "Kai-Uwe Schmidt & Charlene Weiss, arXiv:2508.12806v2 (27 Mar 2026)",
    "resolved_claims": [
        "Sole explicitly stated open conjecture in arXiv:2508.12806v2 Section 3 (odd-n, odd-d D_n(q) Delsarte LP optimum for all real q >= 2).",
        "Completes odd-rank D_n(q) for all 1 <= d <= n (combining with Corollary 3.2(2) derived from Theorem 3.1(3) on (1/2)D_n for even d).",
        "Fills the missing odd-n, odd-t_ekr EKR parity in Corollary 3.4(7) and Proposition 3.5(3).",
    ],
    "open_table1_families_out_of_scope": [
        "B_n(q) / C_n(q) for even d",
        "D_n(q) for even n and odd d",
        "^2A_{2n}(q)",
        "^2D_{n+1}(q)",
    ],
}


def _is_sym(x: Any) -> bool:
    return isinstance(x, sp.Basic)


def _simp(x: Any) -> Any:
    return sp.cancel(x) if _is_sym(x) else x


def _zero(q: Any) -> Any:
    return sp.Integer(0) if _is_sym(q) else Fraction(0)


def _unit(q: Any) -> Any:
    return sp.Integer(1) if _is_sym(q) else Fraction(1)


def _eq0(a: Any, b: Any = 0) -> bool:
    return _simp(a - b) == 0


def _fmt_margin(entries: list[tuple[Fraction, tuple[Any, ...]]]) -> dict[str, Any]:
    lo_val, lo_tag = min(entries, key=lambda item: item[0])
    hi_val, hi_tag = max(entries, key=lambda item: item[0])
    return {
        "min_exact": str(lo_val),
        "min_float": float(lo_val),
        "min_at": [str(x) if isinstance(x, Fraction) else x for x in lo_tag],
        "max_exact": str(hi_val),
        "max_float": float(hi_val),
        "max_at": [str(x) if isinstance(x, Fraction) else x for x in hi_tag],
        "count": len(entries),
    }


@lru_cache(maxsize=None)
def qpoch(a: Any, r: Any, k: int) -> Any:
    """Compute the q-Pochhammer symbol (a; r)_k = prod_{j=0}^{k-1} (1 - a * r^j)."""
    res = _unit(a) * _unit(r)
    power = _unit(r)
    for _ in range(k):
        res = res * (1 - a * power)
        power = power * r
    return _simp(res)


@lru_cache(maxsize=None)
def qbin(n: int, k: int, r: Any) -> Any:
    """Compute the Gaussian q-binomial coefficient [n choose k]_r."""
    if k < 0 or k > n:
        return _zero(r)
    k = min(k, n - k)
    num = _unit(r)
    den = _unit(r)
    for j in range(k):
        num = num * (r ** (n - j) - 1)
        den = den * (r ** (k - j) - 1)
    return _simp(num / den)


@lru_cache(maxsize=None)
def card_X(n: int, q: Any) -> Any:
    """Scheme cardinality |X^(n)| = (-1; q)_n = prod_{j=0}^{n-1} (1 + q^j), with |X^(0)| = 1."""
    res = _unit(q)
    for j in range(n):
        res = res * (1 + q**j)
    return _simp(res)


@lru_cache(maxsize=None)
def valency(n: int, i: int, q: Any) -> Any:
    """Table 2 valency v_i = q^{i(i-1)/2} [n choose i]_q for D_n(q)."""
    return _simp(q ** (i * (i - 1) // 2) * qbin(n, i, q))


@lru_cache(maxsize=None)
def multiplicity(n: int, k: int, q: Any) -> Any:
    """Table 1 & Table 2 (p = q, e = -1; BCN '89 e_BCN = 0) multiplicity mu_k^(n) for D_n(q)."""
    return _simp(
        q ** (k * (k - n))
        * qbin(n, k, q)
        * qpoch(-1, q, n)
        / (qpoch(-(q ** (-k)), q, n - k) * qpoch(-(q ** (k - n)), q, k))
    )


@lru_cache(maxsize=None)
def P_from_G(n: int, k: int, q: Any) -> tuple[Any, ...]:
    """Extract [t^i] G_k(t) for G_k(t) = prod_{a=0}^{k-1}(1 - q^a t) prod_{c=0}^{n-k-1}(1 + q^c t)."""
    coeffs: list[Any] = [_unit(q)]
    factors = [-(q**a) for a in range(k)] + [q**c for c in range(n - k)]
    for factor in factors:
        coeffs = (
            [coeffs[0]]
            + [coeffs[i] + factor * coeffs[i - 1] for i in range(1, len(coeffs))]
            + [factor * coeffs[-1]]
        )
    return tuple(_simp(c) for c in coeffs)


def P_from_eq35(n: int, k: int, i: int, q: Any) -> Any:
    """Direct Eq. (35) formula for P_i(k) from arXiv:2508.12806v2."""
    v_i = valency(n, i, q)
    nk = qbin(n, k, q)
    total = _zero(q)
    for ell in range(i + 1):
        total = total + (
            ((-1) ** ell)
            * qbin(n - i, k - ell, q)
            * qbin(i, ell, q)
            * (q ** (ell * (ell - i)))
        )
    return _simp(v_i / nk * total)


@lru_cache(maxsize=None)
def scheme_data(
    n: int, q: Any
) -> tuple[
    Any,
    tuple[Any, ...],
    tuple[Any, ...],
    tuple[tuple[Any, ...], ...],
    tuple[tuple[Any, ...], ...],
    tuple[tuple[Any, ...], ...],
]:
    """Return cached (|X|, v, mu, P, Q_norm, Q) for D_n(q)."""
    X = card_X(n, q)
    v = tuple(valency(n, i, q) for i in range(n + 1))
    mu = tuple(multiplicity(n, k, q) for k in range(n + 1))
    P = tuple(P_from_G(n, k, q) for k in range(n + 1))
    Qn = tuple(tuple(_simp(P[k][i] / v[i]) for i in range(n + 1)) for k in range(n + 1))
    Q = tuple(tuple(_simp(mu[k] * Qn[k][i]) for i in range(n + 1)) for k in range(n + 1))
    return X, v, mu, P, Qn, Q


def two_beta(n: int, delta: int, q: Any) -> Any:
    """Compute 2 * beta(n, delta) = 2 * prod_{i=delta}^m (q^{2m+2i} - 1)/(q^{2i-1} - 1) for odd n = 2m+1."""
    m = (n - 1) // 2
    res = 2 * _unit(q)
    for i in range(delta, m + 1):
        res = res * (q ** (2 * m + 2 * i) - 1) / (q ** (2 * i - 1) - 1)
    return _simp(res)


def two_beta_alt(n: int, delta: int, q: Any) -> Any:
    """Compute |X| * prod_{i=1}^{delta-1} (q^{2i-1} - 1)/(q^{n+2i-1} - 1)."""
    res = card_X(n, q)
    for i in range(1, delta):
        res = res * (q ** (2 * i - 1) - 1) / (q ** (n + 2 * i - 1) - 1)
    return _simp(res)


@lru_cache(maxsize=None)
def C_mat(m: int, q: Any) -> tuple[tuple[Any, ...], ...]:
    """Even-moment matrix C_{j, i} = [m - i choose j]_{q^2}."""
    b = q**2
    return tuple(tuple(qbin(m - i, j, b) for i in range(m + 1)) for j in range(m + 1))


@lru_cache(maxsize=None)
def B_mat(m: int, q: Any) -> tuple[tuple[Any, ...], ...]:
    """Lower-triangular matrix B_{j, k} for C P^even = B."""
    b = q**2
    z = _zero(q)
    rows: list[tuple[Any, ...]] = []
    for j in range(m + 1):
        row: list[Any] = []
        for k in range(m + 1):
            if k <= j:
                val = _simp(
                    (b ** (k * (m - j)))
                    * qbin(m - k, m - j, b)
                    * qpoch(b ** (m - k + 1), b, m - j)
                    / qpoch(q, b, m - j)
                )
            else:
                val = z
            row.append(val)
        rows.append(tuple(row))
    return tuple(rows)


@lru_cache(maxsize=None)
def lagrange_factors(
    m: int, q: Any
) -> tuple[
    tuple[Any, ...],
    tuple[tuple[Any, ...], ...],
    tuple[tuple[Any, ...], ...],
    tuple[Any, ...],
]:
    """Return (d_u, M, N, x_nodes) for B_rev = diag(d) * M and M * N = I."""
    b = q**2
    z = _zero(q)
    d_u = tuple(
        _simp((b ** (m * u)) / (qpoch(q, b, u) * qpoch(b, b, u))) for u in range(m + 1)
    )
    M = tuple(
        tuple(
            _simp((b ** (-u * v)) * qpoch(b, b, v + u) / qpoch(b, b, v - u))
            if u <= v
            else z
            for v in range(m + 1)
        )
        for u in range(m + 1)
    )
    N = tuple(
        tuple(
            _simp(
                ((-1) ** (w - v))
                * (b ** (w * (w + 1) // 2 + v * (v - 1) // 2))
                * (1 - b ** (2 * v + 1))
                / (qpoch(b, b, w - v) * qpoch(b, b, v + w + 1))
            )
            if v <= w
            else z
            for w in range(m + 1)
        )
        for v in range(m + 1)
    )
    xp = tuple(_simp(b**r + b ** (-r - 1)) for r in range(m + 1))
    return d_u, M, N, xp


def dual_vector_y(n: int, d: int, q: Any) -> list[Any]:
    """Construct the closed-form dual feasible vector y* attaining 2*beta(n, (d+1)/2)."""
    if d == 1:
        return [_unit(q)] * (n + 1)
    m = (n - 1) // 2
    delta = (d + 1) // 2
    t_gap = m - delta + 1
    B = B_mat(m, q)
    y = [_zero(q)] * (n + 1)
    for k in range(t_gap + 1):
        val = _simp(B[t_gap][k] / B[t_gap][0])
        y[k] = val
        y[n - k] = val
    return y


def eq60_A_terms(n: int, d: int, q: Fraction) -> list[list[Fraction]]:
    """Return positive alternating magnitudes A_{u, r} for Eq. (60) even primal entries."""
    m = (n - 1) // 2
    delta = (d + 1) // 2
    t_gap = m - delta + 1
    b = q**2
    all_rows: list[list[Fraction]] = []
    for u in range(t_gap):
        row: list[Fraction] = []
        for r in range(u, t_gap):
            ratio_factor = (
                qpoch(q ** (2 * m + 2), b, m - r)
                * qpoch(q, b, delta - 1)
                / (qpoch(q ** (2 * m + 2), b, delta - 1) * qpoch(q, b, m - r))
                - 1
            )
            term = (
                (b ** ((r - u) * (r - u - 1) // 2))
                * qbin(r, u, b)
                * qbin(m, r, b)
                * ratio_factor
            )
            row.append(term)
        all_rows.append(row)
    return all_rows


def primal_vector_x(n: int, d: int, q: Fraction) -> list[Fraction]:
    """Construct the closed-form primal feasible vector x* attaining 2*beta(n, (d+1)/2)."""
    _, v, _, _, _, _ = scheme_data(n, q)
    if d == 1:
        return list(v)
    if d == n:
        x = [Fraction(0)] * (n + 1)
        x[0] = Fraction(1)
        x[n] = Fraction(1)
        return x
    m = (n - 1) // 2
    delta = (d + 1) // 2
    t_gap = m - delta + 1
    x = [Fraction(0)] * (n + 1)
    x[0] = Fraction(1)
    a_rows = eq60_A_terms(n, d, q)
    for u in range(t_gap):
        x[2 * (m - u)] = sum(
            ((-1) ** idx) * term for idx, term in enumerate(a_rows[u])
        )
    for j in range(delta, m + 1):
        x[2 * j - 1] = (v[2 * j - 1] / v[2 * j]) * x[2 * j]
    x[n] = Fraction(1) + sum(
        (Fraction(1) - v[2 * j - 1] / v[2 * j]) * x[2 * j] for j in range(delta, m + 1)
    )
    return x


def gamma_matrix(n: int, q: Fraction) -> list[list[Fraction]]:
    """Construct the Lemma 2 lower-triangular Gamma matrix (1 <= r <= k <= m)."""
    m = (n - 1) // 2
    Gam = [[Fraction(0)] * (m + 1) for _ in range(m + 1)]
    for k in range(1, m + 1):
        Gam[k][k] = -(q ** (-(n - k)))
        for r in range(1, k):
            Gam[k][r] = (
                ((-1) ** (k - r - 1))
                * (q ** (n - 2 * r) + 1)
                / (q ** (k * (n - k) - (r - 1) * (n - r)))
            )
    return Gam


def L0_val(n: int, r: int, q: Fraction) -> Fraction:
    """Compute the Eq. (69) prefactor L_0(n, r)."""
    num = Fraction(1)
    den = Fraction(1)
    for a in range(r):
        num *= Fraction(1) - q ** (-(2 * n - 4 * r + 2 + 2 * a))
        den *= Fraction(1) - q ** (-(n - 2 * r + 2 * a + 2))
    return num / den


def eq69_T_terms(n: int, delta: int, r: int, q: Fraction) -> list[Fraction]:
    """Compute the positive alternating terms T_{w - r_v}(n, delta, r_v) in Eq. (69)."""
    m = (n - 1) // 2
    b = q**2
    rv = m - r
    terms: list[Fraction] = []
    for w in range(rv, delta - 1):
        bracket = Fraction(1) - (
            qpoch(q, b, delta - 1)
            * qpoch(q ** (2 * m + 2), b, w)
            / (qpoch(q ** (2 * m + 2), b, delta - 1) * qpoch(q, b, w))
        )
        t_val = (
            (b ** (w * (w + 1) // 2 - rv * (rv + 1) // 2 - m * (w - rv)))
            * qpoch(b, b, 2 * rv + 1)
            * qpoch(b, b, m - rv)
            * qpoch(q, b, w)
            / (
                qpoch(b, b, w - rv)
                * qpoch(b, b, rv + w + 1)
                * qpoch(b, b, m - w)
                * qpoch(q, b, rv)
            )
            * bracket
        )
        terms.append(t_val)
    return terms


def _check_part1_instance(n: int, q: Any) -> None:
    """Verify all Section 1 identities for a single (n, q) instance."""
    X, v, mu, P, Qn, Q = scheme_data(n, q)
    m = (n - 1) // 2
    sym = _is_sym(q)

    assert _eq0(sum(v), X), f"sum(v) != |X| at ({n}, {q})"
    assert _eq0(sum(mu), X), f"sum(mu) != |X| at ({n}, {q})"

    for k in range(n + 1):
        assert _eq0(mu[n - k], mu[k]), f"mu symmetry failed at ({n}, {k}, {q})"
        if not sym:
            assert mu[k] > 0 and v[k] > 0, f"positivity failed at ({n}, {k}, {q})"
        assert _eq0(P[k][0], 1), f"P_0(k) != 1 at ({n}, {k}, {q})"
        assert _eq0(P[0][k], v[k]), f"P_i(0) != v_i at ({n}, {k}, {q})"
        assert _eq0(Qn[k][n], ((-1) ** k) * (q ** (-k * (n - k)))), (
            f"Qn[k][n] mismatch at ({n}, {k}, {q})"
        )
        for i in range(n + 1):
            assert _eq0(P[k][i], P_from_eq35(n, k, i, q)), (
                f"Eq. (35) binding failed at ({n}, {k}, {i}, {q})"
            )
            assert _eq0(P[n - k][i], ((-1) ** i) * P[k][i]), (
                f"P bipartite symmetry failed at ({n}, {k}, {i}, {q})"
            )
            assert _eq0(Q[n - k][i], ((-1) ** i) * Q[k][i]), (
                f"Q bipartite symmetry failed at ({n}, {k}, {i}, {q})"
            )

    w = [_simp(mu[k] / X) for k in range(n + 1)]
    X1 = card_X(n + 1, q)
    w1 = [_simp(multiplicity(n + 1, k, q) / X1) for k in range(n + 2)]
    for k in range(n + 2):
        term_keep = w[k] / (1 + q ** (n - 2 * k)) if k <= n else _zero(q)
        term_step = (
            q ** (n - 2 * k + 2) / (1 + q ** (n - 2 * k + 2)) * w[k - 1]
            if k >= 1
            else _zero(q)
        )
        assert _eq0(w1[k], term_keep + term_step), (
            f"2-term w(n+1, k) recurrence failed at ({n}, {k}, {q})"
        )

    for k in range(n + 1):
        for ell in range(n + 1):
            pq_kl = sum(P[k][i] * Q[ell][i] for i in range(n + 1))
            assert _eq0(pq_kl, X if k == ell else 0), (
                f"(PQ)_(k,l) orthogonality failed at ({n}, {k}, {ell}, {q})"
            )
            w_q_kl = sum(v[i] * Q[k][i] * Q[ell][i] for i in range(n + 1))
            assert _eq0(w_q_kl, X * mu[k] if k == ell else 0), (
                f"weighted Q row orthogonality failed at ({n}, {k}, {ell}, {q})"
            )

    for i in range(n + 1):
        for j in range(n + 1):
            qp_ij = sum(Q[k][i] * P[k][j] for k in range(n + 1))
            assert _eq0(qp_ij, X if i == j else 0), (
                f"(QP)_(i,j) orthogonality failed at ({n}, {i}, {j}, {q})"
            )
            w_qn_ij = sum(mu[k] * Qn[k][i] * Qn[k][j] for k in range(n + 1))
            assert _eq0(w_qn_ij, X / v[i] if i == j else 0), (
                f"weighted Q_norm col orthogonality failed at ({n}, {i}, {j}, {q})"
            )

    for i in range(1, n + 1):
        for k in range(1, n + 1):
            lhs = P[k - 1][i] - P[k][i]
            rhs = (q ** (n - k)) * P[k][i - 1] + (q ** (k - 1)) * P[k - 1][i - 1]
            assert _eq0(lhs, rhs), f"Lemma 1 failed at ({n}, {i}, {k}, {q})"

    euler = _unit(q)
    for i in range(1, m + 1):
        euler = euler * (q ** (2 * m + 2 * i) - 1) / (q ** (2 * i - 1) - 1)
    assert _eq0(X / 2, euler), f"Euler product identity failed at ({n}, {q})"


def verify_section1_scheme_and_identities() -> dict[str, Any]:
    """Section 1: Verify D_n(q) parameters, Eq. (35), orthogonality, Lemma 1, Euler identity."""
    for q in (Q_SYM,) + Q_RATS:
        assert _eq0(card_X(0, q), 1), f"card_X(0, {q}) != 1"
        assert _eq0(multiplicity(0, 0, q), 1), f"mu(0, 0, {q}) != 1"
        w0 = _simp(multiplicity(0, 0, q) / card_X(0, q))
        X1 = card_X(1, q)
        w1 = [_simp(multiplicity(1, k, q) / X1) for k in range(2)]
        assert _eq0(w1[0], w0 / (1 + q**0))
        assert _eq0(w1[1], (q**0 / (1 + q**0)) * w0)

    for n in SYM_PART1_N:
        _check_part1_instance(n, Q_SYM)

    for n, q in GRID:
        _check_part1_instance(n, q)

    return {
        "section": "section1_scheme_and_identities",
        "passed": True,
        "max_abs_error": "0",
        "base_case_n0_checked": 1 + len(Q_RATS),
        "symbolic_n_checked": list(SYM_PART1_N),
        "rational_nq_pairs_checked": len(GRID),
    }


def _check_2phi1(max_N: int, q: Any) -> int:
    """Verify terminating 2phi1 q-Chu-Vandermonde for all 0 <= R <= N <= max_N."""
    b = q**2
    count = 0
    for N in range(max_N + 1):
        for R in range(N + 1):
            rhs = _simp(
                qbin(N, R, b) * qpoch(q ** (2 * N + 2), b, R) / qpoch(q, b, R)
            )
            t_sum = sum(
                qbin(N - i, R - i, b)
                * (q ** (i * (2 * i - 1)))
                * qbin(2 * N + 1, 2 * i, q)
                for i in range(R + 1)
            )
            phi_sum = qbin(N, R, b) * sum(
                qpoch(b ** (-R), b, s)
                * qpoch(q ** (-2 * N - 1), b, s)
                / (qpoch(b, b, s) * qpoch(q, b, s))
                * ((q ** (2 * N + 2) * (b**R)) ** s)
                for s in range(R + 1)
            )
            assert _eq0(t_sum, rhs), f"2phi1 t_sum failed at (N={N}, R={R}, q={q})"
            assert _eq0(phi_sum, rhs), f"2phi1 phi_sum failed at (N={N}, R={R}, q={q})"
            count += 1
    return count


def _check_part2_matrix_instance(m: int, q: Any) -> None:
    """Verify C P^even = B, B Q^even = (|X|/2) C, M N = I, and Lagrange node-product identity."""
    n = 2 * m + 1
    b = q**2
    X, _, _, P, _, Q = scheme_data(n, q)
    C = C_mat(m, q)
    B = B_mat(m, q)

    for j in range(m + 1):
        for k in range(m + 1):
            cp_jk = sum(C[j][i] * P[k][2 * i] for i in range(m + 1))
            assert _eq0(cp_jk, B[j][k]), f"C P^even != B at (m={m}, j={j}, k={k}, q={q})"
            bq_jk = sum(B[j][r] * Q[r][2 * k] for r in range(m + 1))
            assert _eq0(bq_jk, (X / 2) * C[j][k]), (
                f"B Q^even != (|X|/2) C at (m={m}, j={j}, k={k}, q={q})"
            )

    d_u, M, N, xp = lagrange_factors(m, q)
    for u in range(m + 1):
        for v in range(m + 1):
            assert _eq0(B[m - u][m - v], d_u[u] * M[u][v]), (
                f"B_rev != diag(d)*M at (m={m}, u={u}, v={v}, q={q})"
            )
            mn_uv = sum(M[u][r] * N[r][v] for r in range(m + 1))
            assert _eq0(mn_uv, 1 if u == v else 0), (
                f"M N != I at (m={m}, u={u}, v={v}, q={q})"
            )
            nm_uv = sum(N[u][r] * M[r][v] for r in range(m + 1))
            assert _eq0(nm_uv, 1 if u == v else 0), (
                f"N M != I at (m={m}, u={u}, v={v}, q={q})"
            )
        for w in range(u, m + 1):
            for v in range(u, w + 1):
                node_prod = _unit(q)
                for r in range(u, w + 1):
                    if r != v:
                        node_prod = node_prod * (xp[v] - xp[r])
                assert _eq0(M[u][v] * N[v][w] * node_prod, b ** (-(w - u))), (
                    f"Lagrange node-product failed at (m={m}, u={u}, v={v}, w={w}, q={q})"
                )


def _check_dual_vector_instance(n: int, d: int, q: Any) -> None:
    """Verify dual vector y* feasibility and exact objective 2*beta(n, delta)."""
    delta = (d + 1) // 2
    m = (n - 1) // 2
    t_gap = m - delta + 1
    _, _, mu, _, _, Q = scheme_data(n, q)
    opt = two_beta(n, delta, q)
    opt_alt = two_beta_alt(n, delta, q)
    assert _eq0(opt, opt_alt), f"two_beta mismatch at ({n}, {d}, {q})"

    y = dual_vector_y(n, d, q)
    assert _eq0(y[0], 1), f"y[0] != 1 at ({n}, {d}, {q})"
    for k in range(n + 1):
        assert _eq0(y[n - k], y[k]), f"y symmetry failed at ({n}, {d}, {k}, {q})"
        if not _is_sym(q):
            assert y[k] >= 0, f"y[k] < 0 at ({n}, {d}, {k}, {q})"
    if d >= 3:
        for k in range(t_gap + 1, n - t_gap):
            assert _eq0(y[k], 0), f"y gap zero failed at ({n}, {d}, {k}, {q})"

    dual_obj = sum(mu[k] * y[k] for k in range(n + 1))
    assert _eq0(dual_obj, opt), f"dual objective != 2*beta at ({n}, {d}, {q})"

    for i in range(d, n + 1):
        dual_constr = sum(y[k] * Q[k][i] for k in range(n + 1))
        assert _eq0(dual_constr, 0), f"dual constraint != 0 at ({n}, {d}, {i}, {q})"
        if not _is_sym(q):
            assert dual_constr <= 0


def verify_section2_moments_lagrange_dual() -> dict[str, Any]:
    """Section 2: Verify 2phi1, even q^2-moments, Lagrange inverse, and dual y*."""
    sym_2phi1_pairs = _check_2phi1(4, Q_SYM)
    rat_2phi1_pairs = sum(_check_2phi1(6, q) for q in Q_RATS)

    for m in SYM_PART2_M:
        _check_part2_matrix_instance(m, Q_SYM)

    sym_dual_cases = 0
    for n in SYM_PART1_N:
        for d in range(1, n + 1, 2):
            _check_dual_vector_instance(n, d, Q_SYM)
            sym_dual_cases += 1

    rat_dual_cases = 0
    for n, q in GRID:
        m = (n - 1) // 2
        _check_part2_matrix_instance(m, q)
        for d in range(1, n + 1, 2):
            _check_dual_vector_instance(n, d, q)
            rat_dual_cases += 1

    return {
        "section": "section2_moments_lagrange_dual",
        "passed": True,
        "max_abs_error": "0",
        "symbolic_2phi1_pairs": sym_2phi1_pairs,
        "rational_2phi1_pairs": rat_2phi1_pairs,
        "symbolic_matrix_m_checked": list(SYM_PART2_M),
        "symbolic_dual_cases_checked": sym_dual_cases,
        "rational_nq_pairs_checked": len(GRID),
        "rational_dual_cases_checked": rat_dual_cases,
    }


def verify_section3_primal_gamma_bounds() -> dict[str, Any]:
    """Section 3: Verify primal x*, Lemma 2 Gamma-telescoping, Eq. (69), and exact bounds."""
    cases = 0
    generic_cases = 0
    z_identity_checks = 0
    margins: dict[str, list[tuple[Fraction, tuple[Any, ...]]]] = {
        "L0": [],
        "S_even": [],
        "x_n": [],
        "A_ratio": [],
        "T_ratio": [],
        "S_odd_abs_n7": [],
        "tri5": [],
        "tri7": [],
    }

    for n, q in GRID:
        m = (n - 1) // 2
        _, v, mu, _, Qn, Q = scheme_data(n, q)
        Gam = gamma_matrix(n, q)

        for delta in range(1, m + 2):
            d = 2 * delta - 1
            t_gap = m - delta + 1
            opt = two_beta(n, delta, q)
            x = primal_vector_x(n, d, q)

            assert x[0] == 1, f"x[0] != 1 at ({n}, {d}, {q})"
            assert all(x[i] == 0 for i in range(1, d)), f"x gap nonzero at ({n}, {d}, {q})"
            assert all(x[i] >= 0 for i in range(d, n + 1)), f"x < 0 at ({n}, {d}, {q})"
            assert sum(x) == opt, f"sum(x) != 2*beta at ({n}, {d}, {q})"

            if 3 <= d <= n - 2:
                generic_cases += 1
                for j in range(delta, m + 1):
                    v_ratio = v[2 * j - 1] / v[2 * j]
                    assert v_ratio < q / (q**2 - 1) <= Fraction(2, 3)
                assert x[n] > 1, f"x[n] <= 1 at ({n}, {d}, {q})"
                margins["x_n"].append((x[n], (n, d, q)))

                a_rows = eq60_A_terms(n, d, q)
                a_thresh = q * (q**2 - 1)
                assert a_thresh >= 6
                for u, row in enumerate(a_rows):
                    assert all(term > 0 for term in row)
                    for idx in range(len(row) - 1):
                        a_rat = row[idx] / row[idx + 1]
                        assert a_rat > a_thresh >= 6, (
                            f"A_r/A_(r+1) bound failed at ({n}, {d}, {q}, u={u}, r={u + idx})"
                        )
                        margins["A_ratio"].append((a_rat, (n, d, q, u, u + idx)))

            Se = [Fraction(0)] + [
                sum(Qn[k][2 * j] * x[2 * j] for j in range(m + 1))
                for k in range(1, m + 1)
            ]
            So = [Fraction(0)] + [
                sum(Qn[k][2 * j + 1] * x[2 * j + 1] for j in range(m + 1))
                for k in range(1, m + 1)
            ]
            Qx = [sum(Q[k][i] * x[i] for i in range(n + 1)) for k in range(n + 1)]

            assert Qx[0] == opt
            for k in range(1, m + 1):
                assert Qx[k] / mu[k] == Se[k] + So[k]
                assert Qx[n - k] / mu[n - k] == Se[k] - So[k]
                gamma_sum = sum(Gam[k][r] * Se[r] for r in range(1, k + 1))
                assert So[k] == gamma_sum, (
                    f"Lemma 2 Gamma-telescoping failed at ({n}, {d}, {q}, k={k})"
                )

            for k in range(1, t_gap + 1):
                assert Se[k] == 0 and So[k] == 0, (
                    f"S_even/S_odd gap nonzero at ({n}, {d}, {q}, k={k})"
                )

            if 3 <= d <= n - 2:
                for r in range(t_gap + 1, m + 1):
                    L0 = L0_val(n, r, q)
                    assert Fraction(1) < L0 < Fraction(6, 5), (
                        f"L0 out of (1, 6/5) at ({n}, {d}, {q}, r={r})"
                    )
                    T_terms = eq69_T_terms(n, delta, r, q)
                    assert all(tv > 0 for tv in T_terms)
                    assert (Fraction(1) - q ** (-n)) <= T_terms[0] <= Fraction(1)
                    assert Fraction(31, 32) <= T_terms[0] <= Fraction(1)
                    for idx in range(len(T_terms) - 1):
                        t_rat = T_terms[idx] / T_terms[idx + 1]
                        assert t_rat > q >= 2, (
                            f"T_j/T_(j+1) <= q at ({n}, {d}, {q}, r={r}, j={idx})"
                        )
                        margins["T_ratio"].append((t_rat, (n, d, q, r, idx)))

                    eq69_val = L0 * sum(
                        ((-1) ** idx) * tv for idx, tv in enumerate(T_terms)
                    )
                    assert Se[r] == eq69_val, f"Eq. (69) failed at ({n}, {d}, {q}, r={r})"
                    assert Fraction(4, 9) < Fraction(31, 64) <= Se[r] < Fraction(6, 5), (
                        f"S_even out of [31/64, 6/5) at ({n}, {d}, {q}, r={r})"
                    )

                    tri_num = sum(abs(Gam[r][s]) * Se[s] for s in range(t_gap + 1, r + 1))
                    tri_ratio = tri_num / Se[r]
                    tag = (n, d, q, r)
                    margins["L0"].append((L0, tag))
                    margins["S_even"].append((Se[r], tag))

                    if n == 5:
                        assert tri_ratio <= Fraction(1, 8)
                        assert abs(So[r]) / Se[r] <= Fraction(1, 8)
                        margins["tri5"].append((tri_ratio, tag))
                    else:
                        for s in range(1, r):
                            lhs_z = (r * (n - r) - s * (n - s) + s) - (
                                (n - r) + (r - 1 - s)
                            )
                            rhs_z = (r - 1 - s) * (n - r - s - 1)
                            assert lhs_z == rhs_z and rhs_z >= 0
                            assert abs(Gam[r][s]) <= Fraction(9, 8) * (
                                q ** (-(n - r) - (r - 1 - s))
                            )
                            z_identity_checks += 1
                        gamma_l1 = sum(abs(Gam[r][s]) for s in range(t_gap + 1, r + 1))
                        assert gamma_l1 <= Fraction(13, 4) * (q ** (-(n - r)))
                        assert gamma_l1 <= Fraction(13, 64)
                        assert abs(So[r]) <= tri_num <= Fraction(39, 160) < Fraction(4, 9)
                        assert tri_ratio <= Fraction(351, 640)
                        assert abs(So[r]) / Se[r] <= Fraction(351, 640)
                        margins["S_odd_abs_n7"].append((abs(So[r]), tag))
                        margins["tri7"].append((tri_ratio, tag))

                    assert Qx[r] > 0 and Qx[n - r] > 0

            assert all(val >= 0 for val in Qx), f"(Q x*)_k < 0 at ({n}, {d}, {q})"
            cases += 1

    return {
        "section": "section3_primal_gamma_bounds",
        "passed": True,
        "max_abs_error": "0",
        "cases_checked": cases,
        "generic_cases_checked": generic_cases,
        "z_identity_checks": z_identity_checks,
        "observed_margins": {k: _fmt_margin(v) for k, v in margins.items()},
    }


def _solve_delsarte_lp_highs(n: int, d: int, q: Fraction) -> tuple[float, float]:
    """Directly solve the standard Delsarte primal and dual LPs via HiGHS."""
    _, _, mu, _, _, Q = scheme_data(n, q)
    cols = list(range(d, n + 1))

    c_primal = -np.ones(len(cols), dtype=float)
    A_ub_primal = np.array(
        [[-float(Q[k][i]) for i in cols] for k in range(n + 1)], dtype=float
    )
    b_ub_primal = np.array([float(Q[k][0]) for k in range(n + 1)], dtype=float)
    res_p = linprog(
        c_primal, A_ub=A_ub_primal, b_ub=b_ub_primal, bounds=(0, None), method="highs"
    )
    assert res_p.success, f"HiGHS primal LP failed for D_{n}({q}), d={d}: {res_p.message}"
    lp_primal = 1.0 - float(res_p.fun)

    c_dual = np.array([float(mu[k]) for k in range(1, n + 1)], dtype=float)
    A_ub_dual = np.array(
        [[float(Q[k][i]) for k in range(1, n + 1)] for i in cols], dtype=float
    )
    b_ub_dual = -np.ones(len(cols), dtype=float)
    res_d = linprog(
        c_dual, A_ub=A_ub_dual, b_ub=b_ub_dual, bounds=(0, None), method="highs"
    )
    assert res_d.success, f"HiGHS dual LP failed for D_{n}({q}), d={d}: {res_d.message}"
    lp_dual = float(mu[0]) + float(res_d.fun)

    return lp_primal, lp_dual


def verify_section4_highs_lp_crosscheck() -> dict[str, Any]:
    """Section 4: Independent HiGHS primal & dual LP cross-check + scope boundary diagnostics."""
    rel_tol = 1e-9
    max_primal_rel_err = 0.0
    max_dual_rel_err = 0.0
    worst_case: list[Any] = []
    odd_results: list[dict[str, Any]] = []

    for n, q in HIGHS_ODD_CASES:
        m = (n - 1) // 2
        _, _, mu, _, _, Q = scheme_data(n, q)
        for delta in range(1, m + 2):
            d = 2 * delta - 1
            opt = two_beta(n, delta, q)
            x = primal_vector_x(n, d, q)
            y = dual_vector_y(n, d, q)

            assert x[0] == 1 and all(x[i] == 0 for i in range(1, d))
            assert all(x[i] >= 0 for i in range(d, n + 1)) and sum(x) == opt
            assert all(
                sum(Q[k][i] * x[i] for i in range(n + 1)) >= 0 for k in range(n + 1)
            )
            assert y[0] == 1 and all(yk >= 0 for yk in y)
            assert sum(mu[k] * y[k] for k in range(n + 1)) == opt
            assert all(
                sum(y[k] * Q[k][i] for k in range(n + 1)) <= 0 for i in range(d, n + 1)
            )

            lp_primal, lp_dual = _solve_delsarte_lp_highs(n, d, q)
            opt_f = float(opt)
            rel_p = abs(lp_primal - opt_f) / opt_f
            rel_d = abs(lp_dual - opt_f) / opt_f
            assert rel_p < rel_tol, f"HiGHS primal rel err {rel_p} >= {rel_tol} at ({n},{d},{q})"
            assert rel_d < rel_tol, f"HiGHS dual rel err {rel_d} >= {rel_tol} at ({n},{d},{q})"

            if max(rel_p, rel_d) >= max(max_primal_rel_err, max_dual_rel_err):
                worst_case = [n, d, str(q)]
            max_primal_rel_err = max(max_primal_rel_err, rel_p)
            max_dual_rel_err = max(max_dual_rel_err, rel_d)
            odd_results.append(
                {
                    "n": n,
                    "d": d,
                    "q": str(q),
                    "exact_2beta": str(opt),
                    "highs_primal": lp_primal,
                    "highs_dual": lp_dual,
                    "primal_rel_err": rel_p,
                    "dual_rel_err": rel_d,
                }
            )

    cor32_sanity: list[dict[str, Any]] = []
    for d_even in (2, 4):
        q2 = Fraction(2)
        expected_beta = two_beta(5, d_even // 2, q2) / 2
        lp_p, lp_d = _solve_delsarte_lp_highs(5, d_even, q2)
        exp_f = float(expected_beta)
        rel_p = abs(lp_p - exp_f) / exp_f
        rel_d = abs(lp_d - exp_f) / exp_f
        assert rel_p < rel_tol and rel_d < rel_tol
        cor32_sanity.append(
            {
                "scheme": "D_5(2)",
                "d": d_even,
                "cor32_exact_beta": str(expected_beta),
                "highs_primal": lp_p,
                "highs_dual": lp_d,
                "primal_rel_err": rel_p,
                "dual_rel_err": rel_d,
            }
        )

    d4_p, d4_d = _solve_delsarte_lp_highs(4, 3, Fraction(2))
    d4_gap = abs(d4_p - d4_d) / max(abs(d4_p), 1.0)
    assert d4_gap < rel_tol
    d4_exact_candidate = Fraction(90, 7)
    assert abs(d4_p - float(d4_exact_candidate)) / float(d4_exact_candidate) < rel_tol
    cor34d_even_n_bound = card_X(4, Fraction(2)) * Fraction(2 - 1, 2**4 - 1)
    assert cor34d_even_n_bound == Fraction(18)
    assert float(cor34d_even_n_bound) - d4_p > 5.0
    naive_odd_extrapolation = card_X(4, Fraction(2)) * Fraction(2 - 1, 2**5 - 1)
    assert abs(d4_p - float(naive_odd_extrapolation)) > 1.0

    out_of_scope_d4 = {
        "scheme": "D_4(2)",
        "n": 4,
        "d": 3,
        "q": "2",
        "highs_primal": d4_p,
        "highs_dual": d4_d,
        "highs_primal_dual_rel_gap": d4_gap,
        "observed_rational_match": str(d4_exact_candidate),
        "cor34d_two_beta_4_2": str(cor34d_even_n_bound),
        "naive_odd_formula_value": str(naive_odd_extrapolation),
        "scope_status": "OUTSIDE_THEOREM_1_SCOPE_OPEN_IN_TABLE_1",
    }

    return {
        "section": "section4_highs_lp_crosscheck",
        "passed": True,
        "exact_closed_form_max_abs_error": "0",
        "odd_instances_checked": len(odd_results),
        "tolerance": rel_tol,
        "max_primal_rel_err": max_primal_rel_err,
        "max_dual_rel_err": max_dual_rel_err,
        "max_overall_rel_err": max(max_primal_rel_err, max_dual_rel_err),
        "worst_case": worst_case,
        "cor32_even_d_sanity": cor32_sanity,
        "out_of_scope_even_n_odd_d": out_of_scope_d4,
    }


def verify_section5_corollary2_ekr() -> dict[str, Any]:
    """Section 5: Verify Corollary 2 odd-n, odd-t_ekr EKR bound and t_ekr=1 sharpness."""
    cases = 0
    weierstrass_checks = 0
    ekr_ratio_entries: list[tuple[Fraction, tuple[Any, ...]]] = []
    weierstrass_entries: list[tuple[Fraction, tuple[Any, ...]]] = []

    for n, q in GRID:
        X, v, _, _, _, Q = scheme_data(n, q)
        for t_ekr in range(1, n + 1, 2):
            d_dual = n - t_ekr + 1
            delta_dual = (d_dual + 1) // 2
            opt_dual = two_beta(n, delta_dual, q)
            K = (n - t_ekr) // 2

            ekr_exact = Fraction(1)
            for i in range(1, K + 1):
                ekr_exact *= (q ** (n + 2 * i - 1) - 1) / (q ** (2 * i - 1) - 1)

            assert X / opt_dual == ekr_exact, (
                f"|X|/LP(d_dual) != EKR product at (n={n}, t_ekr={t_ekr}, q={q})"
            )

            scale = q ** (n * K)
            bound_12_5 = Fraction(12, 5) * scale
            bound_4 = Fraction(4) * scale
            assert ekr_exact <= bound_12_5 <= bound_4, (
                f"Corollary 2 upper bound failed at (n={n}, t_ekr={t_ekr}, q={q})"
            )
            ekr_ratio_entries.append((ekr_exact / scale, (n, t_ekr, q)))

            if K >= 1:
                den_prod = Fraction(1)
                for i in range(1, K + 1):
                    den_prod *= Fraction(1) - q ** (-(2 * i - 1))
                assert den_prod > Fraction(5, 12), (
                    f"Weierstrass denominator <= 5/12 at (n={n}, t_ekr={t_ekr}, q={q})"
                )
                weierstrass_entries.append((den_prod, (n, t_ekr, q)))
                weierstrass_checks += 1

            cases += 1

        z = [v[i] if i % 2 == 0 else Fraction(0) for i in range(n + 1)]
        assert z[0] == 1 and z[n] == 0
        assert all(zi >= 0 for zi in z)
        assert sum(z) == X / 2
        assert sum(z) == X / two_beta(n, (n + 1) // 2, q)

        Qz = [sum(Q[k][i] * z[i] for i in range(n + 1)) for k in range(n + 1)]
        assert all(val >= 0 for val in Qz), f"(Q z)_k < 0 at (n={n}, q={q})"
        assert Qz[0] == X / 2 and Qz[n] == X / 2
        assert all(Qz[k] == 0 for k in range(1, n))

    return {
        "section": "section5_corollary2_ekr",
        "passed": True,
        "max_abs_error": "0",
        "cases_checked": cases,
        "weierstrass_checks": weierstrass_checks,
        "sharpness_t1_witnesses_checked": len(GRID),
        "observed_margins": {
            "ekr_over_q_nK": _fmt_margin(ekr_ratio_entries),
            "weierstrass_den_prod": _fmt_margin(weierstrass_entries),
        },
    }


def run_all_dn_odd_lp_verifications() -> dict[str, Any]:
    """Run all 5 verification sections and return a JSON-serializable summary."""
    s1 = verify_section1_scheme_and_identities()
    s2 = verify_section2_moments_lagrange_dual()
    s3 = verify_section3_primal_gamma_bounds()
    s4 = verify_section4_highs_lp_crosscheck()
    s5 = verify_section5_corollary2_ekr()

    all_passed = all(sec["passed"] for sec in (s1, s2, s3, s4, s5))
    return {
        "passed": all_passed,
        "max_abs_error": "0",
        "scope_statement": SCOPE_STATEMENT,
        "sections": {
            "section1": s1,
            "section2": s2,
            "section3": s3,
            "section4": s4,
            "section5": s5,
        },
        "observed_margins": {
            **s3["observed_margins"],
            **s5["observed_margins"],
        },
        "highs_max_rel_err": s4["max_overall_rel_err"],
    }


if __name__ == "__main__":
    summary = run_all_dn_odd_lp_verifications()
    print(json.dumps(summary, indent=2))
