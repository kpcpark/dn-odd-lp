# Exact Delsarte LP Optimum for Odd-Rank, Odd-Distance Dual Polar Schemes `D_n(q)`

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`5,869` total lines across `5` modular proof files plus barrel entry, `149` `theorem`/`lemma` declarations, `0` `sorry` placeholders, `0` proof linter warnings, `43` audited principal theorems depending strictly on `[propext, Classical.choice, Quot.sound]`), accompanied by an exact symbolic, rational, and HiGHS LP Python verification suite (`numpy`, `scipy`, `sympy`, `fractions.Fraction`, `10/10` `pytest` passing, `max_abs_error = 0`) and a self-contained full-proof manuscript (`paper/Main.tex`).

> **Exact Delsarte Linear Programming Optimum for Odd-Rank, Odd-Distance Dual Polar Schemes `D_n(q)` and Odd-Parity Erdős–Ko–Rado Bounds**
> Yoon-Jong Lee (2026)
> Resolving the sole explicitly stated Section 3 conjecture of Kai-Uwe Schmidt and Charlene Weiß, *The linear programming optimum for packings in classical association schemes* ([`arXiv:2508.12806v2`](https://arxiv.org/abs/2508.12806), March 27, 2026; anchored in *Combinatorial Theory* 3(1) (2023), [`arXiv:2203.06709v2`](https://arxiv.org/abs/2203.06709) Corollary 3.4(d)), and filling the missing odd-`n`, odd-`t_ekr` Erdős–Ko–Rado parity in Corollary 3.4(7)/(g) and Proposition 3.5(3)/(c).

- **Repository:** [`kpcpark/dn-odd-lp`](https://github.com/kpcpark/dn-odd-lp)
- **Concept DOI (all versions):** [`10.5281/zenodo.24724320`](https://doi.org/10.5281/zenodo.24724320)
- **Version DOI (`v1.0.0`):** [`10.5281/zenodo.24724321`](https://doi.org/10.5281/zenodo.24724321)

---

## 1. Main Theorems Formalized

1. **Table 1/2 and Eq. (35) Parameter Binding (`table2_and_eq35_binding`, `genPoly_orthogonality`, `PQ_orthogonality`, `lemma1_P_recurrence`):**
   - Exact parameter binding to `arXiv:2508.12806v2` Tables 1–2 ($p = q, e = -1$; Brouwer–Cohen–Neumaier shifted convention $`e_{\mathrm{BCN}} = 0`$) and Eq. (35) for the hyperbolic dual polar scheme $`D_n(q)`$ with $`\lvert X^{(n)} \rvert = (-1; q)_n`$ (including $`\lvert X^{(0)} \rvert = 1`$).
   - Elementary $n$-induction proof of generating-function orthogonality, $PQ = QP = \lvert X \rvert I$, weighted $Q$-orthogonality, Lemma 1 four-term recurrence, the odd Euler product, and Delsarte weak duality.

2. **Even $q^2$-Moments, Terminating $`{}_2\phi_1`$, Lagrange Inverse $B^{-1}$, and Dual Optimal Vector $y^*$ (`CP_even_eq_B`, `BQ_even_eq_half_cardX_C`, `MN_eq_identity`, `dualVec_feasible`, `dualVec_obj`):**
   - Formal power series (`PowerSeries ℝ`, zero convergence hypotheses) plus terminating $`{}_2\phi_1`$ $q$-Chu–Vandermonde derivation of $`C P^{\mathrm{even}} = B`$ and $`B Q^{\mathrm{even}} = \frac{\lvert X \rvert}{2} C`$.
   - Explicit closed-form inverse $M N = N M = I$ proved purely by Lagrange interpolation at the distinct nodes $`x_r = q^{2r} + q^{-2r-2}`$ (requiring zero $`{}_3\phi_2`$ transformations), yielding a self-contained dual optimal vector $y^*$ attaining $2\beta(n, \delta)$.

3. **Odd-Coupled Primal Vector $x^*$, Lemma 2 $\Gamma$-Telescoping, and Uniform Real $q \ge 2$ Dominance (`lemma2_gamma_telescoping`, `S_even_eq69`, `L0_bounds`, `S_even_bounds`, `abs_S_odd_lt_S_even`, `primalVec_feasible`):**
   - Pairing Eq. (60) even entries $`x^*_{2j}`$ with the odd coupling $`x^*_{2j-1} = \frac{v_{2j-1}}{v_{2j}} x^*_{2j}`$ and antipodal balance $`x^*_n = 1 + \sum_{j=\delta}^m (1 - \frac{v_{2j-1}}{v_{2j}}) x^*_{2j} > 1`$ splits the MacWilliams transform into $`\frac{(Q x^*)_k}{\mu_k} = S_{\mathrm{even}}(k) + S_{\mathrm{odd}}(k)`$ and $`\frac{(Q x^*)_{n-k}}{\mu_{n-k}} = S_{\mathrm{even}}(k) - S_{\mathrm{odd}}(k)`$.
   - Lemma 2 collapses $`S_{\mathrm{odd}}(k) = \sum_{r=1}^k \Gamma_{k,r} S_{\mathrm{even}}(r)`$ via an exact lower-triangular $\Gamma$-telescoping law, forcing immediate vanishing on $`1 \le k \le t_{\mathrm{gap}}`$.
   - Uniform elementary bounds for all real $q \ge 2$ establish $`1 < L_0 < \frac{6}{5}`$, $`\frac{4}{9} < \frac{31}{64} \le S_{\mathrm{even}}(r) < \frac{6}{5}`$, $`\lvert S_{\mathrm{odd}}(2) \rvert \le \frac{1}{8} S_{\mathrm{even}}(2)`$ at $n = 5$, and $`\lvert S_{\mathrm{odd}}(k) \rvert \le \frac{13}{64} \cdot \frac{6}{5} = \frac{39}{160} < \frac{4}{9} < S_{\mathrm{even}}(k)`$ for all $n \ge 7$.

4. **Theorem 1 — Complete Resolution of `arXiv:2508.12806v2` Section 3 Conjecture (`theorem1_dn_odd_lp_optimum`):**
   - For every real $q \ge 2$ (covering all prime powers $q \ge 2$), every odd $n = 2m + 1 \ge 1$, and every odd $d = 2\delta - 1$ with $1 \le d \le n$:
     $`\mathrm{LP}_{D_n(q)}(d) = 2\beta\!\left(n, \frac{d+1}{2}\right) = \lvert X \rvert \prod_{i=1}^{(d-1)/2} \frac{q^{2i-1}-1}{q^{n+2i-1}-1} = 2 \prod_{i=\delta}^{m} \frac{q^{2m+2i}-1}{q^{2i-1}-1}`$.
   - Combined with Schmidt–Weiß Corollary 3.2(2)/(b) (even $d$), this completely determines the Delsarte LP optimum of odd-rank $`D_n(q)`$ for all $1 \le d \le n$.

5. **Corollary 2 — Missing Odd-`n`, Odd-`t_ekr` EKR Bound and $`t_{\mathrm{ekr}} = 1`$ Sharpness (`delsarte_clique_coclique`, `corollary2_dn_odd_ekr_bound`, `corollary2_t1_sharpness_witness`):**
   - For every real $q \ge 2$, odd $n$, and odd $`1 \le t_{\mathrm{ekr}} \le n`$ with $`K := (n - t_{\mathrm{ekr}})/2`$, every $`t_{\mathrm{ekr}}`$-clique-feasible vector $z$ (and every $`t_{\mathrm{ekr}}`$-intersecting family $Y$ of generators in $`D_n(q)`$) obeys $`\sum_i z_i \le \prod_{i=1}^K \frac{q^{n+2i-1}-1}{q^{2i-1}-1} \le \frac{12}{5} q^{n K} \le 4 q^{n K}`$, with exact sharpness $`\lvert X \rvert / 2`$ at $`t_{\mathrm{ekr}} = 1`$ witnessed by the bipartite half ($`z_{2j} = v_{2j}`$, $`z_{2j+1} = 0`$).

6. **Explicit Open Boundaries Retained:**
   - The remaining four classical polar-space families from Table 1 of `arXiv:2508.12806v2` not covered by Theorem 3.1 and Corollary 3.2 remain open: $`B_n(q)/C_n(q)`$ for even $d$, $`D_n(q)`$ for even $n$ and odd $d$ (along with the even-`n`, even-`t_ekr` EKR parity; e.g., at $`D_4(2), d = 3`$, HiGHS confirms $`\mathrm{LP} = \frac{90}{7} < 18 = 2\beta(4, 2)`$), $`{}^2A_{2n}(q)`$, and $`{}^2D_{n+1}(q)`$.
   - The non-geometric formal parameter interval $1 < q < 2$, combinatorial packing tightness versus 3-point Terwilliger SDP bounds for generic odd $3 \le d \le n - 2$, and tightening $12/5$ toward $\prod_{i=1}^{\infty}(1 - 2^{-(2i-1)})^{-1} \approx 2.38423$ remain open.

---

## 2. Repository Layout

| Path | Lines | Thms/Lems | Scope |
| :--- | ---: | ---: | :--- |
| `DnOddLP.lean` | 87 | 1 | Barrel entry & `main_dn_odd_lp_summary` |
| `DnOddLP/Basic.lean` | 1,319 | 56 | $q$-Pochhammer and $q$-binomial, Table 1/2 & Eq. (35), $`PQ = QP = \lvert X \rvert I`$, Lemma 1, weak duality |
| `DnOddLP/Moments.lean` | 1,503 | 37 | `PowerSeries ℝ`, $`{}_2\phi_1`$ $q$-Chu–Vandermonde, $`C P^{\mathrm{even}} = B`$, Lagrange $M N = I$, dual $y^*$ |
| `DnOddLP/Primal.lean` | 1,897 | 29 | Alternating sandwich, $d \in \{1, n\}$, Eq. (60) positivity, odd coupling, Lemma 2 $\Gamma$-telescoping, Eq. (69) |
| `DnOddLP/Bounds.lean` | 703 | 20 | Finite Weierstrass, $`L_0 \in (1, \frac{6}{5})`$, $`S_{\mathrm{even}} \in [\frac{31}{64}, \frac{6}{5})`$, $n = 5$ & $n \ge 7$ dominance, `primalVec_feasible` |
| `DnOddLP/Main.lean` | 360 | 6 | `table2_and_eq35_binding`, Theorem 1, clique–coclique, Corollary 2 & $`t_{\mathrm{ekr}} = 1`$ sharpness |
| `scripts/check_axioms.lean` | 62 | — | `#print axioms` audit over 43 principal theorems |
| `verify/dn_odd_lp_verify.py` | 1,072 | — | Exact `SymPy` / `Fraction` + `scipy` (HiGHS) verification suite |
| `verify/run_verify.py` & `verify/test_dn_odd_lp_verify.py` | 237 | — | Standalone CLI runner & 10 deterministic `pytest` checks (`max_abs_error = 0`) |
| `paper/Main.tex` | — | — | Self-contained full-proof manuscript with AI disclosure & open boundaries |

*(Total standalone Lean codebase: `5,782` lines across the 5 implementation modules plus the `87`-line barrel `DnOddLP.lean`, totaling `5,869` lines and `149` `theorem`/`lemma` declarations in independent namespace `DnOddLP`.)*

---

## 3. Quick Reproduction

### Lean 4.36.0 Kernel and Axiom Verification
Requires [elan / Lean 4.36.0](https://github.com/leanprover/elan) matching `lean-toolchain` and pinned Mathlib4 (`lake-manifest.json`):
```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```
All `43` audited principal theorems depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry` placeholders, zero proof linter warnings, and zero custom or `native_decide` axioms.

### Python Exact Symbolic, Rational, and HiGHS Verification
Requires Python 3.10+ with `numpy`, `scipy`, `sympy`, and `pytest` (`verify/requirements.txt`). Floating-point `scipy.optimize.linprog` (HiGHS) performs independent primal/dual LP cross-checks across `31` odd instances (`max_rel_err < 1e-9`), `D_5(2)` even-distance checks, and the out-of-scope even-rank instance `D_4(2), d = 3` (`90/7 < 18`); all symbolic `q` identities, `52` `(n, q)` rational pairs, `198` odd `(n, d, q)` instances, `224` $`{}_2\phi_1`$ pairs, analytic margins, and Corollary 2 bounds/witnesses are certified in exact `sympy` / `fractions.Fraction` arithmetic (`max_abs_error == "0"`):
```bash
pip install -r verify/requirements.txt
python verify/run_verify.py
pytest verify/test_dn_odd_lp_verify.py -v
```

### Manuscript Compilation
```bash
pdflatex paper/Main.tex
pdflatex paper/Main.tex
```

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: exploratory proof design, symbolic/rational and HiGHS verification scripts in Python, the Lean 4.36.0 + Mathlib4 formalization, and the drafting of the manuscript text (`paper/Main.tex`) were predominantly AI-assisted under the direction of the author. The human author selected the Section 3 conjecture from Schmidt and Weiß (`arXiv:2508.12806v2`), defined mathematical correctness standards and verification constraints, audited every exported theorem statement, parameter convention (Tables 1–2, `p = q, e = -1`), HTML/PDF cross-reference, and literature citation against the primary sources, and enforced scope boundaries and publication review throughout. **All mathematical claims and theorems presented in `paper/Main.tex` are independently and deterministically verified** by the Lean 4.36.0 kernel (typechecking against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s) and the standalone exact `sympy` / `fractions.Fraction` / HiGHS verification suite (`max_abs_error = 0`).

---

## 5. Citation

- **Repository:** `https://github.com/kpcpark/dn-odd-lp`
- **Concept DOI (all versions):** `https://doi.org/10.5281/zenodo.24724320`
- **Version DOI (`v1.0.0`):** `https://doi.org/10.5281/zenodo.24724321`
- **Primary Open-Problem Source:** Kai-Uwe Schmidt and Charlene Weiß, *The linear programming optimum for packings in classical association schemes* (`arXiv:2508.12806v2`, March 27, 2026), Section 3 Conjecture; anchored in *Combinatorial Theory* 3(1) (2023), `10.5070/C63160424` (`arXiv:2203.06709v2` Corollary 3.4(d)).

```bibtex
@misc{Lee2026DnOddLP,
  author       = {Lee, Yoon-Jong},
  title        = {Exact Delsarte Linear Programming Optimum for Odd-Rank, Odd-Distance Dual Polar Schemes $D_n(q)$ and Odd-Parity Erd\H{o}s--Ko--Rado Bounds},
  year         = {2026},
  howpublished = {Zenodo preprint and Lean 4 formalization},
  doi          = {10.5281/zenodo.24724321},
  url          = {https://doi.org/10.5281/zenodo.24724321}
}
```
