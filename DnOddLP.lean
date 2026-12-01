import DnOddLP.Basic
import DnOddLP.Moments
import DnOddLP.Primal
import DnOddLP.Bounds
import DnOddLP.Main

/-!
# DnOddLP

Barrel entry module exporting the standalone Lean 4.36.0 + Mathlib4 formalization
resolving Kai-Uwe Schmidt & Charlene Weiß's Section 3 conjecture on the Delsarte
linear programming optimum for odd-rank, odd-distance hyperbolic dual polar schemes
`D_n(q)` and filling the missing odd-`n`, odd-`t_ekr` Erdős–Ko–Rado parity bound
(`arXiv:2508.12806v2`, 27 Mar 2026; anchored in *Combinatorial Theory* 3(1) (2023),
DOI `10.5070/C63160424`, `arXiv:2203.06709v2` Corollary 3.4(d)):

1. **Table 1/2 & Eq. (35) Binding (`DnOddLP.table2_and_eq35_binding`):** exact
   parameter binding to `D_n(q)` (`p = q, e = -1`; Brouwer–Cohen–Neumaier `e_BCN = 0`),
   including `|X|`, valencies `v_i`, first eigenmatrix `P_{i,k}` Eq. (35), and
   `2 β(n, δ)`.
2. **Theorem 1 (`DnOddLP.theorem1_dn_odd_lp_optimum`):** for every real `q ≥ 2`,
   every odd `n`, and every odd `d` with `1 ≤ d ≤ n`, the exact Delsarte LP optimum
   of `D_n(q)` equals `2 β(n, (d + 1) / 2)`. Combined with Schmidt–Weiß Corollary 3.2(2)/(b)
   (even `d`, from Theorem 3.1(3)/(c) on `(1/2)D_n`), this completes odd-rank `D_n(q)`
   for all `1 ≤ d ≤ n`.
3. **Corollary 2 (`DnOddLP.corollary2_dn_odd_ekr_bound`, `DnOddLP.corollary2_t1_sharpness_witness`):**
   fills the missing odd-`n`, odd-`t_ekr` parity in Cor. 3.4(7)/(g) & Prop. 3.5(3)/(c),
   proving `primalObj n z ≤ |X| / (2 β(n, (n - t_ekr)/2 + 1)) = ∏_{i=1}^K (q^{n+2i-1}-1)/(q^{2i-1}-1)
   ≤ (12/5) q^{n K} ≤ 4 q^{n K}` (`K = (n - t_ekr) / 2`) with exact sharpness `|X| / 2`
   at `t_ekr = 1`.
4. **Explicit Open Boundaries (Table 1 polar spaces not covered by Thm. 3.1 & Cor. 3.2):**
   `B_n(q)/C_n(q)` even `d`, `D_n(q)` even `n` odd `d` (and even-`n`, even-`t_ekr` EKR parity),
   `²A_{2n}(q)`, and `²D_{n+1}(q)`.

Zero `sorry`, zero custom `axiom`, zero `native_decide`; standard Lean 4 axioms only.
-/

namespace DnOddLP

/-- Top-level conjunction uniting all principal theorems (Table 1/2 & Eq. (35) binding,
    Theorem 1, Delsarte clique–coclique inequality, Corollary 2, and `t_ekr = 1` sharpness)
    in standalone `DnOddLP`. -/
theorem main_dn_odd_lp_summary :
    -- (1) Explicit Table 1/2 & Eq. (35) binding for D_n(q)
    (∀ {n i k : ℕ}, i ≤ n → k ≤ n → ∀ {q : ℝ}, 1 < q →
      cardX n q = ∏ c ∈ Finset.range n, (1 + q ^ c) ∧
      valency n i q = q ^ Nat.choose i 2 * qBin n i q ∧
      P_mat n i k q =
        (valency n i q / qBin n k q) *
          ∑ l ∈ Finset.range (i + 1),
            (if l ≤ k then
              (-1 : ℝ) ^ l * qBin (n - i) (k - l) q * qBin i l q *
                q ^ ((l : ℤ) * ((l : ℤ) - (i : ℤ)))
            else 0) ∧
      (∀ δ : ℕ, twoBeta n δ q =
        2 * ∏ r ∈ Finset.Icc δ ((n - 1) / 2), (q ^ (n - 1 + 2 * r) - 1) / (q ^ (2 * r - 1) - 1))) ∧
    -- (2) Theorem 1: Exact odd-n, odd-d D_n(q) Delsarte LP optimum = 2 β(n, (d + 1) / 2) for all real q ≥ 2
    (∀ (q : ℝ), 2 ≤ q → ∀ (n d : ℕ), Odd n → Odd d → 1 ≤ d → d ≤ n →
      IsDelsarteLPOptimum n d q (twoBeta n ((d + 1) / 2) q)) ∧
    -- (3) Delsarte clique–coclique inequality for D_n(q)
    (∀ {n t_ekr : ℕ}, 1 ≤ t_ekr → t_ekr ≤ n → ∀ {q : ℝ}, 1 < q →
      ∀ {z x : ℕ → ℝ}, IsEKRCliqueFeasible n t_ekr q z →
        IsPrimalFeasible n (n - t_ekr + 1) q x →
        primalObj n z * primalObj n x ≤ cardX n q) ∧
    -- (4) Corollary 2: Missing odd-n, odd-t_ekr EKR bound ≤ (12/5) q^{n K} ≤ 4 q^{n K}
    (∀ (q : ℝ), 2 ≤ q → ∀ (n t_ekr : ℕ), Odd n → Odd t_ekr → 1 ≤ t_ekr → t_ekr ≤ n →
      ∀ (z : ℕ → ℝ), IsEKRCliqueFeasible n t_ekr q z →
        let d_dual := n - t_ekr + 1
        let K := (n - t_ekr) / 2
        primalObj n z ≤ cardX n q / twoBeta n ((d_dual + 1) / 2) q ∧
        cardX n q / twoBeta n ((d_dual + 1) / 2) q =
          ∏ i ∈ Finset.Icc 1 K, (q ^ (n + 2 * i - 1) - 1) / (q ^ (2 * i - 1) - 1) ∧
        cardX n q / twoBeta n ((d_dual + 1) / 2) q ≤ (12 / 5 : ℝ) * q ^ (n * K) ∧
        (12 / 5 : ℝ) * q ^ (n * K) ≤ 4 * q ^ (n * K)) ∧
    -- (5) Corollary 2 sharpness witness at t_ekr = 1 attaining exact |X| / 2
    (∀ (m : ℕ) {q : ℝ}, 1 < q →
      let n := 2 * m + 1
      IsEKRCliqueFeasible n 1 q (ekrWitnessT1 n q) ∧
      primalObj n (ekrWitnessT1 n q) = cardX n q / 2 ∧
      primalObj n (ekrWitnessT1 n q) = cardX n q / twoBeta n (m + 1) q) :=
  ⟨table2_and_eq35_binding,
   theorem1_dn_odd_lp_optimum,
   delsarte_clique_coclique,
   corollary2_dn_odd_ekr_bound,
   corollary2_t1_sharpness_witness⟩

end DnOddLP
