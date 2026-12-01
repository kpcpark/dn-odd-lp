import DnOddLP.Bounds

/-!
# DnOddLP.Main: Main Theorems (Odd-`n`, Odd-`d` `D_n(q)` Delsarte LP Optimum & Odd-`t_ekr` EKR Bound)

Primary source:
- Kai-Uwe Schmidt & Charlene Weiß, *"The linear programming optimum for packings in classical
  association schemes"*, `arXiv:2508.12806v2` (27 Mar 2026), §3 (Conjecture, Table 1, Table 2, Cor. 3.2(2),
  Eq. (35), Cor. 3.4(7), Prop. 3.5(3)).

## Exact Scope Statement
This formalization proves:
1. **`theorem1_dn_odd_lp_optimum`**: Resolves the sole explicitly stated open conjecture in
   `arXiv:2508.12806v2` §3 — for every real `q ≥ 2`, every odd `n`, and every odd `d` with
   `1 ≤ d ≤ n`, the Delsarte LP optimum of `D_n(q)` equals `2 β(n, (d + 1) / 2)`.
   Together with Corollary 3.2(2) of Schmidt–Weiß (`d` even, from Thm 3.1(3) on `(1/2)D_n`), this completes odd-rank `D_n(q)` for
   all `1 ≤ d ≤ n`.
2. **`corollary2_dn_odd_ekr_bound`** & **`corollary2_t1_sharpness_witness`**: Fills the missing
   odd-`n`, odd-`t_ekr` parity in `arXiv:2508.12806v2` Cor. 3.4(7) & Prop. 3.5(3), proving
   `primalObj n z ≤ |X| / (2 β(n, (n - t_ekr)/2 + 1)) = ∏_{i=1}^K (q^{n+2i-1}-1)/(q^{2i-1}-1)
   ≤ (12/5) q^{n K} ≤ 4 q^{n K}` (`K = (n - t_ekr) / 2`) with exact sharpness `|X| / 2` at
   `t_ekr = 1`.
3. **Explicitly out of scope (Table 1 polar spaces not covered by Thm 3.1 & Cor. 3.2):** `B_n(q)/C_n(q)` even `d`,
   `D_n(q)` even `n` odd `d` (and even-`n`, even-`t_ekr` EKR parity), `²A_{2n}(q)`, and `²D_{n+1}(q)`.
-/

namespace DnOddLP

noncomputable section

open Finset BigOperators

/-! ### 1. Explicit Binding to `arXiv:2508.12806v2` Table 2 & Eq. (35) -/

/-- Explicit parameter binding matching `arXiv:2508.12806v2` Table 1 & Table 2 (`D_n(q)`: `p = q, e = -1`; BCN '89 `e_BCN = 0`)
    and Eq. (35) for the first eigenmatrix `P_mat n i k q`. -/
theorem table2_and_eq35_binding {n i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) {q : ℝ} (hq : 1 < q) :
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
      2 * ∏ r ∈ Finset.Icc δ ((n - 1) / 2), (q ^ (n - 1 + 2 * r) - 1) / (q ^ (2 * r - 1) - 1)) :=
  ⟨rfl, rfl, P_mat_eq_paper_eq35 hi hk hq, fun _ => rfl⟩

/-! ### 2. Main Theorem 1 — Odd-`n`, Odd-`d` `D_n(q)` Delsarte LP Optimum -/

/-- **Theorem 1 (Resolution of `arXiv:2508.12806v2` §3 Conjecture):**
    For all real `q ≥ 2`, every odd `n`, and every odd `d` with `1 ≤ d ≤ n`, the exact Delsarte LP
    optimum of the dual polar scheme `D_n(q)` with minimum distance `d` equals
    `2 β(n, (d + 1) / 2)`. -/
theorem theorem1_dn_odd_lp_optimum (q : ℝ) (hq : 2 ≤ q) (n d : ℕ)
    (hn : Odd n) (hd : Odd d) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    IsDelsarteLPOptimum n d q (twoBeta n ((d + 1) / 2) q) := by
  have hq1 : 1 < q := by linarith
  rcases hn with ⟨m, rfl⟩
  rcases hd with ⟨δ0, rfl⟩
  set δ := δ0 + 1
  have hd_eq : 2 * δ0 + 1 = 2 * δ - 1 := by omega
  have hdiv : (2 * δ0 + 1 + 1) / 2 = δ := by omega
  have hδ1 : 1 ≤ δ := by omega
  have hδm : δ ≤ m + 1 := by omega
  rw [hd_eq, show (2 * δ - 1 + 1) / 2 = δ by omega]
  obtain ⟨hx_feas, hx_obj⟩ := primalVec_feasible (m := m) (δ := δ) hδ1 hδm hq
  have hy_feas := dualVec_feasible (m := m) (δ := δ) hδ1 hδm hq1
  have hy_obj := dualVec_obj (m := m) (δ := δ) hδ1 hδm hq1
  refine ⟨⟨primalVec (2 * m + 1) (2 * δ - 1) q, hx_feas, hx_obj⟩,
          ⟨dualVec (2 * m + 1) (2 * δ - 1) q, hy_feas, hy_obj⟩, ?_, ?_⟩
  · intro x hx
    exact primalObj_le_twoBeta hδ1 hδm hq1 hx
  · intro y hy
    rw [← hx_obj]
    exact delsarte_weak_duality hq1 hx_feas hy

/-! ### 3. Delsarte Clique–Coclique Bound & Odd-`n`, Odd-`t_ekr` EKR Corollary (`Corollary 2`) -/

/-- Primal Delsarte LP feasibility for a `t_ekr`-intersecting (clique / EKR) family in `D_n(q)`:
    support lies in `{0, 1, ..., n - t_ekr}` (distinct `t_ekr` parameter, separate from `t_gap`). -/
def IsEKRCliqueFeasible (n t_ekr : ℕ) (q : ℝ) (z : ℕ → ℝ) : Prop :=
  z 0 = 1 ∧
  (∀ i, n - t_ekr < i → i ≤ n → z i = 0) ∧
  (∀ i, i ≤ n → 0 ≤ z i) ∧
  (∀ k, k ≤ n → 0 ≤ ∑ i ∈ Finset.range (n + 1), Q_mat n k i q * z i)

/-- **Delsarte Clique–Coclique Theorem** for `D_n(q)`:
    For any `t_ekr`-intersecting inner distribution `z` and any `(n - t_ekr + 1)`-packing vector `x`,
    `primalObj n z * primalObj n x ≤ cardX n q`. -/
theorem delsarte_clique_coclique {n t_ekr : ℕ} (_ht1 : 1 ≤ t_ekr) (_htn : t_ekr ≤ n)
    {q : ℝ} (hq : 1 < q) {z x : ℕ → ℝ}
    (hz : IsEKRCliqueFeasible n t_ekr q z) (hx : IsPrimalFeasible n (n - t_ekr + 1) q x) :
    primalObj n z * primalObj n x ≤ cardX n q := by
  rcases hz with ⟨hz0, hzzero, _, hzQ⟩
  rcases hx with ⟨hx0, hxzero, _, hxQ⟩
  set Qz := fun k => ∑ i ∈ Finset.range (n + 1), Q_mat n k i q * z i
  set Qx := fun k => ∑ j ∈ Finset.range (n + 1), Q_mat n k j q * x j
  have hQ0_z : Qz 0 = primalObj n z := by
    dsimp only [Qz]; unfold primalObj
    refine Finset.sum_congr rfl fun i hi => by
      rw [Q_mat_zero_i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hq, one_mul]
  have hQ0_x : Qx 0 = primalObj n x := by
    dsimp only [Qx]; unfold primalObj
    refine Finset.sum_congr rfl fun j hj => by
      rw [Q_mat_zero_i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hq, one_mul]
  have hge_0 : primalObj n z * primalObj n x ≤
      ∑ k ∈ Finset.range (n + 1), Qz k * Qx k / mult n k q := by
    conv_rhs => rw [Finset.sum_range_succ']
    rw [hQ0_z, hQ0_x, mult_zero_eq_one n hq, div_one]
    have htail : 0 ≤ ∑ k ∈ Finset.range n, Qz (k + 1) * Qx (k + 1) / mult n (k + 1) q :=
      Finset.sum_nonneg fun k hk => by
        have hk' : k + 1 ≤ n := by have := Finset.mem_range.mp hk; omega
        exact div_nonneg (mul_nonneg (hzQ (k + 1) hk') (hxQ (k + 1) hk'))
          (le_of_lt (mult_pos hk' hq))
    linarith
  have heval : ∑ k ∈ Finset.range (n + 1), Qz k * Qx k / mult n k q = cardX n q := by
    have hexpand :
        ∑ k ∈ Finset.range (n + 1), Qz k * Qx k / mult n k q =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          z i * x j * ∑ k ∈ Finset.range (n + 1), 1 / mult n k q * Q_mat n k i q * Q_mat n k j q := by
      have h1 :
          ∑ k ∈ Finset.range (n + 1), Qz k * Qx k / mult n k q =
          ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            z i * x j * (1 / mult n k q * Q_mat n k i q * Q_mat n k j q) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [Qz, Qx]
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [hexpand]
    have horth :
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          z i * x j * ∑ k ∈ Finset.range (n + 1), 1 / mult n k q * Q_mat n k i q * Q_mat n k j q =
        ∑ i ∈ Finset.range (n + 1), z i * x i * (cardX n q / valency n i q) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.sum_eq_single i]
      · rw [Q_weighted_orthogonality hi' hi' hq, ite_eq_left rfl]
      · intro j hj hji
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Q_weighted_orthogonality hi' hj' hq, ite_eq_right hji.symm, mul_zero]
      · intro hnot; exact absurd hi hnot
    rw [horth, Finset.sum_range_succ', hz0, hx0, valency_zero, div_one, one_mul, one_mul]
    have hrest : ∑ i ∈ Finset.range n,
        z (i + 1) * x (i + 1) * (cardX n q / valency n (i + 1) q) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
      by_cases hlt : i + 1 < n - t_ekr + 1
      · rw [hxzero (i + 1) (by omega) hlt, mul_zero, zero_mul]
      · rw [hzzero (i + 1) (by omega) hi', zero_mul, zero_mul]
    rw [hrest, zero_add]
  linarith

lemma weierstrass_odd_ekr_den (K : ℕ) {q : ℝ} (hq : 2 ≤ q) :
    5 / 12 < ∏ i ∈ Finset.Icc 1 K, (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) := by
  have hq0 : 0 < q := by linarith
  by_cases hK : K = 0
  · subst hK; simp; norm_num
  · have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have h1 : 1 / 2 ≤ 1 - q ^ (-((2 * 1 - 1 : ℕ) : ℤ)) := by
      simp only [mul_one, show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_one, zpow_neg_one]
      have := (inv_le_inv₀ hq0 (by norm_num : (0 : ℝ) < 2)).mpr hq
      linarith
    have htail_ge : 5 / 6 < ∏ i ∈ Finset.Icc 2 K, (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) := by
      have hre : ∏ i ∈ Finset.Icc 2 K, (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) =
          ∏ j ∈ Finset.range (K - 1), (1 - q ^ (-((3 + 2 * j : ℕ) : ℤ))) :=
        Finset.prod_bij (fun i _ => i - 2)
          (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
          (fun i₁ hi₁ i₂ hi₂ h => by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun j hj => ⟨j + 2, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
          (fun i hi => by rw [Finset.mem_Icc] at hi; congr 4; omega)
      rw [hre]
      have hprod_ge : ∏ j ∈ Finset.range (K - 1), (1 - (1 / 2 : ℝ) ^ (3 + 2 * j)) ≤
          ∏ j ∈ Finset.range (K - 1), (1 - q ^ (-((3 + 2 * j : ℕ) : ℤ))) :=
        prod_le_prod_nonneg _ _ _
          (fun j _ => by have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := 3 + 2 * j); linarith)
          (fun j _ => by
            rw [zpow_neg, zpow_natCast, one_div, inv_pow]
            have hp : (2 : ℝ) ^ (3 + 2 * j) ≤ q ^ (3 + 2 * j) := pow_le_pow_left₀ (by norm_num) hq _
            have := (inv_le_inv₀ (pow_pos hq0 _) (by positivity)).mpr hp
            linarith)
      have hweier := prod_one_sub_ge_one_sub_sum (Finset.range (K - 1))
        (fun j => (1 / 2 : ℝ) ^ (3 + 2 * j))
        (fun j _ => by positivity)
        (fun j _ => pow_le_one₀ (by norm_num) (by norm_num))
      have hsum := geom_sum_odd_half_lt (K - 1)
      linarith
    nlinarith

/-- **Corollary 2 (Missing Odd-`n`, Odd-`t_ekr` EKR Bound in `D_n(q)`):**
    Fills the missing odd-`n`, odd-`t_ekr` parity in `arXiv:2508.12806v2` Cor. 3.4(7) & Prop. 3.5(3):
    for all real `q ≥ 2`, odd `n`, odd `t_ekr` (`1 ≤ t_ekr ≤ n`), letting `d_dual = n - t_ekr + 1`
    and `K = (n - t_ekr) / 2`, every `t_ekr`-intersecting clique-feasible vector `z` satisfies
    `primalObj n z ≤ cardX n q / twoBeta n ((d_dual + 1) / 2) q = ∏_{i=1}^K (q^{n+2i-1}-1)/(q^{2i-1}-1)
    ≤ (12 / 5) * q ^ (n * K) ≤ 4 * q ^ (n * K)`. -/
theorem corollary2_dn_odd_ekr_bound (q : ℝ) (hq : 2 ≤ q) (n t_ekr : ℕ)
    (hn : Odd n) (ht : Odd t_ekr) (ht1 : 1 ≤ t_ekr) (htn : t_ekr ≤ n)
    (z : ℕ → ℝ) (hz : IsEKRCliqueFeasible n t_ekr q z) :
    let d_dual := n - t_ekr + 1
    let K := (n - t_ekr) / 2
    primalObj n z ≤ cardX n q / twoBeta n ((d_dual + 1) / 2) q ∧
    cardX n q / twoBeta n ((d_dual + 1) / 2) q =
      ∏ i ∈ Finset.Icc 1 K, (q ^ (n + 2 * i - 1) - 1) / (q ^ (2 * i - 1) - 1) ∧
    cardX n q / twoBeta n ((d_dual + 1) / 2) q ≤ (12 / 5 : ℝ) * q ^ (n * K) ∧
    (12 / 5 : ℝ) * q ^ (n * K) ≤ 4 * q ^ (n * K) := by
  intro d_dual K
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  rcases hn with ⟨m, rfl⟩
  rcases ht with ⟨s, rfl⟩
  have hK : K = m - s := by omega
  have hd_odd : Odd d_dual := ⟨m - s, by omega⟩
  have hδ_eq : (d_dual + 1) / 2 = K + 1 := by omega
  obtain ⟨⟨x, hx_feas, hx_obj⟩, _, _, _⟩ :=
    theorem1_dn_odd_lp_optimum q hq (2 * m + 1) d_dual ⟨m, rfl⟩ hd_odd (by omega) (by omega)
  have htb_pos : 0 < twoBeta (2 * m + 1) ((d_dual + 1) / 2) q := by
    rw [hδ_eq]; unfold twoBeta
    exact mul_pos (by norm_num) (Finset.prod_pos fun i hi => div_pos
      (sub_pos.mpr (one_lt_pow₀ hq1 (by have := (Finset.mem_Icc.mp hi).1; omega)))
      (sub_pos.mpr (one_lt_pow₀ hq1 (by have := (Finset.mem_Icc.mp hi).1; omega))))
  have hcc : primalObj (2 * m + 1) z ≤ cardX (2 * m + 1) q / twoBeta (2 * m + 1) ((d_dual + 1) / 2) q := by
    rw [le_div_iff₀ htb_pos, ← hx_obj]
    exact delsarte_clique_coclique ht1 htn hq1 hz hx_feas
  have hprod_eq :
      cardX (2 * m + 1) q / twoBeta (2 * m + 1) ((d_dual + 1) / 2) q =
      ∏ i ∈ Finset.Icc 1 K, (q ^ (2 * m + 1 + 2 * i - 1) - 1) / (q ^ (2 * i - 1) - 1) := by
    rw [hδ_eq, twoBeta_eq_cardX_prod (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ m + 1) hq1]
    have hcard_ne : cardX (2 * m + 1) q ≠ 0 := ne_of_gt (cardX_pos _ hq1)
    rw [Nat.add_sub_cancel, div_mul_eq_div_div, div_self hcard_ne, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_bij (fun i _ => i + 1)
      (fun i hi => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun _ _ _ _ h => by omega)
      (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun i _ => by
        rw [inv_div, show 2 * m + 2 * i + 2 = 2 * m + 1 + 2 * (i + 1) - 1 by omega,
            show 2 * i + 1 = 2 * (i + 1) - 1 by omega])
  have hle_12_5 :
      cardX (2 * m + 1) q / twoBeta (2 * m + 1) ((d_dual + 1) / 2) q ≤
        (12 / 5 : ℝ) * q ^ ((2 * m + 1) * K) := by
    rw [hprod_eq]
    have hfac : ∀ i ∈ Finset.Icc 1 K,
        (q ^ (2 * m + 1 + 2 * i - 1) - 1) / (q ^ (2 * i - 1) - 1) ≤
        q ^ (2 * m + 1) / (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) := by
      intro i hi
      have ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
      have hden1 : 0 < q ^ (2 * i - 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
      have hden2 : 0 < 1 - q ^ (-((2 * i - 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        have := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega : 2 * i - 1 ≠ 0))
        linarith
      rw [div_le_div_iff₀ hden1 hden2]
      have hmul : q ^ (2 * m + 1 + 2 * i - 1) * (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) =
          q ^ (2 * m + 1) * (q ^ (2 * i - 1) - 1) := by
        rw [mul_sub, mul_one, mul_sub, mul_one, ← pow_add, show 2 * m + 1 + (2 * i - 1) =
          2 * m + 1 + 2 * i - 1 by omega]
        congr 1
        rw [← zpow_natCast q (2 * m + 1 + 2 * i - 1), ← zpow_add₀ hqne, ← zpow_natCast q (2 * m + 1)]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ 2 * i), Nat.cast_sub (by omega : 1 ≤ 2 * m + 1 + 2 * i)]
        push_cast; ring
      have h1_ge : 0 < 1 - q ^ (-((2 * i - 1 : ℕ) : ℤ)) := hden2
      nlinarith
    have hprod_le :
        ∏ i ∈ Finset.Icc 1 K, (q ^ (2 * m + 1 + 2 * i - 1) - 1) / (q ^ (2 * i - 1) - 1) ≤
        q ^ ((2 * m + 1) * K) / ∏ i ∈ Finset.Icc 1 K, (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) := by
      calc ∏ i ∈ Finset.Icc 1 K, (q ^ (2 * m + 1 + 2 * i - 1) - 1) / (q ^ (2 * i - 1) - 1)
          ≤ ∏ i ∈ Finset.Icc 1 K, (q ^ (2 * m + 1) / (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ)))) :=
            prod_le_prod_nonneg _ _ _
              (fun i hi => div_nonneg (sub_nonneg.mpr (le_of_lt (one_lt_pow₀ hq1 (by have := (Finset.mem_Icc.mp hi).1; omega))))
                (sub_nonneg.mpr (le_of_lt (one_lt_pow₀ hq1 (by have := (Finset.mem_Icc.mp hi).1; omega)))))
              hfac
        _ = (∏ _i ∈ Finset.Icc 1 K, q ^ (2 * m + 1)) /
              ∏ i ∈ Finset.Icc 1 K, (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) := by rw [Finset.prod_div_distrib]
        _ = _ := by rw [Finset.prod_const, Nat.card_Icc, show K + 1 - 1 = K by omega, ← pow_mul]
    have hden := weierstrass_odd_ekr_den K hq
    have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 K, (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) := by linarith
    have hpow_pos : 0 < q ^ ((2 * m + 1) * K) := pow_pos hq0 _
    have hdiv_le : q ^ ((2 * m + 1) * K) / ∏ i ∈ Finset.Icc 1 K, (1 - q ^ (-((2 * i - 1 : ℕ) : ℤ))) ≤
        (12 / 5 : ℝ) * q ^ ((2 * m + 1) * K) := by
      rw [div_le_iff₀ hden_pos]; nlinarith
    linarith
  refine ⟨hcc, hprod_eq, hle_12_5, ?_⟩
  have hpow_pos : 0 < q ^ ((2 * m + 1) * K) := pow_pos hq0 _
  linarith

/-- Explicit sharpness witness at `t_ekr = 1`: `z_{2j} = v_{2j}`, `z_{2j+1} = 0` (the bipartite
    even-distance half of `D_{2m+1}(q)`), attaining exact equality `primalObj = |X| / 2`. -/
def ekrWitnessT1 (n : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  if i ≤ n ∧ i % 2 = 0 then valency n i q else 0

theorem corollary2_t1_sharpness_witness (m : ℕ) {q : ℝ} (hq : 1 < q) :
    let n := 2 * m + 1
    IsEKRCliqueFeasible n 1 q (ekrWitnessT1 n q) ∧
    primalObj n (ekrWitnessT1 n q) = cardX n q / 2 ∧
    primalObj n (ekrWitnessT1 n q) = cardX n q / twoBeta n (m + 1) q := by
  intro n
  have hQz : ∀ k ≤ n,
      ∑ i ∈ Finset.range (n + 1), Q_mat n k i q * ekrWitnessT1 n q i =
      (1 / 2 : ℝ) * ((if k = 0 then cardX n q else 0) + (if n - k = 0 then cardX n q else 0)) := by
    intro k hk
    have hsplit :
        ∑ i ∈ Finset.range (n + 1), Q_mat n k i q * ekrWitnessT1 n q i =
        (1 / 2 : ℝ) *
          ((∑ i ∈ Finset.range (n + 1), Q_mat n k i q * P_mat n i 0 q) +
           (∑ i ∈ Finset.range (n + 1), Q_mat n (n - k) i q * P_mat n i 0 q)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Q_mat_symm hk hq, P_mat_i_zero n i hq]
      unfold ekrWitnessT1
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hev : (-1 : ℝ) ^ (j + j) = 1 := by rw [show j + j = 2 * j by omega, pow_mul]; norm_num
        rw [ite_eq_left (by omega : j + j ≤ n ∧ (j + j) % 2 = 0), hev]; ring
      · have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [ite_eq_right (by omega : ¬(2 * j + 1 ≤ n ∧ (2 * j + 1) % 2 = 0)), hodd]; ring
    rw [hsplit, QP_orthogonality hk (Nat.zero_le n) hq,
        QP_orthogonality (by omega : n - k ≤ n) (Nat.zero_le n) hq]
  have hfeas : IsEKRCliqueFeasible n 1 q (ekrWitnessT1 n q) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ekrWitnessT1, valency_zero]
    · intro i hi1 hin
      unfold ekrWitnessT1
      rw [ite_eq_right (by omega : ¬(i ≤ n ∧ i % 2 = 0))]
    · intro i hi
      unfold ekrWitnessT1
      split_ifs with h
      · exact le_of_lt (valency_pos hi hq)
      · exact le_rfl
    · intro k hk
      rw [hQz k hk]
      have hc : 0 ≤ cardX n q := le_of_lt (cardX_pos n hq)
      split_ifs <;> linarith
  have hobj : primalObj n (ekrWitnessT1 n q) = cardX n q / 2 := by
    have h0 := hQz 0 (Nat.zero_le n)
    have hL : ∑ i ∈ Finset.range (n + 1), Q_mat n 0 i q * ekrWitnessT1 n q i =
        primalObj n (ekrWitnessT1 n q) := by
      unfold primalObj
      refine Finset.sum_congr rfl fun i hi => by
        rw [Q_mat_zero_i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hq, one_mul]
    rw [hL, ite_eq_left rfl, Nat.sub_zero, ite_eq_right (by omega : n ≠ 0), add_zero] at h0
    linarith
  have htb : twoBeta n (m + 1) q = 2 := by
    unfold twoBeta
    have hempty : Finset.Icc (m + 1) ((n - 1) / 2) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.prod_empty, mul_one]
  exact ⟨hfeas, hobj, by rw [htb]; exact hobj⟩

end

end DnOddLP
