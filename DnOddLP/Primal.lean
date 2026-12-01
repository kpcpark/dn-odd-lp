import DnOddLP.Moments

/-!
# DnOddLP.Primal: Primal Vector `x*`, Lemma 2 `Γ`-Telescoping & Eq. (69)

Primary source:
- Kai-Uwe Schmidt & Charlene Weiß, *"The linear programming optimum for packings in classical
  association schemes"*, `arXiv:2508.12806v2` (27 Mar 2026), §3, Eqs. (60) and (69).

This module constructs the explicit closed-form primal vector `x*` (`primalVec`) for all real
`q ≥ 2`, odd `n = 2m + 1`, and odd `d = 2δ - 1` (`1 ≤ δ ≤ m + 1`), proves:
1. Alternating-sum sandwich lemmas (`alt_sum_nonneg`, `alt_sum_le_first`, `alt_sum_ge_first_sub_second`).
2. Edge cases `d = 1` (`x_i = v_i`) and `d = n` (`x_0 = x_n = 1`) completely feasible with objective `2β`.
3. Generic odd case `3 ≤ d ≤ n - 2` (`2 ≤ δ ≤ m`, `t_gap = m + 1 - δ`):
   - Entry positivity (`eq60A` ratio `> q(q² - 1) ≥ 6`, `v_{2j-1}/v_{2j} < 1`, `x*_n > 1`),
   - Exact even `q²`-moments `E(r) = ∑_i C_{r,i} x*_{2i}` via `q`-binomial inversion,
   - Exact primal objective `primalObj = 2β(n, δ)`.
4. MacWilliams split `(Q x*)_k / μ_k = S_even(k) + S_odd(k)`, `(Q x*)_{n-k} / μ_k = S_even(k) - S_odd(k)`,
   and **Lemma 2 (`Γ`-telescoping)**: `S_odd(k) = ∑_{r=1}^k Γ_{k, r} S_even(r)`.
5. Exact vanishing `S_even(k) = S_odd(k) = 0` for `1 ≤ k ≤ t_gap`, prefactor identity
   `C(m, m - r) = L_0(2m + 1, r)` via clean `r = m - v` induction, and Eq. (69) closed form
   for `S_even(r)` (`t_gap < r ≤ m`).
-/

namespace DnOddLP

noncomputable section

open Finset BigOperators

/-! ### 1. General Alternating-Sum Sandwich Lemmas -/

theorem alt_sum_nonneg : ∀ (k : ℕ) (a : ℕ → ℝ),
    (∀ j < k, 0 ≤ a j) → (∀ j, j + 1 < k → a (j + 1) ≤ a j) →
    0 ≤ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a j := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a hnn hanti
    match k with
    | 0 => simp
    | 1 =>
      rw [Finset.sum_range_one, pow_zero, one_mul]
      exact hnn 0 (by omega)
    | k + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hshift :
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1 + 1) * a (j + 1 + 1) =
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a (j + 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ, pow_succ]; ring
      rw [hshift]
      have htail : 0 ≤ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a (j + 2) :=
        ih k (by omega) (fun j => a (j + 2))
          (fun j hj => hnn (j + 2) (by omega))
          (fun j hj => hanti (j + 2) (by omega))
      have h01 : a 1 ≤ a 0 := hanti 0 (by omega)
      simp only [Nat.zero_add, pow_zero, pow_one, one_mul, neg_one_mul]
      linarith

theorem alt_sum_le_first {k : ℕ} (hk : 1 ≤ k) {a : ℕ → ℝ}
    (hnn : ∀ j < k, 0 ≤ a j) (hanti : ∀ j, j + 1 < k → a (j + 1) ≤ a j) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a j ≤ a 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ', pow_zero, one_mul]
    have hshift :
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * a (j + 1) =
        -(∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a (j + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hshift]
    have htail : 0 ≤ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a (j + 1) :=
      alt_sum_nonneg k (fun j => a (j + 1))
        (fun j hj => hnn (j + 1) (by omega)) (fun j hj => hanti (j + 1) (by omega))
    linarith

theorem alt_sum_ge_first_sub_second {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℝ}
    (hnn : ∀ j < k, 0 ≤ a j) (hanti : ∀ j, j + 1 < k → a (j + 1) ≤ a j) :
    a 0 - a 1 ≤ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a j := by
  match k with
  | 0 | 1 => omega
  | k + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hshift :
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1 + 1) * a (j + 1 + 1) =
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a (j + 2) := by
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, pow_succ]; ring
    rw [hshift]
    have htail : 0 ≤ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a (j + 2) :=
      alt_sum_nonneg k (fun j => a (j + 2))
        (fun j hj => hnn (j + 2) (by omega)) (fun j hj => hanti (j + 2) (by omega))
    simp only [Nat.zero_add, pow_zero, pow_one, one_mul, neg_one_mul]
    linarith

theorem alt_sum_pos {k : ℕ} (hk : 1 ≤ k) {a : ℕ → ℝ}
    (hpos : ∀ j < k, 0 < a j) (hstrict : ∀ j, j + 1 < k → a (j + 1) < a j) :
    0 < ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a j := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [Finset.sum_range_one, pow_zero, one_mul]
    exact hpos 0 (by omega)
  · have hk2 : 2 ≤ k := by omega
    have hge := alt_sum_ge_first_sub_second hk2
      (fun j hj => le_of_lt (hpos j hj))
      (fun j hj => le_of_lt (hstrict j hj))
    have h01 : a 1 < a 0 := hstrict 0 (by omega)
    linarith

/-! ### 2. Eq. (60) Even Primal Entries & Positivity -/

/-- Ratio factor `R(m, δ, r) = (q^{2m+2}; b)_{m-r} (q; b)_{δ-1} / ((q^{2m+2}; b)_{δ-1} (q; b)_{m-r})`. -/
def eq60Ratio (m δ r : ℕ) (q : ℝ) : ℝ :=
  qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (m - r) * qPoch q (q ^ 2) (δ - 1) /
    (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) * qPoch q (q ^ 2) (m - r))

/-- Positive magnitude `A_{u, r}` in `arXiv:2508.12806v2` Eq. (60). -/
def eq60A (m δ u r : ℕ) (q : ℝ) : ℝ :=
  (q ^ 2) ^ (Nat.choose (r - u) 2) * qBin r u (q ^ 2) * qBin m r (q ^ 2) *
    (eq60Ratio m δ r q - 1)

/-- Closed-form even primal entry `x*_{2(m - u)}` from Eq. (60) (`u < t_gap = m + 1 - δ`). -/
def primalEven (m δ u : ℕ) (q : ℝ) : ℝ :=
  ∑ r ∈ Finset.Ico u (m + 1 - δ), (-1 : ℝ) ^ (r - u) * eq60A m δ u r q

lemma qPoch_b_shift_ne_zero (m k : ℕ) {q : ℝ} (hq : 1 < q) :
    qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) k ≠ 0 := by
  have hb : 1 < q ^ 2 := by nlinarith
  refine qPoch_ne_zero fun j _ => ne_of_gt ?_
  have h1 : 1 < (q ^ 2) ^ (m + 1) := one_lt_pow₀ hb (by omega)
  have h2 : 1 ≤ (q ^ 2) ^ j := one_le_pow₀ (le_of_lt hb)
  nlinarith

lemma eq60Ratio_eq_prod {m δ r : ℕ} (hδ1 : 1 ≤ δ) (hr : r < m + 1 - δ) {q : ℝ} (hq : 1 < q) :
    eq60Ratio m δ r q =
      ∏ j ∈ Finset.Ico (δ - 1) (m - r), (q ^ (2 * m + 2 + 2 * j) - 1) / (q ^ (2 * j + 1) - 1) := by
  unfold eq60Ratio
  have hle : δ - 1 ≤ m - r := by omega
  have hsplit1 : qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (m - r) =
      qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) *
        ∏ j ∈ Finset.Ico (δ - 1) (m - r), (1 - q ^ (2 * m + 2 + 2 * j)) := by
    have hlen : m - r = (δ - 1) + (m - r - (δ - 1)) := (Nat.add_sub_of_le hle).symm
    conv_lhs => rw [hlen, qPoch_add]
    congr 1
    unfold qPoch
    refine Finset.prod_bij (fun i _ => (δ - 1) + i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨j - (δ - 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      have hp : (q ^ 2) ^ (m + 1) * (q ^ 2) ^ (δ - 1) * (q ^ 2) ^ i =
          q ^ (2 * m + 2 + 2 * (δ - 1 + i)) := by
        rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
      rw [hp]
  have hsplit2 : qPoch q (q ^ 2) (m - r) =
      qPoch q (q ^ 2) (δ - 1) *
        ∏ j ∈ Finset.Ico (δ - 1) (m - r), (1 - q ^ (2 * j + 1)) := by
    have hlen : m - r = (δ - 1) + (m - r - (δ - 1)) := (Nat.add_sub_of_le hle).symm
    conv_lhs => rw [hlen, qPoch_add]
    congr 1
    unfold qPoch
    refine Finset.prod_bij (fun i _ => (δ - 1) + i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨j - (δ - 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      have hp : q * (q ^ 2) ^ (δ - 1) * (q ^ 2) ^ i = q ^ (2 * (δ - 1 + i) + 1) := by
        rw [mul_assoc, ← pow_add, ← pow_mul, ← pow_succ']
      rw [hp]
  have h1 := qPoch_b_shift_ne_zero m (δ - 1) hq
  have h2 := qPoch_odd_ne_zero hq (δ - 1)
  have hprod_ne : ∏ j ∈ Finset.Ico (δ - 1) (m - r), (1 - q ^ (2 * j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      have := one_lt_pow₀ hq (by omega : 2 * j + 1 ≠ 0); linarith
  rw [hsplit1, hsplit2]
  have hcancel :
      qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) *
        (∏ j ∈ Finset.Ico (δ - 1) (m - r), (1 - q ^ (2 * m + 2 + 2 * j))) *
        qPoch q (q ^ 2) (δ - 1) /
      (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) *
        (qPoch q (q ^ 2) (δ - 1) *
          ∏ j ∈ Finset.Ico (δ - 1) (m - r), (1 - q ^ (2 * j + 1)))) =
      (∏ j ∈ Finset.Ico (δ - 1) (m - r), (1 - q ^ (2 * m + 2 + 2 * j))) /
        ∏ j ∈ Finset.Ico (δ - 1) (m - r), (1 - q ^ (2 * j + 1)) := by field_simp
  rw [hcancel, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hlt : 1 < q ^ (2 * j + 1) := one_lt_pow₀ hq (by omega)
  have hne1 : q ^ (2 * j + 1) - 1 ≠ 0 := by linarith
  have hne2 : (1 : ℝ) - q ^ (2 * j + 1) ≠ 0 := by linarith
  field_simp; ring

lemma eq60Ratio_gt_one {m δ r : ℕ} (hδ1 : 1 ≤ δ) (hr : r < m + 1 - δ) {q : ℝ} (hq : 1 < q) :
    1 < eq60Ratio m δ r q := by
  rw [eq60Ratio_eq_prod hδ1 hr hq]
  have hIco : Finset.Ico (δ - 1) (m - r) = insert (δ - 1) (Finset.Ico δ (m - r)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
  have hhead : 1 < (q ^ (2 * m + 2 + 2 * (δ - 1)) - 1) / (q ^ (2 * (δ - 1) + 1) - 1) :=
    (one_lt_div (sub_pos.mpr (one_lt_pow₀ hq (by omega)))).mpr
      (sub_lt_sub_right (pow_lt_pow_right₀ hq (by omega)) 1)
  have htail : 1 ≤ ∏ j ∈ Finset.Ico δ (m - r), (q ^ (2 * m + 2 + 2 * j) - 1) / (q ^ (2 * j + 1) - 1) :=
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl fun j _ =>
      (one_le_div (sub_pos.mpr (one_lt_pow₀ hq (by omega)))).mpr
        (sub_le_sub_right (pow_le_pow_right₀ (le_of_lt hq) (by omega)) 1)
  nlinarith

lemma eq60Ratio_step {m δ r : ℕ} (hδ1 : 1 ≤ δ) (hr : r + 1 < m + 1 - δ) {q : ℝ} (hq : 1 < q) :
    eq60Ratio m δ r q =
      eq60Ratio m δ (r + 1) q *
        ((q ^ (4 * m - 2 * r) - 1) / (q ^ (2 * m - 2 * r - 1) - 1)) := by
  rw [eq60Ratio_eq_prod hδ1 (by omega) hq, eq60Ratio_eq_prod hδ1 hr hq]
  have hIco : Finset.Ico (δ - 1) (m - r) =
      insert (m - r - 1) (Finset.Ico (δ - 1) (m - (r + 1))) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : m - r - 1 ∉ Finset.Ico (δ - 1) (m - (r + 1)) := by
    simp only [Finset.mem_Ico]; omega
  rw [hIco, Finset.prod_insert hnot, mul_comm]
  congr 1
  have h1 : 2 * m + 2 + 2 * (m - r - 1) = 4 * m - 2 * r := by omega
  have h2 : 2 * (m - r - 1) + 1 = 2 * m - 2 * r - 1 := by omega
  rw [h1, h2]

lemma eq60A_pos {m δ u r : ℕ} (hδ1 : 1 ≤ δ) (hur : u ≤ r) (hr : r < m + 1 - δ)
    {q : ℝ} (hq : 1 < q) : 0 < eq60A m δ u r q := by
  have hb : 1 < q ^ 2 := by nlinarith
  unfold eq60A
  have h1 : 0 < (q ^ 2) ^ (Nat.choose (r - u) 2) := pow_pos (by positivity) _
  have h2 : 0 < qBin r u (q ^ 2) := qBin_pos hur hb
  have h3 : 0 < qBin m r (q ^ 2) := qBin_pos (by omega) hb
  have h4 : 0 < eq60Ratio m δ r q - 1 := sub_pos.mpr (eq60Ratio_gt_one hδ1 hr hq)
  positivity

theorem eq60A_ratio_gt {m δ u r : ℕ} (hδ1 : 1 ≤ δ) (hur : u ≤ r) (hr : r + 1 < m + 1 - δ)
    {q : ℝ} (hq : 2 ≤ q) :
    q * (q ^ 2 - 1) * eq60A m δ u (r + 1) q < eq60A m δ u r q := by
  have hq1 : 1 < q := by linarith
  have hb : 1 < q ^ 2 := by nlinarith
  set b := q ^ 2
  -- Ratio of eq60Ratio - 1 exceeds q^(2m + 1)
  have hR_step : q ^ (2 * m + 1) * (eq60Ratio m δ (r + 1) q - 1) < eq60Ratio m δ r q - 1 := by
    rw [eq60Ratio_step hδ1 hr hq1]
    have hR1 : 1 < eq60Ratio m δ (r + 1) q := eq60Ratio_gt_one hδ1 hr hq1
    have hfac : q ^ (2 * m + 1) < (q ^ (4 * m - 2 * r) - 1) / (q ^ (2 * m - 2 * r - 1) - 1) := by
      have hden : 0 < q ^ (2 * m - 2 * r - 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
      rw [lt_div_iff₀ hden]
      have hpow : q ^ (2 * m + 1) * q ^ (2 * m - 2 * r - 1) = q ^ (4 * m - 2 * r) := by
        rw [← pow_add]; congr 1; omega
      have hgt1 : 1 < q ^ (2 * m + 1) := one_lt_pow₀ hq1 (by omega)
      nlinarith
    have hpow_gt : 1 < q ^ (2 * m + 1) := one_lt_pow₀ hq1 (by omega)
    nlinarith
  -- Ratio of prefactors: pref(r+1) / pref(r) = b^(r-u) * (b^(m-r) - 1) / (b^(r+1-u) - 1) < b^m / (b - 1)
  have hpref_rel :
      b ^ (Nat.choose (r + 1 - u) 2) * qBin (r + 1) u b * qBin m (r + 1) b =
      (b ^ (Nat.choose (r - u) 2) * qBin r u b * qBin m r b) *
        (b ^ (r - u) * ((b ^ (m - r) - 1) / (b ^ (r + 1 - u) - 1))) := by
    have hch : Nat.choose (r + 1 - u) 2 = Nat.choose (r - u) 2 + (r - u) := by
      have h1 : r + 1 - u = (r - u) + 1 := by omega
      rw [h1, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch, pow_add]
    rw [qBin_eq_qPoch_div (by omega : u ≤ r + 1) hb, qBin_eq_qPoch_div (by omega : r + 1 ≤ m) hb,
        qBin_eq_qPoch_div hur hb, qBin_eq_qPoch_div (by omega : r ≤ m) hb]
    have hsub1 : r + 1 - u = (r - u) + 1 := by omega
    have hsub2 : m - r = (m - (r + 1)) + 1 := by omega
    rw [hsub1, qPoch_succ b b r, qPoch_succ b b (r - u)]
    have hm_r : qPoch b b (m - r) = qPoch b b (m - (r + 1)) * (1 - b * b ^ (m - (r + 1))) := by
      rw [hsub2, qPoch_succ]
    rw [hm_r]
    have hp1 : b * b ^ (r - u) = b ^ (r - u + 1) := by rw [← pow_succ']
    have hp2 : b * b ^ (m - (r + 1)) = b ^ (m - r) := by rw [← pow_succ']; congr 1; omega
    have hp3 : b * b ^ r = b ^ (r + 1) := by rw [← pow_succ']
    rw [hp1, hp2, hp3]
    have hne1 := qPoch_self_ne_zero hb u
    have hne2 := qPoch_self_ne_zero hb r
    have hne3 := qPoch_self_ne_zero hb (r - u)
    have hne4 := qPoch_self_ne_zero hb (m - (r + 1))
    have hne5 : (1 : ℝ) - b ^ (r + 1) ≠ 0 := by
      have := one_lt_pow₀ hb (by omega : r + 1 ≠ 0); linarith
    have hlt6 := one_lt_pow₀ hb (by omega : r - u + 1 ≠ 0)
    have hne6 : (1 : ℝ) - b ^ (r - u + 1) ≠ 0 := by linarith
    have hne7 : b ^ (r - u + 1) - 1 ≠ 0 := by linarith
    have hne8 : (1 : ℝ) - b ^ (m - r) ≠ 0 := by
      have := one_lt_pow₀ hb (by omega : m - r ≠ 0); linarith
    field_simp; ring
  have hpref_bound :
      b ^ (r - u) * ((b ^ (m - r) - 1) / (b ^ (r + 1 - u) - 1)) < b ^ m / (b - 1) := by
    have hden1 : 0 < b ^ (r + 1 - u) - 1 := sub_pos.mpr (one_lt_pow₀ hb (by omega))
    have hden2 : 0 < b - 1 := sub_pos.mpr hb
    have hge_den : b ^ (r - u) * (b - 1) ≤ b ^ (r + 1 - u) - 1 := by
      have h1 : b ^ (r + 1 - u) = b ^ (r - u) * b := by rw [← pow_succ]; congr 1; omega
      have h2 : (1 : ℝ) ≤ b ^ (r - u) := one_le_pow₀ (le_of_lt hb)
      nlinarith
    have hnum_lt : b ^ (m - r) - 1 < b ^ m := by
      have := pow_le_pow_right₀ (le_of_lt hb) (Nat.sub_le m r); linarith
    have hpos_b : 0 < b ^ (r - u) := pow_pos (by positivity) _
    have hbm_pos : 0 < b ^ m := pow_pos (by positivity) m
    rw [mul_div_assoc', div_lt_div_iff₀ hden1 hden2]
    have hlt1 : b ^ (r - u) * (b ^ (m - r) - 1) * (b - 1) < b ^ (r - u) * b ^ m * (b - 1) := by
      have : 0 < b ^ (r - u) * (b - 1) := mul_pos hpos_b hden2
      nlinarith
    have hle2 : b ^ (r - u) * b ^ m * (b - 1) ≤ b ^ m * (b ^ (r + 1 - u) - 1) := by nlinarith
    linarith
  have hpref_pos : 0 < b ^ (Nat.choose (r - u) 2) * qBin r u b * qBin m r b :=
    mul_pos (mul_pos (pow_pos (by positivity) _) (qBin_pos hur hb)) (qBin_pos (by omega) hb)
  have hR_pos : 0 < eq60Ratio m δ (r + 1) q - 1 := sub_pos.mpr (eq60Ratio_gt_one hδ1 hr hq1)
  have hq_rel : q * (q ^ 2 - 1) * (b ^ m / (b - 1)) = q ^ (2 * m + 1) := by
    dsimp only [b]
    have hne : q ^ 2 - 1 ≠ 0 := by nlinarith
    rw [← pow_mul, pow_succ]; field_simp; ring
  unfold eq60A
  dsimp only [b] at hpref_rel hpref_bound hpref_pos hq_rel
  rw [hpref_rel]
  have hstep1 :
      q * (q ^ 2 - 1) *
        ((q ^ 2) ^ (r - u).choose 2 * qBin r u (q ^ 2) * qBin m r (q ^ 2) *
          ((q ^ 2) ^ (r - u) * (((q ^ 2) ^ (m - r) - 1) / ((q ^ 2) ^ (r + 1 - u) - 1))) *
          (eq60Ratio m δ (r + 1) q - 1)) <
      ((q ^ 2) ^ (r - u).choose 2 * qBin r u (q ^ 2) * qBin m r (q ^ 2)) *
        (q ^ (2 * m + 1) * (eq60Ratio m δ (r + 1) q - 1)) := by
    have hmul_pos : 0 < q * (q ^ 2 - 1) := by nlinarith
    have hc_pos : 0 < q * (q ^ 2 - 1) * ((q ^ 2) ^ (r - u).choose 2 * qBin r u (q ^ 2) *
        qBin m r (q ^ 2)) * (eq60Ratio m δ (r + 1) q - 1) := by positivity
    calc _ < q * (q ^ 2 - 1) *
          ((q ^ 2) ^ (r - u).choose 2 * qBin r u (q ^ 2) * qBin m r (q ^ 2) *
            ((q ^ 2) ^ m / (q ^ 2 - 1)) * (eq60Ratio m δ (r + 1) q - 1)) := by nlinarith
      _ = ((q ^ 2) ^ (r - u).choose 2 * qBin r u (q ^ 2) * qBin m r (q ^ 2)) *
            ((q * (q ^ 2 - 1) * ((q ^ 2) ^ m / (q ^ 2 - 1))) * (eq60Ratio m δ (r + 1) q - 1)) := by ring
      _ = _ := by rw [hq_rel]
  nlinarith

theorem primalEven_pos {m δ u : ℕ} (hδ1 : 1 ≤ δ) (hu : u < m + 1 - δ) {q : ℝ} (hq : 2 ≤ q) :
    0 < primalEven m δ u q := by
  have hq1 : 1 < q := by linarith
  unfold primalEven
  have hreindex :
      ∑ r ∈ Finset.Ico u (m + 1 - δ), (-1 : ℝ) ^ (r - u) * eq60A m δ u r q =
      ∑ j ∈ Finset.range (m + 1 - δ - u), (-1 : ℝ) ^ j * eq60A m δ u (u + j) q := by
    refine Finset.sum_bij (fun r _ => r - u) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨u + j, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Nat.add_sub_of_le hr.1]
  rw [hreindex]
  refine alt_sum_pos (by omega) (fun j hj => eq60A_pos hδ1 (by omega) (by omega) hq1) ?_
  intro j hj
  have hgt := eq60A_ratio_gt (m := m) (δ := δ) (u := u) (r := u + j) hδ1 (by omega) (by omega) hq
  have h6 : (6 : ℝ) ≤ q * (q ^ 2 - 1) := by nlinarith
  have hpos := eq60A_pos (m := m) (δ := δ) (u := u) (r := u + j + 1) hδ1 (by omega) (by omega) hq1
  rw [show u + (j + 1) = u + j + 1 by omega]
  nlinarith

/-! ### 3. Full Primal Vector `primalVec`, Edge Cases & Exact Moments -/

/-- Closed-form primal vector `x*` for odd `n = 2m + 1` and odd `d = 2δ - 1`. -/
def primalVec (n d : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  if d = 1 then
    if i ≤ n then valency n i q else 0
  else if d = n then
    if i = 0 ∨ i = n then 1 else 0
  else
    let m := (n - 1) / 2
    let δ := (d + 1) / 2
    if i = 0 then 1
    else if i = n then
      1 + ∑ j ∈ Finset.Icc δ m,
        (1 - valency n (2 * j - 1) q / valency n (2 * j) q) * primalEven m δ (m - j) q
    else if i < d ∨ n < i then 0
    else if i % 2 = 0 then
      primalEven m δ (m - i / 2) q
    else
      (valency n i q / valency n (i + 1) q) * primalEven m δ (m - (i + 1) / 2) q

lemma sum_valency_eq_cardX (n : ℕ) {q : ℝ} (hq : 1 < q) :
    ∑ i ∈ Finset.range (n + 1), valency n i q = cardX n q := by
  have hG0 : genPoly n 0 q = ∏ c ∈ Finset.range n, (1 + Polynomial.C (q ^ c) * Polynomial.X) := by
    simp [genPoly]
  have hdeg : (genPoly n 0 q).natDegree ≤ n := by
    rw [hG0]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ c ∈ Finset.range n, (1 + Polynomial.C (q ^ c) * Polynomial.X).natDegree
        ≤ ∑ _c ∈ Finset.range n, 1 := by
          refine Finset.sum_le_sum fun c _ => ?_
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, true_and]
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      _ = n := by simp
  have heval1 : (genPoly n 0 q).eval 1 = ∑ i ∈ Finset.range (n + 1), valency n i q := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one]
    exact P_mat_i_zero n i hq
  have heval2 : (genPoly n 0 q).eval 1 = cardX n q := by
    rw [hG0]
    change (Polynomial.evalRingHom 1) _ = _
    rw [map_prod]
    unfold cardX
    refine Finset.prod_congr rfl fun c _ => ?_
    simp [Polynomial.evalRingHom]
  exact heval1.symm.trans heval2

theorem primalVec_feasible_d1 (m : ℕ) {q : ℝ} (hq : 1 < q) :
    IsPrimalFeasible (2 * m + 1) 1 q (primalVec (2 * m + 1) 1 q) ∧
      primalObj (2 * m + 1) (primalVec (2 * m + 1) 1 q) = twoBeta (2 * m + 1) 1 q := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [primalVec, valency_zero]
  · intro i hi1 hi; omega
  · intro i hi
    simp only [primalVec, ↓reduceIte, hi]
    exact le_of_lt (valency_pos hi hq)
  · intro k hk
    have hsum :
        ∑ i ∈ Finset.range (2 * m + 2),
          Q_mat (2 * m + 1) k i q * primalVec (2 * m + 1) 1 q i =
        ∑ i ∈ Finset.range (2 * m + 2),
          Q_mat (2 * m + 1) k i q * P_mat (2 * m + 1) i 0 q := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [primalVec, ↓reduceIte, hi', P_mat_i_zero _ _ hq]
    rw [hsum, QP_orthogonality hk (Nat.zero_le _) hq]
    split_ifs
    · exact le_of_lt (cardX_pos _ hq)
    · exact le_rfl
  · unfold primalObj
    have hsum :
        ∑ i ∈ Finset.range (2 * m + 2), primalVec (2 * m + 1) 1 q i =
        ∑ i ∈ Finset.range (2 * m + 2), valency (2 * m + 1) i q := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [primalVec, hi']
    rw [hsum, sum_valency_eq_cardX _ hq, twoBeta_eq_cardX_prod le_rfl (by omega) hq]
    simp

theorem primalVec_feasible_dn (m : ℕ) {q : ℝ} (hq : 1 < q) :
    IsPrimalFeasible (2 * m + 1) (2 * m + 1) q (primalVec (2 * m + 1) (2 * m + 1) q) ∧
      primalObj (2 * m + 1) (primalVec (2 * m + 1) (2 * m + 1) q) =
        twoBeta (2 * m + 1) (m + 1) q := by
  by_cases hm0 : m = 0
  · subst hm0
    have h := primalVec_feasible_d1 0 hq
    simpa using h
  · have hn1 : 2 * m + 1 ≠ 1 := by omega
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [primalVec, hm0]
    · intro i hi1 hi
      simp [primalVec, hm0, show i ≠ 0 by omega, show i ≠ 2 * m + 1 by omega]
    · intro i _
      unfold primalVec; rw [ite_eq_right hn1, ite_eq_left rfl]; split_ifs <;> norm_num
    · intro k hk
      have hsum :
          ∑ i ∈ Finset.range (2 * m + 2),
            Q_mat (2 * m + 1) k i q * primalVec (2 * m + 1) (2 * m + 1) q i =
          Q_mat (2 * m + 1) k 0 q + Q_mat (2 * m + 1) k (2 * m + 1) q := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid : ∑ i ∈ Finset.range (2 * m),
            Q_mat (2 * m + 1) k (i + 1) q *
              primalVec (2 * m + 1) (2 * m + 1) q (i + 1) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [Finset.mem_range] at hi; simp [primalVec, hm0, show i ≠ 2 * m by omega]
        rw [hmid, zero_add]; simp [primalVec, hm0]
      rw [hsum, Q_mat_k_zero]; unfold Q_mat; rw [Q_norm_n hk hq]
      have hmu : 0 ≤ mult (2 * m + 1) k q := le_of_lt (mult_pos hk hq)
      have hpow_le : q ^ (-(k : ℤ) * (((2 * m + 1 : ℕ) : ℤ) - (k : ℤ))) ≤ 1 := by
        have hk' : (k : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := by exact_mod_cast hk
        exact zpow_le_one_of_nonpos₀ (le_of_lt hq) (by nlinarith)
      have hpow_pos : 0 < q ^ (-(k : ℤ) * (((2 * m + 1 : ℕ) : ℤ) - (k : ℤ))) := zpow_pos (by linarith) _
      have h1 : 0 ≤ 1 + (-1 : ℝ) ^ k * q ^ (-(k : ℤ) * (((2 * m + 1 : ℕ) : ℤ) - (k : ℤ))) := by
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show (-1 : ℝ) ^ (r + r) = 1 by rw [show r + r = 2 * r by omega, pow_mul]; norm_num]; linarith
        · rw [show (-1 : ℝ) ^ (2 * r + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; linarith
      have hfac : mult (2 * m + 1) k q +
          mult (2 * m + 1) k q * ((-1 : ℝ) ^ k * q ^ (-(k : ℤ) * (((2 * m + 1 : ℕ) : ℤ) - (k : ℤ)))) =
          mult (2 * m + 1) k q *
            (1 + (-1 : ℝ) ^ k * q ^ (-(k : ℤ) * (((2 * m + 1 : ℕ) : ℤ) - (k : ℤ)))) := by ring
      rw [hfac]; exact mul_nonneg hmu h1
    · unfold primalObj twoBeta
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : ∑ i ∈ Finset.range (2 * m), primalVec (2 * m + 1) (2 * m + 1) q (i + 1) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi; simp [primalVec, hm0, show i ≠ 2 * m by omega]
      rw [hmid, zero_add]
      have hempty : Finset.Icc (m + 1) ((2 * m + 1 - 1) / 2) = ∅ :=
        Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.prod_empty]; simp [primalVec, hm0]; norm_num

lemma valency_odd_div_even_lt_one {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) {q : ℝ} (hq : 2 ≤ q) :
    valency (2 * m + 1) (2 * j - 1) q / valency (2 * m + 1) (2 * j) q < 1 := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hv_ratio :
      valency (2 * m + 1) (2 * j - 1) q / valency (2 * m + 1) (2 * j) q =
      (q ^ (2 * j) - 1) / (q ^ (2 * j - 1) * (q ^ (2 * m + 1 - (2 * j - 1)) - 1)) := by
    unfold valency
    rw [qBin_eq_qPoch_div (by omega : 2 * j - 1 ≤ 2 * m + 1) hq1,
        qBin_eq_qPoch_div (by omega : 2 * j ≤ 2 * m + 1) hq1]
    have hch : Nat.choose (2 * j) 2 = Nat.choose (2 * j - 1) 2 + (2 * j - 1) := by
      have h1 : 2 * j = (2 * j - 1) + 1 := by omega
      nth_rw 1 [h1]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch, pow_add]
    have hs1 : 2 * j = (2 * j - 1) + 1 := by omega
    have hs2 : 2 * m + 1 - (2 * j - 1) = (2 * m + 1 - 2 * j) + 1 := by omega
    have hp1 : qPoch q q (2 * j) = qPoch q q (2 * j - 1) * (1 - q ^ (2 * j)) := by
      nth_rw 1 [hs1]; rw [qPoch_succ, ← pow_succ', ← hs1]
    have hp2 : qPoch q q (2 * m + 1 - (2 * j - 1)) =
        qPoch q q (2 * m + 1 - 2 * j) * (1 - q ^ (2 * m + 1 - (2 * j - 1))) := by
      nth_rw 1 [hs2]; rw [qPoch_succ, ← pow_succ', ← hs2]
    rw [hp1, hp2]
    have hne1 := qPoch_self_ne_zero hq1 (2 * m + 1)
    have hne2 := qPoch_self_ne_zero hq1 (2 * j - 1)
    have hne3 := qPoch_self_ne_zero hq1 (2 * m + 1 - 2 * j)
    have hne4 : (1 : ℝ) - q ^ (2 * j) ≠ 0 := by
      have := one_lt_pow₀ hq1 (by omega : 2 * j ≠ 0); linarith
    have hlt5 := one_lt_pow₀ hq1 (by omega : 2 * m + 1 - (2 * j - 1) ≠ 0)
    have hne5 : (1 : ℝ) - q ^ (2 * m + 1 - (2 * j - 1)) ≠ 0 := by linarith
    have hne6 : q ^ (2 * m + 1 - (2 * j - 1)) - 1 ≠ 0 := by linarith
    have hqpow : q ^ (2 * j - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hq0)
    have hqch : q ^ Nat.choose (2 * j - 1) 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hq0)
    field_simp; ring
  rw [hv_ratio]
  have hden : 0 < q ^ (2 * j - 1) * (q ^ (2 * m + 1 - (2 * j - 1)) - 1) :=
    mul_pos (pow_pos hq0 _) (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))
  rw [div_lt_one hden]
  have hge2 : q ^ 2 ≤ q ^ (2 * m + 1 - (2 * j - 1)) :=
    pow_le_pow_right₀ (le_of_lt hq1) (by omega)
  have hpow : q ^ (2 * j) = q ^ (2 * j - 1) * q := by rw [← pow_succ]; congr 1; omega
  have hpos : 0 < q ^ (2 * j - 1) := pow_pos hq0 _
  have hqsq : q < q ^ 2 - 1 := by nlinarith
  nlinarith

lemma primalVec_generic_vals {m δ : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) (q : ℝ) :
    let n := 2 * m + 1
    let d := 2 * δ - 1
    primalVec n d q 0 = 1 ∧
    (∀ i, 1 ≤ i → i < d → primalVec n d q i = 0) ∧
    (∀ j, δ ≤ j → j ≤ m → primalVec n d q (2 * j) = primalEven m δ (m - j) q) ∧
    (∀ j, δ ≤ j → j ≤ m →
      primalVec n d q (2 * j - 1) =
        (valency n (2 * j - 1) q / valency n (2 * j) q) * primalEven m δ (m - j) q) ∧
    primalVec n d q n =
      1 + ∑ j ∈ Finset.Icc δ m,
        (1 - valency n (2 * j - 1) q / valency n (2 * j) q) * primalEven m δ (m - j) q := by
  intro n d
  have hd1 : d ≠ 1 := by omega
  have hdn : d ≠ n := by omega
  have hm' : (n - 1) / 2 = m := by omega
  have hδ' : (d + 1) / 2 = δ := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold primalVec; dsimp only; rw [ite_eq_right hd1, ite_eq_right hdn, ite_eq_left rfl]
  · intro i hi1 hid
    unfold primalVec; dsimp only
    rw [ite_eq_right hd1, ite_eq_right hdn, ite_eq_right (by omega : i ≠ 0),
        ite_eq_right (by omega : i ≠ n), ite_eq_left (Or.inl hid)]
  · intro j hj1 hjm
    unfold primalVec; dsimp only
    rw [ite_eq_right hd1, ite_eq_right hdn, hm', hδ',
        ite_eq_right (by omega : 2 * j ≠ 0), ite_eq_right (by omega : 2 * j ≠ n),
        ite_eq_right (by omega : ¬(2 * j < d ∨ n < 2 * j)),
        ite_eq_left (by omega : 2 * j % 2 = 0)]
    congr 1; omega
  · intro j hj1 hjm
    unfold primalVec; dsimp only
    rw [ite_eq_right hd1, ite_eq_right hdn, hm', hδ',
        ite_eq_right (by omega : 2 * j - 1 ≠ 0), ite_eq_right (by omega : 2 * j - 1 ≠ n),
        ite_eq_right (by omega : ¬(2 * j - 1 < d ∨ n < 2 * j - 1)),
        ite_eq_right (by omega : (2 * j - 1) % 2 ≠ 0)]
    rw [show 2 * j - 1 + 1 = 2 * j by omega, show (2 * j) / 2 = j by omega]
  · unfold primalVec; dsimp only
    rw [ite_eq_right hd1, ite_eq_right hdn, hm', hδ',
        ite_eq_right (by omega : n ≠ 0), ite_eq_left rfl]

theorem primalVec_generic_nonneg {m δ : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) {q : ℝ} (hq : 2 ≤ q) :
    (∀ i ≤ 2 * m + 1, 0 ≤ primalVec (2 * m + 1) (2 * δ - 1) q i) ∧
    1 < primalVec (2 * m + 1) (2 * δ - 1) q (2 * m + 1) := by
  have hq1 : 1 < q := by linarith
  obtain ⟨h0, hgap, heven, hodd, htop⟩ := primalVec_generic_vals hδ2 hδm q
  have htop_gt : 1 < primalVec (2 * m + 1) (2 * δ - 1) q (2 * m + 1) := by
    rw [htop]
    have hpos : 0 < ∑ j ∈ Finset.Icc δ m,
        (1 - valency (2 * m + 1) (2 * j - 1) q / valency (2 * m + 1) (2 * j) q) *
          primalEven m δ (m - j) q := by
      refine Finset.sum_pos (fun j hj => ?_) ⟨δ, Finset.mem_Icc.mpr ⟨le_rfl, hδm⟩⟩
      have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      have h1 : 0 < 1 - valency (2 * m + 1) (2 * j - 1) q / valency (2 * m + 1) (2 * j) q :=
        sub_pos.mpr (valency_odd_div_even_lt_one (by omega) hjm hq)
      have h2 : 0 < primalEven m δ (m - j) q := primalEven_pos (by omega) (by omega) hq
      exact mul_pos h1 h2
    linarith
  refine ⟨fun i hi => ?_, htop_gt⟩
  by_cases hi0 : i = 0
  · subst hi0; rw [h0]; norm_num
  · by_cases hin : i = 2 * m + 1
    · subst hin; linarith
    · by_cases hid : i < 2 * δ - 1
      · rw [hgap i (by omega) hid]
      · rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have h2j : j + j = 2 * j := by omega
          rw [h2j, heven j (by omega) (by omega)]
          exact le_of_lt (primalEven_pos (by omega) (by omega) hq)
        · have hodd_eq : 2 * j + 1 = 2 * (j + 1) - 1 := by omega
          rw [hodd_eq, hodd (j + 1) (by omega) (by omega)]
          have h1 : 0 < valency (2 * m + 1) (2 * (j + 1) - 1) q /
              valency (2 * m + 1) (2 * (j + 1)) q :=
            div_pos (valency_pos (by omega) hq1) (valency_pos (by omega) hq1)
          have h2 : 0 < primalEven m δ (m - (j + 1)) q :=
            primalEven_pos (by omega) (by omega) hq
          exact le_of_lt (mul_pos h1 h2)

/-- `q`-binomial inversion: `∑_{u=r}^s (-1)^{s-u} b^{\binom{s-u}{2}} [u; r]_b [s; u]_b = δ_{r, s}`. -/
theorem qBin_inversion {r s : ℕ} (hrs : r ≤ s) {b : ℝ} (hb : 1 < b) :
    ∑ u ∈ Finset.Icc r s,
      (-1 : ℝ) ^ (s - u) * b ^ (Nat.choose (s - u) 2) * qBin u r b * qBin s u b =
    if r = s then 1 else 0 := by
  have hfactor : ∀ u ∈ Finset.Icc r s,
      qBin u r b * qBin s u b = qBin s r b * qBin (s - r) (s - u) b := by
    intro u hu
    have ⟨hru, hus⟩ := Finset.mem_Icc.mp hu
    rw [qBin_eq_qPoch_div hru hb, qBin_eq_qPoch_div hus hb,
        qBin_eq_qPoch_div hrs hb, qBin_eq_qPoch_div (by omega : s - u ≤ s - r) hb]
    have hsub : s - r - (s - u) = u - r := by omega
    rw [hsub]
    have h1 := qPoch_self_ne_zero hb u
    have h2 := qPoch_self_ne_zero hb r
    have h3 := qPoch_self_ne_zero hb (u - r)
    have h4 := qPoch_self_ne_zero hb (s - u)
    have h5 := qPoch_self_ne_zero hb (s - r)
    field_simp
  have hrw :
      ∑ u ∈ Finset.Icc r s,
        (-1 : ℝ) ^ (s - u) * b ^ (Nat.choose (s - u) 2) * qBin u r b * qBin s u b =
      qBin s r b *
        ∑ k ∈ Finset.range (s - r + 1),
          (-1 : ℝ) ^ k * b ^ (Nat.choose k 2) * qBin (s - r) k b := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => s - u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
    · intro u₁ hu₁ u₂ hu₂ h; rw [Finset.mem_Icc] at hu₁ hu₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨s - k, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro u hu
      have hfac := hfactor u hu
      calc (-1 : ℝ) ^ (s - u) * b ^ (s - u).choose 2 * qBin u r b * qBin s u b
          = (-1 : ℝ) ^ (s - u) * b ^ (s - u).choose 2 * (qBin u r b * qBin s u b) := by ring
        _ = (-1 : ℝ) ^ (s - u) * b ^ (s - u).choose 2 * (qBin s r b * qBin (s - r) (s - u) b) := by
            rw [hfac]
        _ = _ := by ring
  rw [hrw]
  have heval :
      ∑ k ∈ Finset.range (s - r + 1),
        (-1 : ℝ) ^ k * b ^ (Nat.choose k 2) * qBin (s - r) k b =
      if s - r = 0 then 1 else 0 := by
    set K := s - r
    let P : Polynomial ℝ := ∏ a ∈ Finset.range K, (1 - Polynomial.C (b ^ a) * Polynomial.X)
    have hdeg : P.natDegree ≤ K := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      calc ∑ a ∈ Finset.range K, (1 - Polynomial.C (b ^ a) * Polynomial.X).natDegree
          ≤ ∑ _a ∈ Finset.range K, 1 := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, true_and]
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        _ = K := by simp
    have h1 : P.eval 1 =
        ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * b ^ (Nat.choose k 2) * qBin K k b := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one]
      exact coeff_prod_one_sub_X K k hb
    have h2 : P.eval 1 = ∏ a ∈ Finset.range K, (1 - b ^ a) := by
      dsimp only [P]
      change (Polynomial.evalRingHom 1) _ = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun a _ => by simp [Polynomial.evalRingHom]
    rw [← h1, h2]
    cases K with
    | zero => simp
    | succ K =>
      rw [ite_eq_right (Nat.succ_ne_zero K)]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos K)) (by simp)
  rw [heval]
  by_cases heq : r = s
  · subst heq; simp [qBin_self _ hb]
  · rw [ite_eq_right (by omega : s - r ≠ 0), ite_eq_right heq, mul_zero]

/-- Exact even `q²`-moments `E(r) = ∑_{i=0}^m C_{r,i} x*_{2i}` for generic `2 ≤ δ ≤ m`. -/
theorem primalVec_even_moments {m δ r : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) (_hr : r ≤ m)
    {q : ℝ} (hq : 1 < q) :
    ∑ i ∈ Finset.range (m + 1), C_mat m r i q * primalVec (2 * m + 1) (2 * δ - 1) q (2 * i) =
      if r < m + 1 - δ then qBin m r (q ^ 2) * eq60Ratio m δ r q
      else qBin m r (q ^ 2) := by
  have hb : 1 < q ^ 2 := by nlinarith
  obtain ⟨h0, hgap, heven, _, _⟩ := primalVec_generic_vals hδ2 hδm q
  -- Peel off i = 0 (contributing [m; r]_b * 1) and restrict remaining to δ ≤ i ≤ m
  rw [Finset.sum_range_succ', h0, mul_one]
  have hC0 : C_mat m r 0 q = qBin m r (q ^ 2) := by simp [C_mat]
  rw [hC0]
  have htail :
      ∑ i ∈ Finset.range m, C_mat m r (i + 1) q * primalVec (2 * m + 1) (2 * δ - 1) q (2 * (i + 1)) =
      ∑ u ∈ Finset.range (m + 1 - δ), qBin u r (q ^ 2) * primalEven m δ u q := by
    have hfilt :
        ∑ i ∈ Finset.range m, C_mat m r (i + 1) q * primalVec (2 * m + 1) (2 * δ - 1) q (2 * (i + 1)) =
        ∑ j ∈ Finset.Icc δ m, C_mat m r j q * primalEven m δ (m - j) q := by
      have hsub :
          ∑ i ∈ Finset.range m, C_mat m r (i + 1) q * primalVec (2 * m + 1) (2 * δ - 1) q (2 * (i + 1)) =
          ∑ j ∈ Finset.Icc 1 m, C_mat m r j q * primalVec (2 * m + 1) (2 * δ - 1) q (2 * j) := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      rw [hsub]
      symm
      refine Finset.sum_subset_zero_on_sdiff (fun j hj => by
        rw [Finset.mem_Icc] at hj ⊢; omega) ?_ ?_
      · intro j hj
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
        rw [hgap (2 * j) (by omega) (by omega), mul_zero]
      · intro j hj
        have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
        rw [heven j hj1 hjm]
    rw [hfilt]
    refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro u hu; rw [Finset.mem_range] at hu
      exact ⟨m - u, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; simp [C_mat]
  rw [htail]
  by_cases hrt : r < m + 1 - δ
  · rw [ite_eq_left hrt]
    -- Expand primalEven and swap sums via qBin_inversion
    have hexpand :
        ∑ u ∈ Finset.range (m + 1 - δ), qBin u r (q ^ 2) * primalEven m δ u q =
        ∑ s ∈ Finset.Ico r (m + 1 - δ),
          (∑ u ∈ Finset.Icc r s,
            (-1 : ℝ) ^ (s - u) * (q ^ 2) ^ (Nat.choose (s - u) 2) *
              qBin u r (q ^ 2) * qBin s u (q ^ 2)) *
          (qBin m s (q ^ 2) * (eq60Ratio m δ s q - 1)) := by
      have h1 :
          ∑ u ∈ Finset.range (m + 1 - δ), qBin u r (q ^ 2) * primalEven m δ u q =
          ∑ u ∈ Finset.range (m + 1 - δ), ∑ s ∈ Finset.range (m + 1 - δ),
            if u ≤ s then
              qBin u r (q ^ 2) * ((-1 : ℝ) ^ (s - u) * eq60A m δ u s q)
            else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        unfold primalEven
        rw [Finset.mul_sum]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext s; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [h1, Finset.sum_comm]
      have h2 :
          ∑ s ∈ Finset.range (m + 1 - δ), ∑ u ∈ Finset.range (m + 1 - δ),
            (if u ≤ s then qBin u r (q ^ 2) * ((-1 : ℝ) ^ (s - u) * eq60A m δ u s q) else 0) =
          ∑ s ∈ Finset.Ico r (m + 1 - δ), ∑ u ∈ Finset.Icc r s,
            (-1 : ℝ) ^ (s - u) * (q ^ 2) ^ (Nat.choose (s - u) 2) *
              qBin u r (q ^ 2) * qBin s u (q ^ 2) *
              (qBin m s (q ^ 2) * (eq60Ratio m δ s q - 1)) := by
        have hdrop_s :
            ∑ s ∈ Finset.range (m + 1 - δ), ∑ u ∈ Finset.range (m + 1 - δ),
              (if u ≤ s then qBin u r (q ^ 2) * ((-1 : ℝ) ^ (s - u) * eq60A m δ u s q) else 0) =
            ∑ s ∈ Finset.Ico r (m + 1 - δ), ∑ u ∈ Finset.range (m + 1 - δ),
              (if u ≤ s then qBin u r (q ^ 2) * ((-1 : ℝ) ^ (s - u) * eq60A m δ u s q) else 0) := by
          symm
          refine Finset.sum_subset (fun s hs => Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2) ?_
          intro s hs hnot
          rw [Finset.mem_range] at hs; rw [Finset.mem_Ico] at hnot
          refine Finset.sum_eq_zero fun u _ => ?_
          split_ifs with hus
          · rw [qBin_of_gt (by omega : u < r), zero_mul]
          · rfl
        rw [hdrop_s]
        refine Finset.sum_congr rfl fun s hs => ?_
        have ⟨hrs, hst⟩ := Finset.mem_Ico.mp hs
        symm
        refine Finset.sum_subset_zero_on_sdiff (fun u hu =>
          Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hu; omega)) ?_ ?_
        · intro u hu
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hu
          split_ifs with hus
          · rw [qBin_of_gt (by omega : u < r), zero_mul]
          · rfl
        · intro u hu
          have ⟨_, hus⟩ := Finset.mem_Icc.mp hu
          rw [ite_eq_left hus]
          unfold eq60A; ring
      rw [h2]
      refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul]
    rw [hexpand]
    have hcollapse :
        ∑ s ∈ Finset.Ico r (m + 1 - δ),
          (∑ u ∈ Finset.Icc r s,
            (-1 : ℝ) ^ (s - u) * (q ^ 2) ^ (Nat.choose (s - u) 2) *
              qBin u r (q ^ 2) * qBin s u (q ^ 2)) *
          (qBin m s (q ^ 2) * (eq60Ratio m δ s q - 1)) =
        qBin m r (q ^ 2) * (eq60Ratio m δ r q - 1) := by
      rw [Finset.sum_eq_single r]
      · rw [qBin_inversion le_rfl hb, ite_eq_left rfl, one_mul]
      · intro s hs hsr
        have hrs : r ≤ s := (Finset.mem_Ico.mp hs).1
        rw [qBin_inversion hrs hb, ite_eq_right hsr.symm, zero_mul]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hrt⟩) hnot
    rw [hcollapse]; ring
  · rw [ite_eq_right hrt]
    have hzero : ∑ u ∈ Finset.range (m + 1 - δ), qBin u r (q ^ 2) * primalEven m δ u q = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.mem_range] at hu
      rw [qBin_of_gt (by omega : u < r), zero_mul]
    rw [hzero, zero_add]

theorem primalVec_generic_obj {m δ : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) {q : ℝ} (hq : 1 < q) :
    primalObj (2 * m + 1) (primalVec (2 * m + 1) (2 * δ - 1) q) = twoBeta (2 * m + 1) δ q := by
  obtain ⟨h0, hgap, heven, hodd, htop⟩ := primalVec_generic_vals hδ2 hδm q
  have hE0 := primalVec_even_moments hδ2 hδm (Nat.zero_le m) hq
  rw [ite_eq_left (by omega : 0 < m + 1 - δ), qBin_zero_right, one_mul] at hE0
  have hsum_even :
      ∑ i ∈ Finset.range (m + 1), primalVec (2 * m + 1) (2 * δ - 1) q (2 * i) =
      eq60Ratio m δ 0 q := by
    rw [← hE0]
    refine Finset.sum_congr rfl fun i _ => by simp [C_mat]
  -- Split primalObj into i = 0, pairs (2j-1, 2j) for 1 ≤ j ≤ m, and i = 2m + 1
  have hobj_twice :
      primalObj (2 * m + 1) (primalVec (2 * m + 1) (2 * δ - 1) q) =
      2 * ∑ i ∈ Finset.range (m + 1), primalVec (2 * m + 1) (2 * δ - 1) q (2 * i) := by
    unfold primalObj
    have hlen : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [hlen]
    have hsplit_eo : ∀ (k : ℕ) (f : ℕ → ℝ),
        ∑ i ∈ Finset.range (2 * k), f i =
        (∑ j ∈ Finset.range k, f (2 * j)) + ∑ j ∈ Finset.range k, f (2 * j + 1) := by
      intro k f
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ihk, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    rw [hsplit_eo (m + 1)]
    have hodd_sum :
        ∑ j ∈ Finset.range (m + 1), primalVec (2 * m + 1) (2 * δ - 1) q (2 * j + 1) =
        ∑ j ∈ Finset.range (m + 1), primalVec (2 * m + 1) (2 * δ - 1) q (2 * j) := by
      rw [Finset.sum_range_succ, htop]
      rw [Finset.sum_range_succ', h0]
      have hodd_m :
          ∑ j ∈ Finset.range m, primalVec (2 * m + 1) (2 * δ - 1) q (2 * j + 1) =
          ∑ j ∈ Finset.Icc δ m,
            (valency (2 * m + 1) (2 * j - 1) q / valency (2 * m + 1) (2 * j) q) *
              primalEven m δ (m - j) q := by
        have h1 :
            ∑ j ∈ Finset.range m, primalVec (2 * m + 1) (2 * δ - 1) q (2 * j + 1) =
            ∑ j ∈ Finset.Icc 1 m, primalVec (2 * m + 1) (2 * δ - 1) q (2 * j - 1) := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
          · intro j₁ _ j₂ _ h; omega
          · intro j hj; rw [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _; rfl
        rw [h1]
        symm
        refine Finset.sum_subset_zero_on_sdiff (fun j hj => by
          rw [Finset.mem_Icc] at hj ⊢; omega) ?_ ?_
        · intro j hj
          rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
          exact hgap (2 * j - 1) (by omega) (by omega)
        · intro j hj
          have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
          exact (hodd j hj1 hjm).symm
      have heven_m :
          ∑ j ∈ Finset.range m, primalVec (2 * m + 1) (2 * δ - 1) q (2 * (j + 1)) =
          ∑ j ∈ Finset.Icc δ m, primalEven m δ (m - j) q := by
        have h1 :
            ∑ j ∈ Finset.range m, primalVec (2 * m + 1) (2 * δ - 1) q (2 * (j + 1)) =
            ∑ j ∈ Finset.Icc 1 m, primalVec (2 * m + 1) (2 * δ - 1) q (2 * j) :=
          Finset.sum_bij (fun j _ => j + 1)
            (fun j hj => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
            (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
            (fun _ _ => rfl)
        rw [h1]
        symm
        refine Finset.sum_subset_zero_on_sdiff (fun j hj => by
          rw [Finset.mem_Icc] at hj ⊢; omega) ?_ ?_
        · intro j hj
          rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
          exact hgap (2 * j) (by omega) (by omega)
        · intro j hj
          have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
          exact (heven j hj1 hjm).symm
      rw [hodd_m, heven_m]
      have hcomb :
          (∑ j ∈ Finset.Icc δ m,
            (valency (2 * m + 1) (2 * j - 1) q / valency (2 * m + 1) (2 * j) q) *
              primalEven m δ (m - j) q) +
          (∑ j ∈ Finset.Icc δ m,
            (1 - valency (2 * m + 1) (2 * j - 1) q / valency (2 * m + 1) (2 * j) q) *
              primalEven m δ (m - j) q) =
          ∑ j ∈ Finset.Icc δ m, primalEven m δ (m - j) q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hodd_sum]; ring
  rw [hobj_twice, hsum_even, eq60Ratio_eq_prod (by omega) (by omega) hq]
  unfold twoBeta
  rw [show (2 * m + 1 - 1) / 2 = m by omega, show 2 * m + 1 - 1 = 2 * m by omega, Nat.sub_zero]
  congr 1
  refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ h; omega
  · intro i hi; rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro j hj; rw [Finset.mem_Ico] at hj
    have h1 : 2 * m + 2 + 2 * j = 2 * m + 2 * (j + 1) := by omega
    have h2 : 2 * j + 1 = 2 * (j + 1) - 1 := by omega
    rw [h1, h2]

/-! ### 4. Normalized MacWilliams Split & Lemma 2 (`Γ`-Telescoping) -/

/-- Normalized even MacWilliams sum `S_even(k) = ∑_{j=0}^m Q_k^{norm}(2j) x_{2j}`. -/
def S_even (m : ℕ) (q : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), Q_norm (2 * m + 1) k (2 * j) q * x (2 * j)

/-- Normalized odd MacWilliams sum `S_odd(k) = ∑_{j=0}^m Q_k^{norm}(2j + 1) x_{2j + 1}`. -/
def S_odd (m : ℕ) (q : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), Q_norm (2 * m + 1) k (2 * j + 1) q * x (2 * j + 1)

/-- Lower-triangular Lemma 2 telescoping matrix `Γ_{k, r}` (`1 ≤ r ≤ k ≤ m`). -/
def gammaEntry (n k r : ℕ) (q : ℝ) : ℝ :=
  if r = k then -(q ^ (-((n - k : ℕ) : ℤ)))
  else if 1 ≤ r ∧ r < k then
    (-1 : ℝ) ^ (k - r - 1) * (q ^ (n - 2 * r) + 1) /
      q ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ)))
  else 0

theorem Qx_split_even_odd {m k : ℕ} (hk : k ≤ m) {q : ℝ} (hq : 1 < q) (x : ℕ → ℝ) :
    (∑ i ∈ Finset.range (2 * m + 2), Q_mat (2 * m + 1) k i q * x i =
      mult (2 * m + 1) k q * (S_even m q x k + S_odd m q x k)) ∧
    (∑ i ∈ Finset.range (2 * m + 2), Q_mat (2 * m + 1) (2 * m + 1 - k) i q * x i =
      mult (2 * m + 1) k q * (S_even m q x k - S_odd m q x k)) := by
  have hsplit_eo : ∀ (t : ℕ) (f : ℕ → ℝ),
      ∑ i ∈ Finset.range (2 * t), f i =
      (∑ j ∈ Finset.range t, f (2 * j)) + ∑ j ∈ Finset.range t, f (2 * j + 1) := by
    intro t f
    induction t with
    | zero => simp
    | succ t iht =>
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          iht, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hlen : 2 * m + 2 = 2 * (m + 1) := by omega
  constructor
  · rw [hlen, hsplit_eo (m + 1)]
    unfold S_even S_odd Q_mat
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> (refine Finset.sum_congr rfl fun j _ => by ring)
  · rw [hlen, hsplit_eo (m + 1)]
    unfold S_even S_odd
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Q_mat_symm (by omega : k ≤ 2 * m + 1) hq]
      have hev : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      rw [hev]; unfold Q_mat; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Q_mat_symm (by omega : k ≤ 2 * m + 1) hq]
      have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd]; unfold Q_mat; ring

lemma S_even_sub_step {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {q : ℝ} (hq : 1 < q)
    {x : ℕ → ℝ}
    (hcouple : ∀ j, 1 ≤ j → j ≤ m →
      x (2 * j - 1) / valency (2 * m + 1) (2 * j - 1) q =
        x (2 * j) / valency (2 * m + 1) (2 * j) q) :
    S_even m q x (k - 1) - S_even m q x k =
      q ^ (2 * m + 1 - k) * S_odd m q x k + q ^ (k - 1) * S_odd m q x (k - 1) := by
  have hqne : q ≠ 0 := by linarith
  -- Expand S_even(k-1) - S_even(k) dropping j = 0 (since Q_norm(0) = 1)
  have hSe_diff :
      S_even m q x (k - 1) - S_even m q x k =
      ∑ j ∈ Finset.range m,
        (P_mat (2 * m + 1) (2 * (j + 1)) (k - 1) q - P_mat (2 * m + 1) (2 * (j + 1)) k q) *
          (x (2 * (j + 1)) / valency (2 * m + 1) (2 * (j + 1)) q) := by
    unfold S_even
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ∀ r, Q_norm (2 * m + 1) r 0 q = 1 := fun r => by simp [Q_norm, valency_zero]
    simp only [mul_zero, h0, one_mul]
    have hsub :
        (∑ j ∈ Finset.range m, Q_norm (2 * m + 1) (k - 1) (2 * (j + 1)) q * x (2 * (j + 1))) -
        (∑ j ∈ Finset.range m, Q_norm (2 * m + 1) k (2 * (j + 1)) q * x (2 * (j + 1))) =
        ∑ j ∈ Finset.range m,
          (P_mat (2 * m + 1) (2 * (j + 1)) (k - 1) q - P_mat (2 * m + 1) (2 * (j + 1)) k q) *
            (x (2 * (j + 1)) / valency (2 * m + 1) (2 * (j + 1)) q) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by unfold Q_norm; ring
    linarith
  -- Apply Lemma 1 and hcouple on every term 0 ≤ j < m
  have happly_L1 :
      ∑ j ∈ Finset.range m,
        (P_mat (2 * m + 1) (2 * (j + 1)) (k - 1) q - P_mat (2 * m + 1) (2 * (j + 1)) k q) *
          (x (2 * (j + 1)) / valency (2 * m + 1) (2 * (j + 1)) q) =
      q ^ (2 * m + 1 - k) *
        (∑ j ∈ Finset.range m, Q_norm (2 * m + 1) k (2 * j + 1) q * x (2 * j + 1)) +
      q ^ (k - 1) *
        (∑ j ∈ Finset.range m, Q_norm (2 * m + 1) (k - 1) (2 * j + 1) q * x (2 * j + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j + 1 ≤ m := by rw [Finset.mem_range] at hj; omega
    have hL1 := lemma1_P_recurrence (n := 2 * m + 1) (i := 2 * (j + 1)) (k := k)
      (by omega) (by omega) hk1 (by omega) q
    have hidx : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hidx] at hL1
    have hc := hcouple (j + 1) (by omega) hjm
    rw [hidx] at hc
    rw [hL1, ← hc]
    unfold Q_norm; ring
  -- Express S_odd(r) = (∑_{j < m} ...) + Q_norm(r, n) * x_n, and show x_n terms cancel!
  have hSo_split : ∀ r,
      S_odd m q x r =
      (∑ j ∈ Finset.range m, Q_norm (2 * m + 1) r (2 * j + 1) q * x (2 * j + 1)) +
        Q_norm (2 * m + 1) r (2 * m + 1) q * x (2 * m + 1) := by
    intro r; unfold S_odd; rw [Finset.sum_range_succ]
  have hxn_cancel :
      q ^ (2 * m + 1 - k) * Q_norm (2 * m + 1) k (2 * m + 1) q +
      q ^ (k - 1) * Q_norm (2 * m + 1) (k - 1) (2 * m + 1) q = 0 := by
    rw [Q_norm_n (by omega : k ≤ 2 * m + 1) hq,
        Q_norm_n (by omega : k - 1 ≤ 2 * m + 1) hq]
    have he1 : q ^ (2 * m + 1 - k) * q ^ (-(k : ℤ) * ((2 * m + 1 : ℤ) - (k : ℤ))) =
        q ^ (-(((k - 1 : ℕ) : ℤ)) * ((2 * m + 1 : ℤ) - (k : ℤ))) := by
      rw [← zpow_natCast q (2 * m + 1 - k), ← zpow_add₀ hqne,
          Nat.cast_sub (by omega : k ≤ 2 * m + 1), Nat.cast_sub hk1]
      congr 1; push_cast; ring
    have he2 : q ^ (k - 1) * q ^ (-((k - 1 : ℕ) : ℤ) * ((2 * m + 1 : ℤ) - ((k - 1 : ℕ) : ℤ))) =
        q ^ (-(((k - 1 : ℕ) : ℤ)) * ((2 * m + 1 : ℤ) - (k : ℤ))) := by
      rw [← zpow_natCast q (k - 1), ← zpow_add₀ hqne, Nat.cast_sub hk1]
      congr 1; push_cast; ring
    have hsign : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      nth_rw 1 [hk_eq]; rw [pow_succ]; ring
    calc q ^ (2 * m + 1 - k) * ((-1 : ℝ) ^ k * q ^ (-(k : ℤ) * ((2 * m + 1 : ℤ) - (k : ℤ)))) +
          q ^ (k - 1) * ((-1 : ℝ) ^ (k - 1) *
            q ^ (-((k - 1 : ℕ) : ℤ) * ((2 * m + 1 : ℤ) - ((k - 1 : ℕ) : ℤ))))
        = (-1 : ℝ) ^ k * (q ^ (2 * m + 1 - k) * q ^ (-(k : ℤ) * ((2 * m + 1 : ℤ) - (k : ℤ)))) +
          (-1 : ℝ) ^ (k - 1) * (q ^ (k - 1) *
            q ^ (-((k - 1 : ℕ) : ℤ) * ((2 * m + 1 : ℤ) - ((k - 1 : ℕ) : ℤ)))) := by ring
      _ = (-1 : ℝ) ^ k * q ^ (-(((k - 1 : ℕ) : ℤ)) * ((2 * m + 1 : ℤ) - (k : ℤ))) +
          (-1 : ℝ) ^ (k - 1) * q ^ (-(((k - 1 : ℕ) : ℤ)) * ((2 * m + 1 : ℤ) - (k : ℤ))) := by
          rw [he1, he2]
      _ = 0 := by rw [hsign]; ring
  rw [hSe_diff, happly_L1, hSo_split k, hSo_split (k - 1)]
  linear_combination -x (2 * m + 1) * hxn_cancel

/-- **Lemma 2 (`Γ`-Telescoping Identity):** For any vector `x` satisfying the odd coupling and
    top-entry balance, `S_odd(k) = ∑_{r=1}^k Γ_{k, r} S_even(r)` for all `1 ≤ k ≤ m`. -/
theorem lemma2_gamma_telescoping {m : ℕ} {q : ℝ} (hq : 1 < q) {x : ℕ → ℝ}
    (hcouple : ∀ j, 1 ≤ j → j ≤ m →
      x (2 * j - 1) / valency (2 * m + 1) (2 * j - 1) q =
        x (2 * j) / valency (2 * m + 1) (2 * j) q)
    (htop : x (2 * m + 1) = x 0 + ∑ j ∈ Finset.Icc 1 m, (x (2 * j) - x (2 * j - 1))) :
    ∀ k, 1 ≤ k → k ≤ m →
      S_odd m q x k = ∑ r ∈ Finset.Icc 1 k, gammaEntry (2 * m + 1) k r q * S_even m q x r := by
  have hqne : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  -- At k = 0: S_odd(0) = S_even(0) from htop
  have h0_eq : S_odd m q x 0 = S_even m q x 0 := by
    unfold S_odd S_even
    have hQn0 : ∀ i ≤ 2 * m + 1, Q_norm (2 * m + 1) 0 i q = 1 := by
      intro i hi
      unfold Q_norm
      rw [P_mat_i_zero _ _ hq, div_self (ne_of_gt (valency_pos hi hq))]
    have hL : ∑ j ∈ Finset.range (m + 1), Q_norm (2 * m + 1) 0 (2 * j + 1) q * x (2 * j + 1) =
        (∑ j ∈ Finset.Icc 1 m, x (2 * j - 1)) + x (2 * m + 1) := by
      rw [Finset.sum_range_succ, hQn0 (2 * m + 1) le_rfl, one_mul]
      congr 1
      refine Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun _ _ _ _ h => by omega)
        (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun j hj => by rw [Finset.mem_range] at hj; rw [hQn0 (2 * j + 1) (by omega), one_mul]; rfl)
    have hR : ∑ j ∈ Finset.range (m + 1), Q_norm (2 * m + 1) 0 (2 * j) q * x (2 * j) =
        x 0 + ∑ j ∈ Finset.Icc 1 m, x (2 * j) := by
      rw [Finset.sum_range_succ', mul_zero, hQn0 0 (Nat.zero_le _), one_mul, add_comm]
      congr 1
      refine Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun _ _ _ _ h => by omega)
        (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun j hj => by rw [Finset.mem_range] at hj; rw [hQn0 (2 * (j + 1)) (by omega), one_mul])
    rw [hL, hR, htop, Finset.sum_sub_distrib]; ring
  -- Induction on k ≥ 1
  intro k hk1 hkm
  induction k, hk1 using Nat.le_induction with
  | base =>
    have hstep := S_even_sub_step (m := m) (k := 1) le_rfl hkm hq hcouple
    simp only [Nat.sub_self, pow_zero, one_mul, h0_eq] at hstep
    have hIcc1 : Finset.Icc 1 1 = {1} := by ext x; simp
    rw [hIcc1, Finset.sum_singleton]
    unfold gammaEntry; rw [ite_eq_left rfl, zpow_neg, zpow_natCast]
    have hqp : q ^ (2 * m + 1 - 1) ≠ 0 := pow_ne_zero _ hqne
    field_simp; linarith
  | succ k hk1' ih =>
    have hstep := S_even_sub_step (m := m) (k := k + 1) (by omega) hkm hq hcouple
    rw [Nat.add_sub_cancel, ih (by omega)] at hstep
    have hqp : q ^ (2 * m + 1 - (k + 1)) ≠ 0 := pow_ne_zero _ hqne
    have hS_next :
        S_odd m q x (k + 1) =
        q ^ (-((2 * m + 1 - (k + 1) : ℕ) : ℤ)) *
          (S_even m q x k - S_even m q x (k + 1) -
            q ^ k * ∑ r ∈ Finset.Icc 1 k, gammaEntry (2 * m + 1) k r q * S_even m q x r) := by
      rw [zpow_neg, zpow_natCast]; field_simp; linarith
    rw [hS_next]
    have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_succ, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        hIcc_k, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hc_diag : gammaEntry (2 * m + 1) (k + 1) (k + 1) q =
        -(q ^ (-((2 * m + 1 - (k + 1) : ℕ) : ℤ))) := by unfold gammaEntry; rw [ite_eq_left rfl]
    have hc_sub :
        q ^ (-((2 * m + 1 - (k + 1) : ℕ) : ℤ)) *
          (1 - q ^ k * gammaEntry (2 * m + 1) k k q) =
        gammaEntry (2 * m + 1) (k + 1) k q := by
      unfold gammaEntry
      rw [ite_eq_left rfl, ite_eq_right (by omega : k ≠ k + 1),
          ite_eq_left (by omega : 1 ≤ k ∧ k < k + 1), show k + 1 - k - 1 = 0 by omega,
          pow_zero, one_mul]
      set n := 2 * m + 1
      have h1 : q ^ k * q ^ (-((n - k : ℕ) : ℤ)) = q ^ (-((n - 2 * k : ℕ) : ℤ)) := by
        rw [← zpow_natCast q k, ← zpow_add₀ hqne, Nat.cast_sub (by omega : k ≤ n),
            Nat.cast_sub (by omega : 2 * k ≤ n)]; congr 1; push_cast; ring
      have h2 : q ^ (-((n - (k + 1) : ℕ) : ℤ)) * (1 + q ^ (-((n - 2 * k : ℕ) : ℤ))) =
          (q ^ (n - 2 * k) + 1) /
            q ^ (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) -
              ((k - 1 : ℕ) : ℤ) * ((n : ℤ) - (k : ℤ))) := by
        rw [eq_div_iff (zpow_ne_zero _ hqne)]
        have heA : q ^ (-((n - (k + 1) : ℕ) : ℤ)) *
            q ^ (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) -
              ((k - 1 : ℕ) : ℤ) * ((n : ℤ) - (k : ℤ))) = q ^ (n - 2 * k) := by
          rw [← zpow_add₀ hqne, ← zpow_natCast q (n - 2 * k),
              Nat.cast_sub (by omega : k + 1 ≤ n), Nat.cast_sub hk1',
              Nat.cast_sub (by omega : 2 * k ≤ n)]; congr 1; push_cast; ring
        have heB : q ^ (-((n - (k + 1) : ℕ) : ℤ)) * q ^ (-((n - 2 * k : ℕ) : ℤ)) *
            q ^ (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) -
              ((k - 1 : ℕ) : ℤ) * ((n : ℤ) - (k : ℤ))) = 1 := by
          rw [← zpow_add₀ hqne, ← zpow_add₀ hqne]
          have hz : -((n - (k + 1) : ℕ) : ℤ) + -((n - 2 * k : ℕ) : ℤ) +
              (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) -
                ((k - 1 : ℕ) : ℤ) * ((n : ℤ) - (k : ℤ))) = 0 := by
            rw [Nat.cast_sub (by omega : k + 1 ≤ n), Nat.cast_sub hk1',
                Nat.cast_sub (by omega : 2 * k ≤ n)]; push_cast; ring
          rw [hz, zpow_zero]
        linear_combination heA + heB
      calc q ^ (-((n - (k + 1) : ℕ) : ℤ)) * (1 - q ^ k * -(q ^ (-((n - k : ℕ) : ℤ))))
          = q ^ (-((n - (k + 1) : ℕ) : ℤ)) * (1 + q ^ k * q ^ (-((n - k : ℕ) : ℤ))) := by ring
        _ = q ^ (-((n - (k + 1) : ℕ) : ℤ)) * (1 + q ^ (-((n - 2 * k : ℕ) : ℤ))) := by rw [h1]
        _ = _ := h2
    have hc_rest : ∀ r ∈ Finset.Icc 1 (k - 1),
        -(q ^ (-((2 * m + 1 - (k + 1) : ℕ) : ℤ)) * q ^ k *
          gammaEntry (2 * m + 1) k r q) =
        gammaEntry (2 * m + 1) (k + 1) r q := by
      intro r hr; have ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr; unfold gammaEntry
      rw [ite_eq_right (by omega : r ≠ k), ite_eq_left (by omega : 1 ≤ r ∧ r < k),
          ite_eq_right (by omega : r ≠ k + 1), ite_eq_left (by omega : 1 ≤ r ∧ r < k + 1)]
      set n := 2 * m + 1
      have hsign : -((-1 : ℝ) ^ (k - r - 1)) = (-1 : ℝ) ^ (k + 1 - r - 1) := by
        rw [show k + 1 - r - 1 = (k - r - 1) + 1 by omega, pow_succ]; ring
      have hexp_den :
          q ^ (-((n - (k + 1) : ℕ) : ℤ)) * q ^ k /
            q ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ))) =
          1 / q ^ (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) -
            ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ))) := by
        rw [← zpow_natCast q k, ← zpow_add₀ hqne, ← zpow_sub₀ hqne, one_div, ← zpow_neg]
        congr 1; rw [Nat.cast_sub (by omega : k + 1 ≤ n)]; push_cast; ring
      calc -(q ^ (-((n - (k + 1) : ℕ) : ℤ)) * q ^ k *
              ((-1 : ℝ) ^ (k - r - 1) * (q ^ (n - 2 * r) + 1) /
                q ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ)))))
          = (-((-1 : ℝ) ^ (k - r - 1))) * (q ^ (n - 2 * r) + 1) *
              (q ^ (-((n - (k + 1) : ℕ) : ℤ)) * q ^ k /
                q ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ)))) := by ring
        _ = _ := by rw [hsign, hexp_den]; ring
    have hsum_rest :
        -(q ^ (-((2 * m + 1 - (k + 1) : ℕ) : ℤ)) *
          (q ^ k * ∑ r ∈ Finset.Icc 1 (k - 1), gammaEntry (2 * m + 1) k r q * S_even m q x r)) =
        ∑ r ∈ Finset.Icc 1 (k - 1), gammaEntry (2 * m + 1) (k + 1) r q * S_even m q x r := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => by rw [← hc_rest r hr]; ring
    rw [hc_diag, ← hc_sub, ← hsum_rest]; ring

lemma primalVec_generic_couple_and_top {m δ : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) {q : ℝ} (hq : 1 < q) :
    (∀ j, 1 ≤ j → j ≤ m →
      primalVec (2 * m + 1) (2 * δ - 1) q (2 * j - 1) / valency (2 * m + 1) (2 * j - 1) q =
        primalVec (2 * m + 1) (2 * δ - 1) q (2 * j) / valency (2 * m + 1) (2 * j) q) ∧
    (primalVec (2 * m + 1) (2 * δ - 1) q (2 * m + 1) =
      primalVec (2 * m + 1) (2 * δ - 1) q 0 +
        ∑ j ∈ Finset.Icc 1 m,
          (primalVec (2 * m + 1) (2 * δ - 1) q (2 * j) -
            primalVec (2 * m + 1) (2 * δ - 1) q (2 * j - 1))) := by
  obtain ⟨h0, hgap, heven, hodd, htop⟩ := primalVec_generic_vals hδ2 hδm q
  constructor
  · intro j hj1 hjm
    by_cases hjδ : δ ≤ j
    · rw [heven j hjδ hjm, hodd j hjδ hjm]
      have hv1 : valency (2 * m + 1) (2 * j - 1) q ≠ 0 := ne_of_gt (valency_pos (by omega) hq)
      field_simp
    · rw [hgap (2 * j - 1) (by omega) (by omega), hgap (2 * j) (by omega) (by omega)]; ring
  · rw [htop, h0]; congr 1
    refine Finset.sum_subset_zero_on_sdiff (fun j hj => by
      rw [Finset.mem_Icc] at hj ⊢; omega) ?_ ?_
    · intro j hj
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
      rw [hgap (2 * j) (by omega) (by omega), hgap (2 * j - 1) (by omega) (by omega), sub_self]
    · intro j hj
      have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      rw [heven j hj1 hjm, hodd j hj1 hjm]; ring

/-! ### 5. Eq. (69) Prefactor `L_0(n, r)` (`r = m - v` Induction), Gap Vanishing & `S_even` Formula -/

/-- Prefactor `L_0(n, r)` from `arXiv:2508.12806v2` Eq. (69), formulated with explicit nonnegative
    exponents via `zpow`. -/
def L0 (n r : ℕ) (q : ℝ) : ℝ :=
  ∏ a ∈ Finset.range r,
    (1 - q ^ (-((2 * n - 4 * r + 2 + 2 * a : ℕ) : ℤ))) /
      (1 - q ^ (-((n - 2 * r + 2 * a + 2 : ℕ) : ℤ)))

/-- Positive alternating term `T_{w - rv}` from `arXiv:2508.12806v2` Eq. (69). -/
def eq69T (m δ rv w : ℕ) (q : ℝ) : ℝ :=
  (q ^ 2) ^ ((Nat.choose (w + 1) 2 : ℤ) - (Nat.choose (rv + 1) 2 : ℤ) -
      (m : ℤ) * ((w : ℤ) - (rv : ℤ))) *
    (qPoch (q ^ 2) (q ^ 2) (2 * rv + 1) * qPoch (q ^ 2) (q ^ 2) (m - rv) * qPoch q (q ^ 2) w /
      (qPoch (q ^ 2) (q ^ 2) (w - rv) * qPoch (q ^ 2) (q ^ 2) (rv + w + 1) *
        qPoch (q ^ 2) (q ^ 2) (m - w) * qPoch q (q ^ 2) rv)) *
    (1 - qPoch q (q ^ 2) (δ - 1) * qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w /
      (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) * qPoch q (q ^ 2) w))

lemma mult_step_odd {m r : ℕ} (hr : r < m) {q : ℝ} (hq : 1 < q) :
    mult (2 * m + 1) (r + 1) q / mult (2 * m + 1) r q =
      ((q ^ (2 * (2 * m + 1 - r)) - 1) / (q ^ (2 * (r + 1)) - 1)) *
        (q * (1 + q ^ (2 * (m - r) - 1)) / (1 + q ^ (2 * (m - r) + 1))) := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  set n := 2 * m + 1
  set v := m - r
  have hv1 : 1 ≤ v := by omega
  have hnv : n - 2 * r = 2 * v + 1 := by omega
  unfold mult
  set A0 := qPoch (-(q ^ (-(r : ℤ)))) q (n - r)
  set B0 := qPoch (-(q ^ ((r : ℤ) - (n : ℤ)))) q r
  set A1 := qPoch (-(q ^ (-((r + 1 : ℕ) : ℤ)))) q (n - (r + 1))
  set B1 := qPoch (-(q ^ (((r + 1 : ℕ) : ℤ) - (n : ℤ)))) q (r + 1)
  have hA0_pos : 0 < A0 := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
  have hB0_pos : 0 < B0 := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
  have hA1_pos : 0 < A1 := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
  have hB1_pos : 0 < B1 := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
  have hX_ne : qPoch (-1) q n ≠ 0 := ne_of_gt (qPoch_neg_pos (by norm_num) hq0 n)
  -- Relate A0 and A1 via intermediate qPoch (-(q^(-r))) q (n - (r + 1))
  have hA_rel : (1 + q ^ (-((r + 1 : ℕ) : ℤ))) * A0 =
      A1 * (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 1)) * (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 2)) := by
    set Amid := qPoch (-(q ^ (-(r : ℤ)))) q (n - (r + 1))
    have hA0_eq : A0 = Amid * (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 1)) := by
      have hlen : n - r = (n - (r + 1)) + 1 := by omega
      change qPoch (-(q ^ (-(r : ℤ)))) q (n - r) = _
      rw [hlen, qPoch_succ]
      congr 1
      have hz : q ^ (-(r : ℤ)) * q ^ (n - (r + 1)) = q ^ ((n : ℤ) - 2 * (r : ℤ) - 1) := by
        rw [← zpow_natCast q (n - (r + 1)), ← zpow_add₀ hqne,
            Nat.cast_sub (by omega : r + 1 ≤ n)]
        congr 1; push_cast; ring
      linarith
    have hA1_eq : (1 + q ^ (-((r + 1 : ℕ) : ℤ))) * Amid =
        A1 * (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 2)) := by
      have h1 := qPoch_succ' (-(q ^ (-((r + 1 : ℕ) : ℤ)))) q (n - (r + 1))
      have h2 := qPoch_succ (-(q ^ (-((r + 1 : ℕ) : ℤ)))) q (n - (r + 1))
      have hsh : -(q ^ (-((r + 1 : ℕ) : ℤ))) * q = -(q ^ (-(r : ℤ))) := by
        rw [neg_mul]; congr 1
        rw [← zpow_add_one₀ hqne]; congr 1; push_cast; ring
      have hend : -(q ^ (-((r + 1 : ℕ) : ℤ))) * q ^ (n - (r + 1)) =
          -(q ^ ((n : ℤ) - 2 * (r : ℤ) - 2)) := by
        rw [neg_mul]; congr 1
        rw [← zpow_natCast q (n - (r + 1)), ← zpow_add₀ hqne,
            Nat.cast_sub (by omega : r + 1 ≤ n)]
        congr 1; push_cast; ring
      rw [hsh] at h1; rw [hend] at h2
      have h12 : (1 - -(q ^ (-((r + 1 : ℕ) : ℤ)))) * Amid =
          A1 * (1 - -(q ^ ((n : ℤ) - 2 * (r : ℤ) - 2))) := h1.symm.trans h2
      linarith
    calc (1 + q ^ (-((r + 1 : ℕ) : ℤ))) * A0
        = ((1 + q ^ (-((r + 1 : ℕ) : ℤ))) * Amid) * (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 1)) := by
          rw [hA0_eq]; ring
      _ = _ := by rw [hA1_eq]; ring
  -- Relate B0 and B1 via intermediate qPoch (-(q^(r + 1 - n))) q r
  have hB_rel : (1 + q ^ ((r : ℤ) - (n : ℤ))) * B1 =
      B0 * (1 + q ^ (2 * (r : ℤ) - (n : ℤ))) * (1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1)) := by
    set Bmid := qPoch (-(q ^ (((r + 1 : ℕ) : ℤ) - (n : ℤ)))) q r
    have hB1_eq : B1 = Bmid * (1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1)) := by
      change qPoch (-(q ^ (((r + 1 : ℕ) : ℤ) - (n : ℤ)))) q (r + 1) = _
      rw [qPoch_succ]
      congr 1
      have hz : q ^ (((r + 1 : ℕ) : ℤ) - (n : ℤ)) * q ^ r =
          q ^ (2 * (r : ℤ) - (n : ℤ) + 1) := by
        rw [← zpow_natCast q r, ← zpow_add₀ hqne]; congr 1; push_cast; ring
      linarith
    have hB0_eq : (1 + q ^ ((r : ℤ) - (n : ℤ))) * Bmid =
        B0 * (1 + q ^ (2 * (r : ℤ) - (n : ℤ))) := by
      have h1 := qPoch_succ' (-(q ^ ((r : ℤ) - (n : ℤ)))) q r
      have h2 := qPoch_succ (-(q ^ ((r : ℤ) - (n : ℤ)))) q r
      have hsh : -(q ^ ((r : ℤ) - (n : ℤ))) * q = -(q ^ (((r + 1 : ℕ) : ℤ) - (n : ℤ))) := by
        rw [neg_mul]; congr 1
        rw [← zpow_add_one₀ hqne]; congr 1; push_cast; ring
      have hend : -(q ^ ((r : ℤ) - (n : ℤ))) * q ^ r = -(q ^ (2 * (r : ℤ) - (n : ℤ))) := by
        rw [neg_mul]; congr 1
        rw [← zpow_natCast q r, ← zpow_add₀ hqne]; congr 1; ring
      rw [hsh] at h1; rw [hend] at h2
      have h12 : (1 - -(q ^ ((r : ℤ) - (n : ℤ)))) * Bmid =
          B0 * (1 - -(q ^ (2 * (r : ℤ) - (n : ℤ)))) := h1.symm.trans h2
      linarith
    calc (1 + q ^ ((r : ℤ) - (n : ℤ))) * B1
        = ((1 + q ^ ((r : ℤ) - (n : ℤ))) * Bmid) * (1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1)) := by
          rw [hB1_eq]; ring
      _ = _ := by rw [hB0_eq]
  -- qBin ratio
  have hqb : qBin n (r + 1) q / qBin n r q = (q ^ (n - r) - 1) / (q ^ (r + 1) - 1) := by
    rw [qBin_eq_qPoch_div (by omega : r + 1 ≤ n) hq, qBin_eq_qPoch_div (by omega : r ≤ n) hq]
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    rw [qPoch_succ q q r]
    have hnr : qPoch q q (n - r) = qPoch q q (n - (r + 1)) * (1 - q ^ (n - r)) := by
      nth_rw 1 [hsub]; rw [qPoch_succ, ← pow_succ', ← hsub]
    have hp_r : (1 : ℝ) - q * q ^ r = 1 - q ^ (r + 1) := by rw [pow_succ']
    rw [hnr, hp_r]
    have h1 := qPoch_self_ne_zero hq n; have h2 := qPoch_self_ne_zero hq r
    have h3 := qPoch_self_ne_zero hq (n - (r + 1))
    have hlt4 := one_lt_pow₀ hq (by omega : r + 1 ≠ 0)
    have h4 : (1 : ℝ) - q ^ (r + 1) ≠ 0 := by linarith
    have h5 : q ^ (r + 1) - 1 ≠ 0 := by linarith
    have h6 : (1 : ℝ) - q ^ (n - r) ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : n - r ≠ 0); linarith
    field_simp; ring
  have hden_a : 1 + q ^ (-((r + 1 : ℕ) : ℤ)) ≠ 0 := ne_of_gt (by positivity)
  have hden_b : 1 + q ^ ((r : ℤ) - (n : ℤ)) ≠ 0 := ne_of_gt (by positivity)
  have hden_c : 1 + q ^ (2 * (r : ℤ) - (n : ℤ)) ≠ 0 := ne_of_gt (by positivity)
  have hden_d : 1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1) ≠ 0 := ne_of_gt (by positivity)
  have hAB_ratio :
      A0 * B0 / (A1 * B1) =
      (1 + q ^ ((r : ℤ) - (n : ℤ))) * (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 1)) *
        (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 2)) /
      ((1 + q ^ (-((r + 1 : ℕ) : ℤ))) * (1 + q ^ (2 * (r : ℤ) - (n : ℤ))) *
        (1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1))) := by
    have hA1ne : A1 ≠ 0 := ne_of_gt hA1_pos; have hB1ne : B1 ≠ 0 := ne_of_gt hB1_pos
    have hA_eq : A0 / A1 = (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 1)) *
        (1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 2)) / (1 + q ^ (-((r + 1 : ℕ) : ℤ))) := by
      rw [div_eq_div_iff hA1ne hden_a]; linarith [hA_rel]
    have hB_eq : B0 / B1 = (1 + q ^ ((r : ℤ) - (n : ℤ))) /
        ((1 + q ^ (2 * (r : ℤ) - (n : ℤ))) * (1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1))) := by
      rw [div_eq_div_iff hB1ne (mul_ne_zero hden_c hden_d)]; linarith [hB_rel]
    calc A0 * B0 / (A1 * B1) = (A0 / A1) * (B0 / B1) := by ring
      _ = _ := by rw [hA_eq, hB_eq]; field_simp
  have hqexp :
      q ^ (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - (n : ℤ))) /
        q ^ ((r : ℤ) * ((r : ℤ) - (n : ℤ))) =
      q ^ (2 * (r : ℤ) + 1 - (n : ℤ)) := by rw [← zpow_sub₀ hqne]; congr 1; push_cast; ring
  have h1 : 1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 1) =
      q ^ ((2 * v : ℕ) : ℤ) * (1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1)) := by
    rw [mul_add, mul_one, ← zpow_add₀ hqne]
    have ha : ((2 * v : ℕ) : ℤ) = (n : ℤ) - 2 * (r : ℤ) - 1 := by omega
    have hb : ((2 * v : ℕ) : ℤ) + (2 * (r : ℤ) - (n : ℤ) + 1) = 0 := by omega
    rw [hb, ha, zpow_zero, add_comm]
  have h2 : 1 + q ^ ((n : ℤ) - 2 * (r : ℤ) - 2) = 1 + q ^ (2 * v - 1) := by
    rw [← zpow_natCast q (2 * v - 1)]; congr 2; omega
  have h3 : 1 + q ^ (2 * (r : ℤ) - (n : ℤ)) =
      q ^ (-((2 * v + 1 : ℕ) : ℤ)) * (1 + q ^ (2 * v + 1)) := by
    rw [mul_add, mul_one, ← zpow_natCast q (2 * v + 1), ← zpow_add₀ hqne, neg_add_cancel, zpow_zero]
    rw [show -((2 * v + 1 : ℕ) : ℤ) = 2 * (r : ℤ) - (n : ℤ) by omega, add_comm]
  have h4 : 1 + q ^ ((r : ℤ) - (n : ℤ)) = q ^ ((r : ℤ) - (n : ℤ)) * (1 + q ^ (n - r)) := by
    rw [mul_add, mul_one, ← zpow_natCast q (n - r), ← zpow_add₀ hqne,
        Nat.cast_sub (by omega : r ≤ n)]
    rw [show (r : ℤ) - (n : ℤ) + ((n : ℤ) - (r : ℤ)) = 0 by ring, zpow_zero, add_comm]
  have h5 : 1 + q ^ (-((r + 1 : ℕ) : ℤ)) = q ^ (-((r + 1 : ℕ) : ℤ)) * (1 + q ^ (r + 1)) := by
    rw [mul_add, mul_one, ← zpow_natCast q (r + 1), ← zpow_add₀ hqne, neg_add_cancel, zpow_zero, add_comm]
  have hq_all :
      q ^ (2 * (r : ℤ) + 1 - (n : ℤ)) * q ^ ((r : ℤ) - (n : ℤ)) * q ^ ((2 * v : ℕ) : ℤ) /
        (q ^ (-((r + 1 : ℕ) : ℤ)) * q ^ (-((2 * v + 1 : ℕ) : ℤ))) = q := by
    rw [← zpow_add₀ hqne, ← zpow_add₀ hqne, ← zpow_add₀ hqne, ← zpow_sub₀ hqne]
    have hnv' : (n : ℤ) - 2 * (r : ℤ) = 2 * (v : ℤ) + 1 := by omega
    rw [show 2 * (r : ℤ) + 1 - (n : ℤ) + ((r : ℤ) - (n : ℤ)) + ((2 * v : ℕ) : ℤ) -
        (-((r + 1 : ℕ) : ℤ) + -((2 * v + 1 : ℕ) : ℤ)) = 1 by push_cast; linarith, zpow_one]
  have hsq1 : q ^ (2 * (n - r)) - 1 = (q ^ (n - r) - 1) * (1 + q ^ (n - r)) := by
    rw [show q ^ (2 * (n - r)) = q ^ (n - r) * q ^ (n - r) by rw [← pow_add]; congr 1; omega]; ring
  have hsq2 : q ^ (2 * (r + 1)) - 1 = (q ^ (r + 1) - 1) * (1 + q ^ (r + 1)) := by
    rw [show q ^ (2 * (r + 1)) = q ^ (r + 1) * q ^ (r + 1) by rw [← pow_add]; congr 1; omega]; ring
  have hA1ne : A1 ≠ 0 := ne_of_gt hA1_pos; have hB1ne : B1 ≠ 0 := ne_of_gt hB1_pos
  have hA0ne : A0 ≠ 0 := ne_of_gt hA0_pos; have hB0ne : B0 ≠ 0 := ne_of_gt hB0_pos
  have hqb0_ne : qBin n r q ≠ 0 := ne_of_gt (qBin_pos (by omega) hq)
  have hqpow0_ne : q ^ ((r : ℤ) * ((r : ℤ) - (n : ℤ))) ≠ 0 := zpow_ne_zero _ hqne
  have hstep_main :
      (q ^ (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - (n : ℤ))) * qBin n (r + 1) q *
          qPoch (-1) q n / (A1 * B1)) /
        (q ^ ((r : ℤ) * ((r : ℤ) - (n : ℤ))) * qBin n r q * qPoch (-1) q n / (A0 * B0)) =
      (q ^ (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - (n : ℤ))) /
          q ^ ((r : ℤ) * ((r : ℤ) - (n : ℤ)))) *
        (qBin n (r + 1) q / qBin n r q) * (A0 * B0 / (A1 * B1)) := by field_simp
  rw [hstep_main, hqexp, hqb, hAB_ratio, h1, h2, h3, h4, h5, hsq1, hsq2]
  have hd1 : q ^ (r + 1) - 1 ≠ 0 := by have := one_lt_pow₀ hq (by omega : r + 1 ≠ 0); linarith
  have hd2 : 1 + q ^ (r + 1) ≠ 0 := ne_of_gt (by positivity)
  have hd3 : 1 + q ^ (2 * v + 1) ≠ 0 := ne_of_gt (by positivity)
  have hd4 : q ^ (-((r + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hqne
  have hd5 : q ^ (-((2 * v + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hqne
  calc q ^ (2 * (r : ℤ) + 1 - (n : ℤ)) * ((q ^ (n - r) - 1) / (q ^ (r + 1) - 1)) *
        (q ^ ((r : ℤ) - (n : ℤ)) * (1 + q ^ (n - r)) *
          (q ^ ((2 * v : ℕ) : ℤ) * (1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1))) * (1 + q ^ (2 * v - 1)) /
        (q ^ (-((r + 1 : ℕ) : ℤ)) * (1 + q ^ (r + 1)) *
          (q ^ (-((2 * v + 1 : ℕ) : ℤ)) * (1 + q ^ (2 * v + 1))) *
          (1 + q ^ (2 * (r : ℤ) - (n : ℤ) + 1))))
      = (q ^ (2 * (r : ℤ) + 1 - (n : ℤ)) * q ^ ((r : ℤ) - (n : ℤ)) * q ^ ((2 * v : ℕ) : ℤ) /
          (q ^ (-((r + 1 : ℕ) : ℤ)) * q ^ (-((2 * v + 1 : ℕ) : ℤ)))) *
        ((q ^ (n - r) - 1) * (1 + q ^ (n - r)) / ((q ^ (r + 1) - 1) * (1 + q ^ (r + 1)))) *
        ((1 + q ^ (2 * v - 1)) / (1 + q ^ (2 * v + 1))) := by field_simp
    _ = _ := by rw [hq_all]; ring

/-- Clean `r = m - v` induction proving the Eq. (69) prefactor equals `L_0(2m + 1, r)`. -/
theorem C_prefactor_eq_L0 (m r : ℕ) (hr : r ≤ m) {q : ℝ} (hq : 1 < q) :
    (cardX (2 * m + 1) q / (2 * mult (2 * m + 1) r q)) *
      (N_mat (m - r) (m - r) q / d_u m (m - r) q) * qBin m (m - r) (q ^ 2) =
    L0 (2 * m + 1) r q := by
  have hb : 1 < q ^ 2 := by nlinarith
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hbne : q ^ 2 ≠ 0 := by positivity
  set b := q ^ 2
  have hLHS_simp : ∀ t ≤ m,
      (cardX (2 * m + 1) q / (2 * mult (2 * m + 1) t q)) *
        (N_mat (m - t) (m - t) q / d_u m (m - t) q) * qBin m (m - t) b =
      (cardX (2 * m + 1) q / (2 * mult (2 * m + 1) t q)) *
        b ^ (-(((m - t) * t : ℕ) : ℤ)) *
        (qPoch q b (m - t) * qPoch b b m / (qPoch b b (2 * (m - t)) * qPoch b b t)) := by
    intro t ht; set v := m - t
    unfold N_mat d_u
    rw [ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, qPoch_zero, one_mul,
        qBin_eq_qPoch_div (by omega : v ≤ m) hb, show m - v = t by omega]
    have h2v : qPoch b b (v + v + 1) = qPoch b b (2 * v) * (1 - b ^ (2 * v + 1)) := by
      rw [show v + v + 1 = 2 * v + 1 by omega, qPoch_succ, ← pow_succ']
    have hch : Nat.choose (v + 1) 2 + Nat.choose v 2 = v * v := by
      have hgen : ∀ k : ℕ, Nat.choose (k + 1) 2 + Nat.choose k 2 = k * k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          have h1 : (k + 2).choose 2 = (k + 1) + (k + 1).choose 2 := by
            rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
          have h2 : (k + 1).choose 2 = k + k.choose 2 := by
            rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
          nlinarith
      exact hgen v
    have hpow : b ^ (v * v) / b ^ (m * v) = b ^ (-((v * t : ℕ) : ℤ)) := by
      rw [← zpow_natCast b (v * v), ← zpow_natCast b (m * v), ← zpow_sub₀ hbne]
      congr 1
      have hmt : (m : ℤ) = (v : ℤ) + (t : ℤ) := by omega
      push_cast; nlinarith
    rw [h2v, hch]
    have h1 : (1 : ℝ) - b ^ (2 * v + 1) ≠ 0 := by
      have := one_lt_pow₀ hb (by omega : 2 * v + 1 ≠ 0); linarith
    have h2 := qPoch_self_ne_zero hb (2 * v); have h3 := qPoch_self_ne_zero hb v
    have h4 := qPoch_self_ne_zero hb t; have h5 := qPoch_odd_ne_zero hq v
    have h6 : b ^ (m * v) ≠ 0 := pow_ne_zero _ hbne
    calc (cardX (2 * m + 1) q / (2 * mult (2 * m + 1) t q)) *
          ((b ^ (v * v) * (1 - b ^ (2 * v + 1)) / (qPoch b b (2 * v) * (1 - b ^ (2 * v + 1)))) /
            (b ^ (m * v) / (qPoch q b v * qPoch b b v))) *
          (qPoch b b m / (qPoch b b v * qPoch b b t))
        = (cardX (2 * m + 1) q / (2 * mult (2 * m + 1) t q)) * (b ^ (v * v) / b ^ (m * v)) *
          (qPoch q b v * qPoch b b m / (qPoch b b (2 * v) * qPoch b b t)) := by field_simp
      _ = _ := by rw [hpow]
  induction r with
  | zero =>
    rw [hLHS_simp 0 (Nat.zero_le m)]
    simp only [Nat.sub_zero, mul_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one, qPoch_zero,
      L0, Finset.prod_range_zero, mult_zero_eq_one _ hq]
    have hcard : cardX (2 * m + 1) q / 2 =
        qPoch b b (2 * m) / (qPoch q b m * qPoch b b m) := by
      rw [cardX, Finset.prod_range_succ', pow_zero, euler_product_odd m hq]
      have h2m : qPoch b b (2 * m) = qPoch b b m * qPoch (b ^ (m + 1)) b m := by
        rw [show 2 * m = m + m by omega, qPoch_add, ← pow_succ']
      rw [h2m]
      have hratio :
          ∏ i ∈ Finset.range m, (q ^ (2 * m + 2 * i + 2) - 1) / (q ^ (2 * i + 1) - 1) =
          qPoch (b ^ (m + 1)) b m / qPoch q b m := by
        unfold qPoch; rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hp1 : b ^ (m + 1) * b ^ i = q ^ (2 * m + 2 * i + 2) := by
          dsimp only [b]; rw [← pow_add, ← pow_mul]; congr 1; omega
        have hp2 : q * b ^ i = q ^ (2 * i + 1) := by dsimp only [b]; rw [← pow_mul, ← pow_succ']
        rw [hp1, hp2]
        have hlt := one_lt_pow₀ hq (by omega : 2 * i + 1 ≠ 0)
        have hne1 : q ^ (2 * i + 1) - 1 ≠ 0 := by linarith
        have hne2 : (1 : ℝ) - q ^ (2 * i + 1) ≠ 0 := by linarith
        field_simp; ring
      have hne_m := qPoch_self_ne_zero hb m; have hne_q := qPoch_odd_ne_zero hq m
      rw [hratio]; field_simp; ring
    have hne1 : qPoch q b m ≠ 0 := qPoch_odd_ne_zero hq m
    have hne2 := qPoch_self_ne_zero hb m; have hne3 := qPoch_self_ne_zero hb (2 * m)
    rw [hcard]; field_simp
  | succ r ih =>
    have hr_lt : r < m := by omega
    have hih := ih (by omega)
    set v := m - r; have hv1 : 1 ≤ v := by omega
    have hv_sub : m - (r + 1) = v - 1 := by omega
    have hL0_step :
        L0 (2 * m + 1) (r + 1) q =
        L0 (2 * m + 1) r q *
          ((1 - q ^ (-((4 * v : ℕ) : ℤ))) * (1 + q ^ (-((2 * v + 1 : ℕ) : ℤ))) /
            (1 - q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ)))) := by
      unfold L0; rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      have hnum_rel :
          (∏ a ∈ Finset.range (r + 1),
            (1 - q ^ (-((2 * (2 * m + 1) - 4 * (r + 1) + 2 + 2 * a : ℕ) : ℤ)))) *
          (1 - q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ))) =
          (∏ a ∈ Finset.range r,
            (1 - q ^ (-((2 * (2 * m + 1) - 4 * r + 2 + 2 * a : ℕ) : ℤ)))) *
          ((1 - q ^ (-((4 * v : ℕ) : ℤ))) * (1 - q ^ (-((4 * v + 2 : ℕ) : ℤ)))) := by
        have hA :
            (∏ a ∈ Finset.range (r + 1),
              (1 - q ^ (-((2 * (2 * m + 1) - 4 * (r + 1) + 2 + 2 * a : ℕ) : ℤ)))) *
            (1 - q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ))) =
            ∏ j ∈ Finset.range (r + 2), (1 - q ^ (-((4 * v + 2 * j : ℕ) : ℤ))) := by
          conv_rhs => rw [Finset.prod_range_succ]
          congr 1
          · refine Finset.prod_congr rfl fun a _ => by congr 4; omega
          · congr 4; omega
        have hB :
            (∏ a ∈ Finset.range r,
              (1 - q ^ (-((2 * (2 * m + 1) - 4 * r + 2 + 2 * a : ℕ) : ℤ)))) *
            ((1 - q ^ (-((4 * v : ℕ) : ℤ))) * (1 - q ^ (-((4 * v + 2 : ℕ) : ℤ)))) =
            ∏ j ∈ Finset.range (r + 2), (1 - q ^ (-((4 * v + 2 * j : ℕ) : ℤ))) := by
          rw [Finset.prod_range_succ', Finset.prod_range_succ']
          have hshift :
              ∏ a ∈ Finset.range r,
                (1 - q ^ (-((2 * (2 * m + 1) - 4 * r + 2 + 2 * a : ℕ) : ℤ))) =
              ∏ a ∈ Finset.range r, (1 - q ^ (-((4 * v + 2 * (a + 1 + 1) : ℕ) : ℤ))) :=
            Finset.prod_congr rfl fun a _ => by congr 4; omega
          rw [hshift, show 4 * v + 2 * 0 = 4 * v by omega,
              show 4 * v + 2 * (0 + 1) = 4 * v + 2 by omega]; ring
        exact hA.trans hB.symm
      have hden_rel :
          ∏ a ∈ Finset.range (r + 1),
            (1 - q ^ (-((2 * m + 1 - 2 * (r + 1) + 2 * a + 2 : ℕ) : ℤ))) =
          (1 - q ^ (-((2 * v + 1 : ℕ) : ℤ))) *
            ∏ a ∈ Finset.range r,
              (1 - q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ))) := by
        rw [Finset.prod_range_succ', mul_comm]
        congr 1
        · congr 4; omega
        · refine Finset.prod_congr rfl fun a _ => by congr 4; omega
      have hdiff_sq :
          1 - q ^ (-((4 * v + 2 : ℕ) : ℤ)) =
          (1 - q ^ (-((2 * v + 1 : ℕ) : ℤ))) * (1 + q ^ (-((2 * v + 1 : ℕ) : ℤ))) := by
        have hsq : q ^ (-((4 * v + 2 : ℕ) : ℤ)) =
            q ^ (-((2 * v + 1 : ℕ) : ℤ)) * q ^ (-((2 * v + 1 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ hqne]; congr 1; push_cast; ring
        rw [hsq]; ring
      have hne_sub : ∀ k : ℕ, 1 ≤ k → 1 - q ^ (-(k : ℤ)) ≠ 0 := fun k hk => by
        have : q ^ (-(k : ℤ)) < 1 := by
          rw [zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))
        linarith
      have hd1 := hne_sub (2 * (2 * m + 1 - r)) (by omega)
      have hd2 := hne_sub (2 * v + 1) (by omega)
      have hden_r : ∏ a ∈ Finset.range r,
          (1 - q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun a _ => hne_sub _ (by omega)
      rw [hden_rel]; rw [hdiff_sq] at hnum_rel; field_simp; linear_combination hnum_rel
    rw [hL0_step, ← hih, hLHS_simp (r + 1) hr, hLHS_simp r (by omega), hv_sub]
    have hmult := mult_step_odd hr_lt hq
    have hm_r_ne : mult (2 * m + 1) r q ≠ 0 := ne_of_gt (mult_pos (by omega) hq)
    have hm_r1_ne : mult (2 * m + 1) (r + 1) q ≠ 0 := ne_of_gt (mult_pos (by omega) hq)
    have hne_g : q ^ (2 * (2 * m + 1 - r)) - 1 ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 2 * (2 * m + 1 - r) ≠ 0); linarith
    have hne_r1 : q ^ (2 * (r + 1)) - 1 ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 2 * (r + 1) ≠ 0); linarith
    have hne_d : 1 + q ^ (2 * v - 1) ≠ 0 := ne_of_gt (by positivity)
    have hne_d2 : 1 + q ^ (2 * v + 1) ≠ 0 := ne_of_gt (by positivity)
    have hmult_inv :
        mult (2 * m + 1) r q / mult (2 * m + 1) (r + 1) q =
        ((q ^ (2 * (r + 1)) - 1) / (q ^ (2 * (2 * m + 1 - r)) - 1)) *
          ((1 + q ^ (2 * v + 1)) / (q * (1 + q ^ (2 * v - 1)))) := by
      have h1 : (mult (2 * m + 1) (r + 1) q / mult (2 * m + 1) r q)⁻¹ =
          mult (2 * m + 1) r q / mult (2 * m + 1) (r + 1) q := inv_div _ _
      rw [← h1, hmult]; dsimp only [v]; field_simp
    have hqp_odd : qPoch q b v = qPoch q b (v - 1) * (1 - q ^ (2 * v - 1)) := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega, qPoch_succ]
      have hp : q * b ^ (v - 1) = q ^ (2 * v - 1) := by
        dsimp only [b]; rw [← pow_mul, ← pow_succ']; congr 1; omega
      rw [hp]
    have hqp_2v : qPoch b b (2 * v) =
        qPoch b b (2 * (v - 1)) * ((1 - q ^ (2 * v - 1)) * (1 + q ^ (2 * v - 1))) *
          (1 - q ^ (4 * v)) := by
      conv_lhs => rw [show 2 * v = 2 * (v - 1) + 2 by omega, qPoch_succ, qPoch_succ]
      have hp1 : b * b ^ (2 * (v - 1)) = q ^ (2 * v - 1) * q ^ (2 * v - 1) := by
        dsimp only [b]; rw [← pow_succ', ← pow_mul, ← pow_add]; congr 1; omega
      have hp2 : b * b ^ (2 * (v - 1) + 1) = q ^ (4 * v) := by
        dsimp only [b]; rw [← pow_succ', ← pow_mul]; congr 1; omega
      rw [hp1, hp2]; ring
    have hqp_r : qPoch b b (r + 1) = qPoch b b r * (1 - q ^ (2 * (r + 1))) := by
      rw [qPoch_succ]; congr 2; dsimp only [b]; rw [← pow_succ', ← pow_mul]
    have hbp_rel :
        b ^ (-(((v - 1) * (r + 1) : ℕ) : ℤ)) =
        b ^ (-((v * r : ℕ) : ℤ)) * q ^ (2 * (r : ℤ) + 2 - 2 * (v : ℤ)) := by
      dsimp only [b]; rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hqne]
      congr 1; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hv1]; push_cast; ring
    have hL0_pos_pow :
        (1 - q ^ (-((4 * v : ℕ) : ℤ))) * (1 + q ^ (-((2 * v + 1 : ℕ) : ℤ))) /
          (1 - q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ))) =
        q ^ (2 * (r : ℤ) + 1 - 2 * (v : ℤ)) *
          ((q ^ (4 * v) - 1) * (1 + q ^ (2 * v + 1)) / (q ^ (2 * (2 * m + 1 - r)) - 1)) := by
      have ha : 1 - q ^ (-((4 * v : ℕ) : ℤ)) = q ^ (-((4 * v : ℕ) : ℤ)) * (q ^ (4 * v) - 1) := by
        rw [mul_sub, mul_one, ← zpow_natCast q (4 * v), ← zpow_add₀ hqne, neg_add_cancel, zpow_zero]
      have hb' : 1 + q ^ (-((2 * v + 1 : ℕ) : ℤ)) =
          q ^ (-((2 * v + 1 : ℕ) : ℤ)) * (1 + q ^ (2 * v + 1)) := by
        rw [mul_add, mul_one, ← zpow_natCast q (2 * v + 1), ← zpow_add₀ hqne, neg_add_cancel,
            zpow_zero, add_comm]
      have hc : 1 - q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ)) =
          q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ)) * (q ^ (2 * (2 * m + 1 - r)) - 1) := by
        rw [mul_sub, mul_one, ← zpow_natCast q (2 * (2 * m + 1 - r)), ← zpow_add₀ hqne,
            neg_add_cancel, zpow_zero]
      have hqcomb :
          q ^ (-((4 * v : ℕ) : ℤ)) * q ^ (-((2 * v + 1 : ℕ) : ℤ)) /
            q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ)) =
          q ^ (2 * (r : ℤ) + 1 - 2 * (v : ℤ)) := by
        rw [← zpow_add₀ hqne, ← zpow_sub₀ hqne]; congr 1
        have hmr : (m : ℤ) = (r : ℤ) + (v : ℤ) := by omega
        push_cast [Nat.cast_sub (by omega : r ≤ 2 * m + 1)]; linarith
      rw [ha, hb', hc]
      have hne1 : q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hqne
      calc q ^ (-((4 * v : ℕ) : ℤ)) * (q ^ (4 * v) - 1) *
              (q ^ (-((2 * v + 1 : ℕ) : ℤ)) * (1 + q ^ (2 * v + 1))) /
            (q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ)) * (q ^ (2 * (2 * m + 1 - r)) - 1))
          = (q ^ (-((4 * v : ℕ) : ℤ)) * q ^ (-((2 * v + 1 : ℕ) : ℤ)) /
              q ^ (-((2 * (2 * m + 1 - r) : ℕ) : ℤ))) *
            ((q ^ (4 * v) - 1) * (1 + q ^ (2 * v + 1)) / (q ^ (2 * (2 * m + 1 - r)) - 1)) := by
            field_simp
        _ = _ := by rw [hqcomb]
    have hq_div_q : q ^ (2 * (r : ℤ) + 2 - 2 * (v : ℤ)) / q =
        q ^ (2 * (r : ℤ) + 1 - 2 * (v : ℤ)) := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hqne]; congr 1; ring
    have hne_a := qPoch_self_ne_zero hb (2 * (v - 1)); have hne_b := qPoch_self_ne_zero hb r
    have hne_c : (1 : ℝ) - q ^ (2 * v - 1) ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 2 * v - 1 ≠ 0); linarith
    have hne_e : (1 : ℝ) - q ^ (4 * v) ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 4 * v ≠ 0); linarith
    have hne_f : (1 : ℝ) - q ^ (2 * (r + 1)) ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 2 * (r + 1) ≠ 0); linarith
    rw [hL0_pos_pow, hbp_rel, hqp_odd, hqp_2v, hqp_r]
    have hmult_split :
        cardX (2 * m + 1) q / (2 * mult (2 * m + 1) (r + 1) q) =
        (cardX (2 * m + 1) q / (2 * mult (2 * m + 1) r q)) *
          (mult (2 * m + 1) r q / mult (2 * m + 1) (r + 1) q) := by field_simp
    rw [hmult_split, hmult_inv, ← hq_div_q]; field_simp; ring

/-- **Exact Eq. (69) Formula for `S_even(r)` (`1 ≤ r ≤ m`):**
    For `2 ≤ δ ≤ m` and `1 ≤ r ≤ m`,
    `S_even(r) = L_0(2m + 1, r) * ∑_{w ∈ Ico (m - r) (δ - 1)} (-1)^{w - (m - r)} eq69T m δ (m - r) w q`. -/
theorem S_even_eq69 {m δ r : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {q : ℝ} (hq : 1 < q) :
    S_even m q (primalVec (2 * m + 1) (2 * δ - 1) q) r =
      L0 (2 * m + 1) r q *
        ∑ w ∈ Finset.Ico (m - r) (δ - 1),
          (-1 : ℝ) ^ (w - (m - r)) * eq69T m δ (m - r) w q := by
  have hb : 1 < q ^ 2 := by nlinarith
  have hbne : q ^ 2 ≠ 0 := by positivity
  set v := m - r; have hmv : m - v = r := by omega
  set x := primalVec (2 * m + 1) (2 * δ - 1) q
  have hmult_ne : mult (2 * m + 1) r q ≠ 0 := ne_of_gt (mult_pos (by omega) hq)
  have hS_from_N :
      mult (2 * m + 1) r q * S_even m q x r =
      (cardX (2 * m + 1) q / 2) *
        ∑ w ∈ Finset.Icc v m,
          (N_mat v w q / d_u m w q) *
            (if m - w < m + 1 - δ then qBin m (m - w) (q ^ 2) * eq60Ratio m δ (m - w) q
             else qBin m (m - w) (q ^ 2)) := by
    unfold S_even; rw [Finset.mul_sum]
    have hterm :
        ∑ j ∈ Finset.range (m + 1),
          mult (2 * m + 1) r q * (Q_norm (2 * m + 1) r (2 * j) q * x (2 * j)) =
        ∑ j ∈ Finset.range (m + 1),
          (cardX (2 * m + 1) q / 2) *
            (∑ w ∈ Finset.Icc v m, (N_mat v w q / d_u m w q) * C_mat m (m - w) j q) * x (2 * j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hQ := Q_even_from_N_C (m := m) (v := v) (k := j) (by omega)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hq
      unfold Q_mat at hQ
      rw [hmv] at hQ
      have hsubQ :
          ∑ u ∈ Finset.range (m + 1), (N_mat v u q / d_u m u q) * C_mat m (m - u) j q =
          ∑ w ∈ Finset.Icc v m, (N_mat v w q / d_u m w q) * C_mat m (m - w) j q := by
        symm
        refine Finset.sum_subset (fun w hw => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hw).2; omega)) ?_
        intro u hu hnot
        rw [Finset.mem_range] at hu; rw [Finset.mem_Icc] at hnot
        unfold N_mat; rw [ite_eq_right (by omega : ¬(v ≤ u)), zero_div, zero_mul]
      rw [hsubQ] at hQ
      rw [← mul_assoc, hQ]
    rw [hterm]
    have hswap :
        ∑ j ∈ Finset.range (m + 1),
          (cardX (2 * m + 1) q / 2) *
            (∑ w ∈ Finset.Icc v m, (N_mat v w q / d_u m w q) * C_mat m (m - w) j q) * x (2 * j) =
        (cardX (2 * m + 1) q / 2) *
          ∑ w ∈ Finset.Icc v m,
            (N_mat v w q / d_u m w q) *
              (∑ j ∈ Finset.range (m + 1), C_mat m (m - w) j q * x (2 * j)) := by
      rw [Finset.mul_sum]
      have h1 :
          ∑ j ∈ Finset.range (m + 1),
            (cardX (2 * m + 1) q / 2) *
              (∑ w ∈ Finset.Icc v m, (N_mat v w q / d_u m w q) * C_mat m (m - w) j q) * x (2 * j) =
          ∑ j ∈ Finset.range (m + 1), ∑ w ∈ Finset.Icc v m,
            (cardX (2 * m + 1) q / 2) * ((N_mat v w q / d_u m w q) * (C_mat m (m - w) j q * x (2 * j))) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]
    rw [hswap]; congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [primalVec_even_moments hδ2 hδm (by have := (Finset.mem_Icc.mp hw).2; omega : m - w ≤ m) hq]
  have hM_rel : ∀ w ≤ m,
      d_u m w q * M_mat w m q =
      qBin m (m - w) (q ^ 2) * (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w / qPoch q (q ^ 2) w) := by
    intro w hw; unfold d_u M_mat
    rw [ite_eq_left hw, qBin_eq_qPoch_div (by omega : m - w ≤ m) hb, show m - (m - w) = w by omega,
        show qPoch (q ^ 2) (q ^ 2) (m + w) = qPoch (q ^ 2) (q ^ 2) m * qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w by
          rw [qPoch_add, ← pow_succ']]
    have hpow : (q ^ 2) ^ (m * w) * (q ^ 2) ^ (-(w : ℤ) * (m : ℤ)) = 1 := by
      rw [← zpow_natCast (q ^ 2) (m * w), ← zpow_add₀ hbne,
          show ((m * w : ℕ) : ℤ) + -(w : ℤ) * (m : ℤ) = 0 by push_cast; ring, zpow_zero]
    have h1 := qPoch_odd_ne_zero hq w; have h2 := qPoch_self_ne_zero hb w
    have h3 := qPoch_self_ne_zero hb (m - w)
    calc ((q ^ 2) ^ (m * w) / (qPoch q (q ^ 2) w * qPoch (q ^ 2) (q ^ 2) w)) *
          ((q ^ 2) ^ (-(w : ℤ) * (m : ℤ)) *
            (qPoch (q ^ 2) (q ^ 2) m * qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w) /
            qPoch (q ^ 2) (q ^ 2) (m - w))
        = ((q ^ 2) ^ (m * w) * (q ^ 2) ^ (-(w : ℤ) * (m : ℤ))) *
          (qPoch (q ^ 2) (q ^ 2) m * qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w /
            (qPoch q (q ^ 2) w * qPoch (q ^ 2) (q ^ 2) w * qPoch (q ^ 2) (q ^ 2) (m - w))) := by field_simp
      _ = _ := by rw [hpow, one_mul]; field_simp
  set α := qPoch q (q ^ 2) (δ - 1) / qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1)
  have hNM_zero : ∑ w ∈ Finset.Icc v m, N_mat v w q * M_mat w m q = 0 := by
    have hNM := NM_eq_identity (m := m) (u := v) (w := m) (by omega) le_rfl hq
    rw [ite_eq_right (by omega : v ≠ m)] at hNM
    have hsub :
        ∑ w ∈ Finset.Icc v m, N_mat v w q * M_mat w m q =
        ∑ w ∈ Finset.range (m + 1), N_mat v w q * M_mat w m q :=
      Finset.sum_subset (fun w hw => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hw; omega))
        fun w hw hnot => by
          rw [Finset.mem_range] at hw; rw [Finset.mem_Icc] at hnot
          unfold N_mat; rw [ite_eq_right (by omega : ¬(v ≤ w)), zero_mul]
    rw [hsub, hNM]
  have hdiff_sum :
      ∑ w ∈ Finset.Icc v m,
        (N_mat v w q / d_u m w q) *
          (if m - w < m + 1 - δ then qBin m (m - w) (q ^ 2) * eq60Ratio m δ (m - w) q
           else qBin m (m - w) (q ^ 2)) =
      ∑ w ∈ Finset.Ico v (δ - 1),
        (N_mat v w q / d_u m w q) * qBin m (m - w) (q ^ 2) *
          (1 - qPoch q (q ^ 2) (δ - 1) * qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w /
            (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) * qPoch q (q ^ 2) w)) := by
    have hsub0 :
        ∑ w ∈ Finset.Icc v m,
          (N_mat v w q / d_u m w q) *
            (if m - w < m + 1 - δ then qBin m (m - w) (q ^ 2) * eq60Ratio m δ (m - w) q
             else qBin m (m - w) (q ^ 2)) =
        ∑ w ∈ Finset.Icc v m,
          ((N_mat v w q / d_u m w q) *
            (if m - w < m + 1 - δ then qBin m (m - w) (q ^ 2) * eq60Ratio m δ (m - w) q
             else qBin m (m - w) (q ^ 2)) - α * (N_mat v w q * M_mat w m q)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hNM_zero, mul_zero, sub_zero]
    rw [hsub0]; symm
    refine Finset.sum_subset_zero_on_sdiff (fun w hw => by
      have ⟨hvw, hwδ⟩ := Finset.mem_Ico.mp hw; exact Finset.mem_Icc.mpr ⟨hvw, by omega⟩) ?_ ?_
    · intro w hw
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ico] at hw
      have hM_div : M_mat w m q =
          qBin m (m - w) (q ^ 2) *
            (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w / qPoch q (q ^ 2) w) / d_u m w q := by
        rw [eq_div_iff (d_u_ne_zero m w hq), mul_comm]; exact hM_rel w hw.1.2
      by_cases hlt : m - w < m + 1 - δ
      · rw [ite_eq_left hlt, hM_div]; unfold eq60Ratio; rw [show m - (m - w) = w by omega]
        dsimp only [α]
        have h1 := qPoch_b_shift_ne_zero m (δ - 1) hq; have h2 := qPoch_odd_ne_zero hq w
        have hdu := d_u_ne_zero m w hq; field_simp; ring
      · have hw_eq : w = δ - 1 := by omega
        rw [ite_eq_right hlt, hM_div, hw_eq]; dsimp only [α]
        have h1 := qPoch_b_shift_ne_zero m (δ - 1) hq; have h2 := qPoch_odd_ne_zero hq (δ - 1)
        have hdu := d_u_ne_zero m (δ - 1) hq; field_simp; ring
    · intro w hw
      have ⟨hvw, hwδ⟩ := Finset.mem_Ico.mp hw
      rw [ite_eq_right (by omega : ¬(m - w < m + 1 - δ))]
      have hM_div : M_mat w m q =
          qBin m (m - w) (q ^ 2) *
            (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w / qPoch q (q ^ 2) w) / d_u m w q := by
        rw [eq_div_iff (d_u_ne_zero m w hq), mul_comm]; exact hM_rel w (by omega)
      rw [hM_div]; dsimp only [α]
      have h1 := qPoch_b_shift_ne_zero m (δ - 1) hq; have h2 := qPoch_odd_ne_zero hq w
      have hdu := d_u_ne_zero m w hq; field_simp
  have hterm_eq : ∀ w ∈ Finset.Ico v (δ - 1),
      (N_mat v w q / d_u m w q) * qBin m (m - w) (q ^ 2) *
        (1 - qPoch q (q ^ 2) (δ - 1) * qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w /
          (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) * qPoch q (q ^ 2) w)) =
      ((N_mat v v q / d_u m v q) * qBin m (m - v) (q ^ 2)) *
        ((-1 : ℝ) ^ (w - v) * eq69T m δ v w q) := by
    intro w hw; have ⟨hvw, hwδ⟩ := Finset.mem_Ico.mp hw; unfold eq69T
    suffices hcore :
        (N_mat v w q / d_u m w q) * qBin m (m - w) (q ^ 2) =
        ((N_mat v v q / d_u m v q) * qBin m (m - v) (q ^ 2)) *
          ((-1 : ℝ) ^ (w - v) *
            (q ^ 2) ^ ((Nat.choose (w + 1) 2 : ℤ) - (Nat.choose (v + 1) 2 : ℤ) -
              (m : ℤ) * ((w : ℤ) - (v : ℤ))) *
            (qPoch (q ^ 2) (q ^ 2) (2 * v + 1) * qPoch (q ^ 2) (q ^ 2) (m - v) * qPoch q (q ^ 2) w /
              (qPoch (q ^ 2) (q ^ 2) (w - v) * qPoch (q ^ 2) (q ^ 2) (v + w + 1) *
                qPoch (q ^ 2) (q ^ 2) (m - w) * qPoch q (q ^ 2) v))) by rw [hcore]; ring
    unfold N_mat d_u
    rw [ite_eq_left hvw, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, qPoch_zero, one_mul,
        qBin_eq_qPoch_div (by omega : m - w ≤ m) hb, qBin_eq_qPoch_div (by omega : m - v ≤ m) hb,
        show m - (m - w) = w by omega, show m - (m - v) = v by omega,
        show v + v + 1 = 2 * v + 1 by omega]
    have hpow_rel :
        (q ^ 2) ^ (Nat.choose (w + 1) 2 + Nat.choose v 2) / (q ^ 2) ^ (m * w) =
        ((q ^ 2) ^ (Nat.choose (v + 1) 2 + Nat.choose v 2) / (q ^ 2) ^ (m * v)) *
          (q ^ 2) ^ ((Nat.choose (w + 1) 2 : ℤ) - (Nat.choose (v + 1) 2 : ℤ) -
            (m : ℤ) * ((w : ℤ) - (v : ℤ))) := by
      rw [← zpow_natCast (q ^ 2) (Nat.choose (w + 1) 2 + Nat.choose v 2),
          ← zpow_natCast (q ^ 2) (m * w), ← zpow_sub₀ hbne,
          ← zpow_natCast (q ^ 2) (Nat.choose (v + 1) 2 + Nat.choose v 2),
          ← zpow_natCast (q ^ 2) (m * v), ← zpow_sub₀ hbne, ← zpow_add₀ hbne]
      congr 1; push_cast; ring
    have h1 := qPoch_self_ne_zero hb (w - v); have h2 := qPoch_self_ne_zero hb (v + w + 1)
    have h3 := qPoch_self_ne_zero hb (2 * v + 1); have h4 := qPoch_self_ne_zero hb (m - w)
    have h5 := qPoch_self_ne_zero hb (m - v); have h6 := qPoch_self_ne_zero hb w
    have h7 := qPoch_self_ne_zero hb v; have h8 := qPoch_odd_ne_zero hq w
    have h9 := qPoch_odd_ne_zero hq v
    have h10 : (q ^ 2) ^ (m * w) ≠ 0 := pow_ne_zero _ hbne
    have h11 : (q ^ 2) ^ (m * v) ≠ 0 := pow_ne_zero _ hbne
    calc ((-1 : ℝ) ^ (w - v) * (q ^ 2) ^ (Nat.choose (w + 1) 2 + Nat.choose v 2) *
            (1 - (q ^ 2) ^ (2 * v + 1)) /
            (qPoch (q ^ 2) (q ^ 2) (w - v) * qPoch (q ^ 2) (q ^ 2) (v + w + 1)) /
            ((q ^ 2) ^ (m * w) / (qPoch q (q ^ 2) w * qPoch (q ^ 2) (q ^ 2) w))) *
          (qPoch (q ^ 2) (q ^ 2) m / (qPoch (q ^ 2) (q ^ 2) (m - w) * qPoch (q ^ 2) (q ^ 2) w))
        = ((q ^ 2) ^ (Nat.choose (w + 1) 2 + Nat.choose v 2) / (q ^ 2) ^ (m * w)) *
          ((-1 : ℝ) ^ (w - v) * (1 - (q ^ 2) ^ (2 * v + 1)) * qPoch q (q ^ 2) w *
            qPoch (q ^ 2) (q ^ 2) m /
            (qPoch (q ^ 2) (q ^ 2) (w - v) * qPoch (q ^ 2) (q ^ 2) (v + w + 1) *
              qPoch (q ^ 2) (q ^ 2) (m - w))) := by field_simp
      _ = ((q ^ 2) ^ (Nat.choose (v + 1) 2 + Nat.choose v 2) / (q ^ 2) ^ (m * v)) *
          (q ^ 2) ^ ((Nat.choose (w + 1) 2 : ℤ) - (Nat.choose (v + 1) 2 : ℤ) -
            (m : ℤ) * ((w : ℤ) - (v : ℤ))) *
          ((-1 : ℝ) ^ (w - v) * (1 - (q ^ 2) ^ (2 * v + 1)) * qPoch q (q ^ 2) w *
            qPoch (q ^ 2) (q ^ 2) m /
            (qPoch (q ^ 2) (q ^ 2) (w - v) * qPoch (q ^ 2) (q ^ 2) (v + w + 1) *
              qPoch (q ^ 2) (q ^ 2) (m - w))) := by rw [hpow_rel]
      _ = _ := by field_simp
  have hC := C_prefactor_eq_L0 m r hrm hq
  rw [hdiff_sum] at hS_from_N
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum] at hS_from_N
  have hS_div :
      S_even m q x r =
      ((cardX (2 * m + 1) q / (2 * mult (2 * m + 1) r q)) *
        (N_mat v v q / d_u m v q) * qBin m (m - v) (q ^ 2)) *
      ∑ w ∈ Finset.Ico v (δ - 1), (-1 : ℝ) ^ (w - v) * eq69T m δ v w q := by
    have hmul : mult (2 * m + 1) r q * S_even m q x r =
        mult (2 * m + 1) r q *
          (((cardX (2 * m + 1) q / (2 * mult (2 * m + 1) r q)) *
            (N_mat v v q / d_u m v q) * qBin m (m - v) (q ^ 2)) *
          ∑ w ∈ Finset.Ico v (δ - 1), (-1 : ℝ) ^ (w - v) * eq69T m δ v w q) := by
      rw [hS_from_N]; field_simp
    exact mul_left_cancel₀ hmult_ne hmul
  rw [hS_div]; dsimp only [v]; rw [hmv, ← qBin_symm hrm hb, hC]

/-- **Gap Vanishing (`S_even`):** `S_even(r) = 0` for all `1 ≤ r ≤ t_gap = m + 1 - δ`. -/
theorem S_even_gap_zero {m δ r : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) (hr1 : 1 ≤ r)
    (hr_gap : r ≤ m + 1 - δ) {q : ℝ} (hq : 1 < q) :
    S_even m q (primalVec (2 * m + 1) (2 * δ - 1) q) r = 0 := by
  rw [S_even_eq69 hδ2 hδm hr1 (by omega) hq]
  have hempty : Finset.Ico (m - r) (δ - 1) = ∅ :=
    Finset.Ico_eq_empty_of_le (by omega)
  rw [hempty, Finset.sum_empty, mul_zero]

/-- **Gap Vanishing (`S_odd`):** `S_odd(k) = 0` for all `1 ≤ k ≤ t_gap = m + 1 - δ`. -/
theorem S_odd_gap_zero {m δ k : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) (hk1 : 1 ≤ k)
    (hk_gap : k ≤ m + 1 - δ) {q : ℝ} (hq : 1 < q) :
    S_odd m q (primalVec (2 * m + 1) (2 * δ - 1) q) k = 0 := by
  obtain ⟨hcouple, htop⟩ := primalVec_generic_couple_and_top hδ2 hδm hq
  rw [lemma2_gamma_telescoping hq hcouple htop k hk1 (by omega)]
  refine Finset.sum_eq_zero fun r hr => ?_
  have ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
  rw [S_even_gap_zero hδ2 hδm hr1 (by omega) hq, mul_zero]

end

end DnOddLP
