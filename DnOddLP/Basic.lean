import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# DnOddLP.Basic: Dual Polar Scheme `D_n(q)` Basics, Orthogonality, Lemma 1 & Weak Duality

Primary source:
- Kai-Uwe Schmidt & Charlene Weiß, *"The linear programming optimum for packings in classical
  association schemes"*, `arXiv:2508.12806v2` (27 Mar 2026), §3 Conjecture (after Cor. 3.2),
  Eq. (35), and Table 1 & Table 2 (`p = q, e = -1`; BCN '89 `e_BCN = 0`).
- Anchored in Schmidt & Weiß, *Combinatorial Theory* 3(1) (2023), `arXiv:2203.06709v2` Cor. 3.4(d).

This module defines the `q`-Pochhammer symbol, `q`-binomial coefficient, and exact `D_n(q)`
association scheme parameters (`cardX`, `valency`, `mult`, `genPoly`, `P_mat`, `Q_norm`, `Q_mat`),
proves exact binding to `arXiv:2508.12806v2` Eq. (35) and Table 1 & Table 2 (`p = q, e = -1`), proves full
eigenmatrix orthogonality (`PQ = QP = |X| I`) via `n`-induction, Lemma 1 (4-term `P`-recurrence),
the odd Euler product identity, and Delsarte LP weak duality.
-/

namespace DnOddLP

noncomputable section

open Finset BigOperators Polynomial

/-! ### 1. `q`-Pochhammer Symbol and `q`-Binomial Coefficients -/

/-- `q`-Pochhammer symbol `(a; r)_k = ∏_{j=0}^{k-1} (1 - a r^j)`. -/
def qPoch (a r : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - a * r ^ j)

/-- `q`-binomial coefficient `[n ; k]_r`. Returns `0` when `k > n`. -/
def qBin (n k : ℕ) (r : ℝ) : ℝ :=
  if k ≤ n then
    (∏ j ∈ Finset.range k, (r ^ (n - j) - 1)) / (∏ j ∈ Finset.range k, (r ^ (k - j) - 1))
  else 0

@[simp] lemma qPoch_zero (a r : ℝ) : qPoch a r 0 = 1 := by
  simp [qPoch]

lemma qPoch_succ (a r : ℝ) (k : ℕ) :
    qPoch a r (k + 1) = qPoch a r k * (1 - a * r ^ k) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qPoch_succ' (a r : ℝ) (k : ℕ) :
    qPoch a r (k + 1) = (1 - a) * qPoch (a * r) r k := by
  simp only [qPoch, Finset.prod_range_succ', pow_zero, mul_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

lemma qPoch_add (a r : ℝ) (k m : ℕ) :
    qPoch a r (k + m) = qPoch a r k * qPoch (a * r ^ k) r m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, qPoch_succ, ih, qPoch_succ, mul_assoc]
    congr 1
    ring

lemma qPoch_ne_zero {a r : ℝ} {k : ℕ} (h : ∀ j < k, a * r ^ j ≠ 1) :
    qPoch a r k ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  exact sub_ne_zero.mpr (h j hj).symm

lemma qPoch_self_ne_zero {r : ℝ} (hr : 1 < r) (k : ℕ) : qPoch r r k ≠ 0 := by
  refine qPoch_ne_zero fun j _ => ne_of_gt ?_
  have hr0 : 0 < r := by linarith
  have h1 : (1 : ℝ) ≤ r ^ j := one_le_pow₀ (le_of_lt hr)
  nlinarith

lemma qPoch_neg_pos {a r : ℝ} (ha : a ≤ 0) (hr : 0 < r) (k : ℕ) :
    0 < qPoch a r k := by
  unfold qPoch
  refine Finset.prod_pos fun j _ => ?_
  have hpow : 0 < r ^ j := pow_pos hr j
  nlinarith

lemma qPoch_pos_of_lt_one {a r : ℝ} (ha : 0 ≤ a) (har : a < 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (k : ℕ) : 0 < qPoch a r k := by
  unfold qPoch
  refine Finset.prod_pos fun j _ => ?_
  have h1 : r ^ j ≤ 1 := pow_le_one₀ (le_of_lt hr0) hr1
  have h2 : a * r ^ j ≤ a := mul_le_of_le_one_right ha h1
  linarith

lemma prod_pow_sub_one_eq_qPoch (r : ℝ) (m k : ℕ) :
    ∏ j ∈ Finset.range k, (r ^ (m + j + 1) - 1) = (-1 : ℝ) ^ k * qPoch (r ^ (m + 1)) r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, qPoch_succ, pow_succ]
    have hpow : r ^ (m + k + 1) = r ^ (m + 1) * r ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    ring

lemma prod_sub_rev_eq_qPoch (r : ℝ) {n k : ℕ} (hk : k ≤ n) :
    ∏ j ∈ Finset.range k, (r ^ (n - j) - 1) =
      (-1 : ℝ) ^ k * qPoch (r ^ (n - k + 1)) r k := by
  rw [← prod_pow_sub_one_eq_qPoch r (n - k) k]
  refine Finset.prod_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj; rw [Finset.mem_range] at hj; congr 2; omega

theorem qBin_eq_qPoch_div {n k : ℕ} {r : ℝ} (hk : k ≤ n) (hr : 1 < r) :
    qBin n k r = qPoch r r n / (qPoch r r k * qPoch r r (n - k)) := by
  rw [qBin, ite_eq_left hk, prod_sub_rev_eq_qPoch r hk, prod_sub_rev_eq_qPoch r le_rfl]
  simp only [Nat.sub_self, zero_add, pow_one]
  have hsplit : qPoch r r n = qPoch r r (n - k) * qPoch (r ^ (n - k + 1)) r k := by
    have hn : n = (n - k) + k := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hn]
    rw [qPoch_add]
    congr 1
    rw [pow_succ']
  have h1 : qPoch r r k ≠ 0 := qPoch_self_ne_zero hr k
  have h2 : qPoch r r (n - k) ≠ 0 := qPoch_self_ne_zero hr (n - k)
  have h3 : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hsplit]
  field_simp

theorem qBin_symm {n k : ℕ} {r : ℝ} (hk : k ≤ n) (hr : 1 < r) :
    qBin n (n - k) r = qBin n k r := by
  rw [qBin_eq_qPoch_div (Nat.sub_le n k) hr, qBin_eq_qPoch_div hk hr,
      Nat.sub_sub_self hk, mul_comm]

@[simp] lemma qBin_zero_right (n : ℕ) (r : ℝ) : qBin n 0 r = 1 := by
  simp [qBin]

lemma qBin_self (n : ℕ) {r : ℝ} (hr : 1 < r) : qBin n n r = 1 := by
  rw [qBin_eq_qPoch_div le_rfl hr, Nat.sub_self, qPoch_zero, mul_one,
      div_self (qPoch_self_ne_zero hr n)]

lemma qBin_of_gt {n k : ℕ} (h : n < k) (r : ℝ) : qBin n k r = 0 := by
  simp [qBin, Nat.not_le.mpr h]

theorem qBin_pos {n k : ℕ} {r : ℝ} (hk : k ≤ n) (hr : 1 < r) : 0 < qBin n k r := by
  rw [qBin, ite_eq_left hk]
  refine div_pos ?_ ?_
  · refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_range] at hj
    have : 1 < r ^ (n - j) := one_lt_pow₀ hr (by omega)
    linarith
  · refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_range] at hj
    have : 1 < r ^ (k - j) := one_lt_pow₀ hr (by omega)
    linarith

lemma qBin_nonneg (n k : ℕ) {r : ℝ} (hr : 1 < r) : 0 ≤ qBin n k r := by
  by_cases hk : k ≤ n
  · exact le_of_lt (qBin_pos hk hr)
  · rw [qBin, ite_eq_right hk]

theorem qBin_pascal_left (n k : ℕ) {r : ℝ} (hr : 1 < r) :
    qBin (n + 1) (k + 1) r = r ^ (k + 1) * qBin n (k + 1) r + qBin n k r := by
  by_cases h1 : k + 1 ≤ n
  · have hkn : k ≤ n := by omega
    rw [qBin_eq_qPoch_div (by omega) hr, qBin_eq_qPoch_div h1 hr, qBin_eq_qPoch_div hkn hr]
    have hsub1 : n + 1 - (k + 1) = n - k := by omega
    have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub1, qPoch_succ r r n, qPoch_succ r r k]
    have hnk : qPoch r r (n - k) = qPoch r r (n - (k + 1)) * (1 - r * r ^ (n - (k + 1))) := by
      rw [hsub2, qPoch_succ]
    have hp1 : qPoch r r k ≠ 0 := qPoch_self_ne_zero hr k
    have hp2 : qPoch r r (n - (k + 1)) ≠ 0 := qPoch_self_ne_zero hr _
    have hp3 : (1 : ℝ) - r * r ^ k ≠ 0 := by
      have : 1 < r * r ^ k := by
        have := one_le_pow₀ (le_of_lt hr) (n := k); nlinarith
      linarith
    have hp4 : (1 : ℝ) - r * r ^ (n - (k + 1)) ≠ 0 := by
      have : 1 < r * r ^ (n - (k + 1)) := by
        have := one_le_pow₀ (le_of_lt hr) (n := n - (k + 1)); nlinarith
      linarith
    have hpow : r ^ (k + 1) * (r * r ^ (n - (k + 1))) = r * r ^ n := by
      rw [← pow_succ', ← pow_add, ← pow_succ']; congr 1; omega
    rw [hnk]
    field_simp
    congr 1
    linear_combination hpow - pow_succ' r k
  · by_cases h2 : k = n
    · subst h2
      rw [qBin_self (k + 1) hr, qBin_of_gt (by omega), qBin_self k hr]
      ring
    · rw [qBin_of_gt (by omega), qBin_of_gt (by omega), qBin_of_gt (by omega)]
      ring

theorem qBin_pascal_right (n k : ℕ) {r : ℝ} (hr : 1 < r) :
    qBin (n + 1) (k + 1) r = qBin n (k + 1) r + r ^ (n - k) * qBin n k r := by
  by_cases h1 : k + 1 ≤ n
  · have hkn : k ≤ n := by omega
    rw [qBin_eq_qPoch_div (by omega) hr, qBin_eq_qPoch_div h1 hr, qBin_eq_qPoch_div hkn hr]
    have hsub1 : n + 1 - (k + 1) = n - k := by omega
    have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub1, qPoch_succ r r n, qPoch_succ r r k]
    have hnk : qPoch r r (n - k) = qPoch r r (n - (k + 1)) * (1 - r * r ^ (n - (k + 1))) := by
      rw [hsub2, qPoch_succ]
    have hp1 : qPoch r r k ≠ 0 := qPoch_self_ne_zero hr k
    have hp2 : qPoch r r (n - (k + 1)) ≠ 0 := qPoch_self_ne_zero hr _
    have hp3 : (1 : ℝ) - r * r ^ k ≠ 0 := by
      have : 1 < r * r ^ k := by
        have := one_le_pow₀ (le_of_lt hr) (n := k); nlinarith
      linarith
    have hp4 : (1 : ℝ) - r * r ^ (n - (k + 1)) ≠ 0 := by
      have : 1 < r * r ^ (n - (k + 1)) := by
        have := one_le_pow₀ (le_of_lt hr) (n := n - (k + 1)); nlinarith
      linarith
    have hpow1 : r * r ^ (n - (k + 1)) = r ^ (n - k) := by
      rw [← pow_succ']; congr 1; omega
    have hpow2 : r ^ (n - k) * (r * r ^ k) = r * r ^ n := by
      rw [← pow_succ', ← pow_add, ← pow_succ']; congr 1; omega
    rw [hpow1] at hp4
    rw [hnk, hpow1]
    field_simp
    congr 1
    linear_combination hpow2
  · by_cases h2 : k = n
    · subst h2
      rw [qBin_self (k + 1) hr, qBin_of_gt (by omega), qBin_self k hr, Nat.sub_self, pow_zero]
      ring
    · rw [qBin_of_gt (by omega), qBin_of_gt (by omega), qBin_of_gt (by omega)]
      ring

/-! ### 2. Finite `q`-Binomial Theorems -/

theorem coeff_prod_one_add_X (k i : ℕ) {q : ℝ} (hq : 1 < q) :
    (∏ a ∈ Finset.range k, (1 + Polynomial.C (q ^ a) * Polynomial.X)).coeff i =
      q ^ (Nat.choose i 2) * qBin k i q := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [qBin_of_gt, Polynomial.coeff_one]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    cases i with
    | zero =>
      rw [Polynomial.mul_coeff_zero, ih 0]
      simp
    | succ i =>
      have hmul :
          ((∏ a ∈ Finset.range k, (1 + Polynomial.C (q ^ a) * Polynomial.X)) *
            (1 + Polynomial.C (q ^ k) * Polynomial.X)).coeff (i + 1) =
          (∏ a ∈ Finset.range k, (1 + Polynomial.C (q ^ a) * Polynomial.X)).coeff (i + 1) +
            q ^ k * (∏ a ∈ Finset.range k, (1 + Polynomial.C (q ^ a) * Polynomial.X)).coeff i := by
        rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, mul_comm _ (Polynomial.C (q ^ k)),
            mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      rw [hmul, ih (i + 1), ih i, qBin_pascal_right k i hq]
      by_cases hik : i ≤ k
      · have hchoose : Nat.choose (i + 1) 2 = Nat.choose i 2 + i := by
          simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hpow : q ^ k * q ^ Nat.choose i 2 = q ^ Nat.choose (i + 1) 2 * q ^ (k - i) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [mul_add, ← mul_assoc, hpow]
        ring
      · rw [qBin_of_gt (by omega), qBin_of_gt (by omega)]
        ring

theorem coeff_prod_one_sub_X (k i : ℕ) {q : ℝ} (hq : 1 < q) :
    (∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X)).coeff i =
      (-1 : ℝ) ^ i * q ^ (Nat.choose i 2) * qBin k i q := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [qBin_of_gt, Polynomial.coeff_one]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    cases i with
    | zero =>
      rw [Polynomial.mul_coeff_zero, ih 0]
      simp
    | succ i =>
      have hmul :
          ((∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X)) *
            (1 - Polynomial.C (q ^ k) * Polynomial.X)).coeff (i + 1) =
          (∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X)).coeff (i + 1) -
            q ^ k * (∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X)).coeff i := by
        rw [mul_sub, mul_one, Polynomial.coeff_sub, ← mul_assoc, mul_comm _ (Polynomial.C (q ^ k)),
            mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      rw [hmul, ih (i + 1), ih i, qBin_pascal_right k i hq]
      by_cases hik : i ≤ k
      · have hchoose : Nat.choose (i + 1) 2 = Nat.choose i 2 + i := by
          simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hpow : q ^ k * q ^ Nat.choose i 2 = q ^ Nat.choose (i + 1) 2 * q ^ (k - i) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [pow_succ]
        have : q ^ k * ((-1 : ℝ) ^ i * q ^ Nat.choose i 2 * qBin k i q) =
            (-1 : ℝ) ^ i * (q ^ k * q ^ Nat.choose i 2) * qBin k i q := by ring
        rw [this, hpow]
        ring
      · rw [qBin_of_gt (by omega), qBin_of_gt (by omega)]
        ring

lemma coeff_prod_one_add_mul_X (n i : ℕ) (s : ℝ) {q : ℝ} (hq : 1 < q) :
    (∏ a ∈ Finset.range n, (1 + Polynomial.C (q ^ a * s) * Polynomial.X)).coeff i =
      s ^ i * q ^ (Nat.choose i 2) * qBin n i q := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [qBin_of_gt, Polynomial.coeff_one]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    cases i with
    | zero =>
      rw [Polynomial.mul_coeff_zero, ih 0]; simp
    | succ i =>
      have hmul :
          ((∏ a ∈ Finset.range n, (1 + Polynomial.C (q ^ a * s) * Polynomial.X)) *
            (1 + Polynomial.C (q ^ n * s) * Polynomial.X)).coeff (i + 1) =
          (∏ a ∈ Finset.range n, (1 + Polynomial.C (q ^ a * s) * Polynomial.X)).coeff (i + 1) +
            (q ^ n * s) * (∏ a ∈ Finset.range n, (1 + Polynomial.C (q ^ a * s) * Polynomial.X)).coeff i := by
        rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc,
            mul_comm _ (Polynomial.C (q ^ n * s)), mul_assoc,
            Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      rw [hmul, ih (i + 1), ih i, qBin_pascal_right n i hq]
      by_cases hin : i ≤ n
      · have hchoose : Nat.choose (i + 1) 2 = Nat.choose i 2 + i := by
          simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hpow : q ^ n * q ^ Nat.choose i 2 = q ^ Nat.choose (i + 1) 2 * q ^ (n - i) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [pow_succ]
        have : q ^ n * s * (s ^ i * q ^ Nat.choose i 2 * qBin n i q) =
            (s ^ i * s) * (q ^ n * q ^ Nat.choose i 2) * qBin n i q := by ring
        rw [this, hpow]
        ring
      · rw [qBin_of_gt (by omega), qBin_of_gt (by omega)]
        ring

/-! ### 3. Exact `D_n(q)` Parameters (Table 1 & Table 2, `p = q, e = -1`) & 2-Term Weight Recurrence -/

/-- Cardinality `|X^{(n)}| = (-1; q)_n = ∏_{j=0}^{n-1} (1 + q^j)` (with `|X^{(0)}| = 1`). -/
def cardX (n : ℕ) (q : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + q ^ j)

/-- Valency `v_i = q^{\binom{i}{2}} [n; i]_q`. -/
def valency (n i : ℕ) (q : ℝ) : ℝ :=
  q ^ (Nat.choose i 2) * qBin n i q

/-- Multiplicity `μ_k^{(n)}` from `arXiv:2508.12806v2` Table 1 & Table 2 (`p = q, e = -1`; BCN '89 `e_BCN = 0`). -/
def mult (n k : ℕ) (q : ℝ) : ℝ :=
  q ^ ((k : ℤ) * ((k : ℤ) - (n : ℤ))) * qBin n k q * qPoch (-1) q n /
    (qPoch (-(q ^ (-(k : ℤ)))) q (n - k) * qPoch (-(q ^ ((k : ℤ) - (n : ℤ)))) q k)

/-- Normalized spectral weight `w(n, k) = μ_k^{(n)} / |X^{(n)}|`. -/
def w (n k : ℕ) (q : ℝ) : ℝ :=
  mult n k q / cardX n q

@[simp] lemma cardX_zero (q : ℝ) : cardX 0 q = 1 := by simp [cardX]

lemma cardX_eq_qPoch (n : ℕ) (q : ℝ) : cardX n q = qPoch (-1) q n := by
  unfold cardX qPoch
  refine Finset.prod_congr rfl fun j _ => by ring

lemma cardX_pos (n : ℕ) {q : ℝ} (hq : 1 < q) : 0 < cardX n q := by
  rw [cardX_eq_qPoch]
  exact qPoch_neg_pos (by norm_num) (by linarith) n

lemma valency_zero (n : ℕ) (q : ℝ) : valency n 0 q = 1 := by
  simp [valency]

lemma valency_pos {n i : ℕ} {q : ℝ} (hi : i ≤ n) (hq : 1 < q) : 0 < valency n i q := by
  unfold valency
  exact mul_pos (pow_pos (by linarith) _) (qBin_pos hi hq)

lemma w_eq (n k : ℕ) {q : ℝ} (hq : 1 < q) :
    w n k q = q ^ ((k : ℤ) * ((k : ℤ) - (n : ℤ))) * qBin n k q /
      (qPoch (-(q ^ (-(k : ℤ)))) q (n - k) * qPoch (-(q ^ ((k : ℤ) - (n : ℤ)))) q k) := by
  unfold w mult
  rw [← cardX_eq_qPoch]
  have hX : cardX n q ≠ 0 := ne_of_gt (cardX_pos n hq)
  field_simp

theorem mult_symm {n k : ℕ} {q : ℝ} (hk : k ≤ n) (hq : 1 < q) :
    mult n (n - k) q = mult n k q := by
  unfold mult
  have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub hk
  have hexp : ((n - k : ℕ) : ℤ) * (((n - k : ℕ) : ℤ) - (n : ℤ)) =
      (k : ℤ) * ((k : ℤ) - (n : ℤ)) := by rw [hcast]; ring
  rw [hexp, qBin_symm hk hq, Nat.sub_sub_self hk, hcast]
  have h1 : -((n : ℤ) - (k : ℤ)) = (k : ℤ) - (n : ℤ) := by ring
  have h2 : (n : ℤ) - (k : ℤ) - (n : ℤ) = -(k : ℤ) := by ring
  rw [h1, h2, mul_comm (qPoch (-(q ^ ((k : ℤ) - (n : ℤ)))) q k)]

theorem mult_pos {n k : ℕ} {q : ℝ} (hk : k ≤ n) (hq : 1 < q) : 0 < mult n k q := by
  unfold mult
  have hq0 : 0 < q := by linarith
  have hnum : 0 < q ^ ((k : ℤ) * ((k : ℤ) - (n : ℤ))) * qBin n k q * qPoch (-1) q n := by
    exact mul_pos (mul_pos (zpow_pos hq0 _) (qBin_pos hk hq)) (qPoch_neg_pos (by norm_num) hq0 n)
  have hden : 0 < qPoch (-(q ^ (-(k : ℤ)))) q (n - k) * qPoch (-(q ^ ((k : ℤ) - (n : ℤ)))) q k := by
    exact mul_pos
      (qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _)
      (qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _)
  exact div_pos hnum hden

theorem mult_zero_eq_one (n : ℕ) {q : ℝ} (hq : 1 < q) : mult n 0 q = 1 := by
  unfold mult
  simp only [Nat.cast_zero, zero_mul, zpow_zero, one_mul, qBin_zero_right, neg_zero,
    Nat.sub_zero, qPoch_zero, mul_one]
  have hX : qPoch (-1) q n ≠ 0 := ne_of_gt (qPoch_neg_pos (by norm_num) (by linarith) n)
  exact div_self hX

lemma mult_of_gt {n k : ℕ} (h : n < k) (q : ℝ) : mult n k q = 0 := by
  simp [mult, qBin_of_gt h]

lemma w_of_gt {n k : ℕ} (h : n < k) (q : ℝ) : w n k q = 0 := by
  simp [w, mult_of_gt h]

lemma w_zero_eq (n : ℕ) {q : ℝ} (hq : 1 < q) : w n 0 q = 1 / cardX n q := by
  rw [w, mult_zero_eq_one n hq]

lemma w_symm {n k : ℕ} {q : ℝ} (hk : k ≤ n) (hq : 1 < q) : w n (n - k) q = w n k q := by
  rw [w, w, mult_symm hk hq]

/-- Two-term `n`-induction recurrence for normalized spectral weights `w(n, k) = μ_k^{(n)} / |X^{(n)}|`. -/
theorem w_rec (n k : ℕ) {q : ℝ} (hq : 1 < q) :
    w (n + 1) k q =
      (if k ≤ n then (q ^ k / (q ^ k + q ^ (n - k))) * w n k q else 0) +
      (if 1 ≤ k then
        (q ^ (n - (k - 1)) / (q ^ (k - 1) + q ^ (n - (k - 1)))) * w n (k - 1) q else 0) := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left (Nat.zero_le n), ite_eq_right (by omega : ¬(1 ≤ 0)), add_zero,
        Nat.sub_zero, pow_zero, w_zero_eq (n + 1) hq, w_zero_eq n hq]
    have hX : cardX (n + 1) q = cardX n q * (1 + q ^ n) := by
      simp [cardX, Finset.prod_range_succ]
    have hXne : cardX n q ≠ 0 := ne_of_gt (cardX_pos n hq)
    have h1 : (1 : ℝ) + q ^ n ≠ 0 := ne_of_gt (by positivity)
    rw [hX]; field_simp
  · by_cases hkn : k = n + 1
    · subst hkn
      simp only [Nat.not_le.mpr (Nat.lt_succ_self n), ↓reduceIte, zero_add,
        Nat.le_add_left, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      rw [← w_symm le_rfl hq, Nat.sub_self, w_zero_eq (n + 1) hq]
      rw [← w_symm le_rfl hq, Nat.sub_self, w_zero_eq n hq]
      have hX : cardX (n + 1) q = cardX n q * (1 + q ^ n) := by
        simp [cardX, Finset.prod_range_succ]
      have hXne : cardX n q ≠ 0 := ne_of_gt (cardX_pos n hq)
      have h1 : q ^ n + 1 ≠ 0 := ne_of_gt (by positivity)
      rw [hX]; field_simp; ring
    · by_cases hkgt : n + 1 < k
      · rw [w_of_gt hkgt, ite_eq_right (by omega), ite_eq_left (by omega), w_of_gt (by omega)]
        ring
      · have h1k : 1 ≤ k := by omega
        have hkn' : k ≤ n := by omega
        rw [ite_eq_left hkn', ite_eq_left h1k]
        rw [w_eq (n + 1) k hq, w_eq n k hq, w_eq n (k - 1) hq]
        set A1 := qPoch (-(q ^ (-(k : ℤ)))) q (n + 1 - k)
        set B1 := qPoch (-(q ^ ((k : ℤ) - ((n + 1 : ℕ) : ℤ)))) q k
        set A0 := qPoch (-(q ^ (-(k : ℤ)))) q (n - k)
        set B0 := qPoch (-(q ^ ((k : ℤ) - (n : ℤ)))) q k
        set Am := qPoch (-(q ^ (-((k - 1 : ℕ) : ℤ)))) q (n - (k - 1))
        set Bm := qPoch (-(q ^ (((k - 1 : ℕ) : ℤ) - (n : ℤ)))) q (k - 1)
        have hA1_pos : 0 < A1 := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
        have hB1_pos : 0 < B1 := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
        have hA0_pos : 0 < A0 := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
        have hB0_pos : 0 < B0 := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
        have hAm_pos : 0 < Am := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
        have hBm_pos : 0 < Bm := qPoch_neg_pos (neg_nonpos.mpr (le_of_lt (zpow_pos hq0 _))) hq0 _
        have hA_rel1 : A1 = A0 * (1 + q ^ ((n : ℤ) - 2 * (k : ℤ))) := by
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          change qPoch (-(q ^ (-(k : ℤ)))) q (n + 1 - k) = _
          rw [hsub, qPoch_succ]
          congr 1
          have hz : q ^ (-(k : ℤ)) * q ^ (n - k) = q ^ ((n : ℤ) - 2 * (k : ℤ)) := by
            rw [← zpow_natCast q (n - k), ← zpow_add₀ hqne, Nat.cast_sub hkn']
            congr 1; ring
          linarith
        have hB_rel1 : (1 + q ^ ((k : ℤ) - (n : ℤ) - 1)) * B0 =
            B1 * (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 1)) := by
          have h1 := qPoch_succ' (-(q ^ ((k : ℤ) - ((n + 1 : ℕ) : ℤ)))) q k
          have h2 := qPoch_succ (-(q ^ ((k : ℤ) - ((n + 1 : ℕ) : ℤ)))) q k
          have hshift : -(q ^ ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * q = -(q ^ ((k : ℤ) - (n : ℤ))) := by
            rw [neg_mul]; congr 1
            rw [← zpow_add_one₀ hqne]; congr 1; push_cast; ring
          have hend : -(q ^ ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * q ^ k =
              -(q ^ (2 * (k : ℤ) - (n : ℤ) - 1)) := by
            rw [neg_mul]; congr 1
            rw [← zpow_natCast q k, ← zpow_add₀ hqne]; congr 1; push_cast; ring
          have hst : (k : ℤ) - ((n + 1 : ℕ) : ℤ) = (k : ℤ) - (n : ℤ) - 1 := by push_cast; ring
          rw [hshift] at h1
          rw [hend] at h2
          have h12 : (1 - -(q ^ ((k : ℤ) - ((n + 1 : ℕ) : ℤ)))) * B0 =
              B1 * (1 - -(q ^ (2 * (k : ℤ) - (n : ℤ) - 1))) := h1.symm.trans h2
          rw [hst] at h12
          linarith
        have hA_rel2 : (1 + q ^ (-(k : ℤ))) * Am =
            A1 * (1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)) := by
          have hsub : n + 1 - k = n - (k - 1) := by omega
          have h1 := qPoch_succ' (-(q ^ (-(k : ℤ)))) q (n - (k - 1))
          have h2 := qPoch_succ (-(q ^ (-(k : ℤ)))) q (n - (k - 1))
          have hshift : -(q ^ (-(k : ℤ))) * q = -(q ^ (-((k - 1 : ℕ) : ℤ))) := by
            rw [neg_mul]; congr 1
            rw [← zpow_add_one₀ hqne, Nat.cast_sub h1k]; congr 1; push_cast; ring
          have hend : -(q ^ (-(k : ℤ))) * q ^ (n - (k - 1)) =
              -(q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)) := by
            rw [neg_mul]; congr 1
            rw [← zpow_natCast q (n - (k - 1)), ← zpow_add₀ hqne,
                Nat.cast_sub (by omega : k - 1 ≤ n), Nat.cast_sub h1k]
            congr 1; push_cast; ring
          rw [hshift] at h1
          rw [hend] at h2
          have hA1' : A1 = qPoch (-(q ^ (-(k : ℤ)))) q (n - (k - 1)) := by
            dsimp only [A1]; rw [hsub]
          rw [← hA1'] at h2
          have : (1 - -(q ^ (-(k : ℤ)))) * Am =
              A1 * (1 - -(q ^ ((n : ℤ) - 2 * (k : ℤ) + 1))) := h1.symm.trans h2
          linarith
        have hB_rel2 : B1 = Bm * (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 2)) := by
          have hks : k = (k - 1) + 1 := by omega
          have hexp : (k : ℤ) - ((n + 1 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (n : ℤ) := by
            rw [Nat.cast_sub h1k]; push_cast; ring
          have hB1' : B1 = qPoch (-(q ^ (((k - 1 : ℕ) : ℤ) - (n : ℤ)))) q ((k - 1) + 1) := by
            dsimp only [B1]; rw [hexp, ← hks]
          rw [hB1', qPoch_succ]
          congr 1
          have hz : q ^ (((k - 1 : ℕ) : ℤ) - (n : ℤ)) * q ^ (k - 1) =
              q ^ (2 * (k : ℤ) - (n : ℤ) - 2) := by
            rw [← zpow_natCast q (k - 1), ← zpow_add₀ hqne, Nat.cast_sub h1k]
            congr 1; push_cast; ring
          linarith
        have hqb1 : qBin n k q = qBin (n + 1) k q * (1 - q ^ (n + 1 - k)) / (1 - q ^ (n + 1)) := by
          rw [qBin_eq_qPoch_div hkn' hq, qBin_eq_qPoch_div (by omega) hq]
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [qPoch_succ q q n, hsub, qPoch_succ q q (n - k)]
          have hp1 : qPoch q q k ≠ 0 := qPoch_self_ne_zero hq k
          have hp2 : qPoch q q (n - k) ≠ 0 := qPoch_self_ne_zero hq (n - k)
          have hp3 : (1 : ℝ) - q ^ (n + 1) ≠ 0 := by
            have := one_lt_pow₀ hq (by omega : n + 1 ≠ 0); linarith
          have hp4 : (1 : ℝ) - q * q ^ n = 1 - q ^ (n + 1) := by rw [pow_succ']
          have hp5 : (1 : ℝ) - q * q ^ (n - k) = 1 - q ^ (n - k + 1) := by rw [pow_succ']
          rw [hp4, hp5]
          have hp6 : (1 : ℝ) - q ^ (n - k + 1) ≠ 0 := by
            have := one_lt_pow₀ hq (by omega : n - k + 1 ≠ 0); linarith
          field_simp
        have hqb2 : qBin n (k - 1) q = qBin (n + 1) k q * (1 - q ^ k) / (1 - q ^ (n + 1)) := by
          rw [qBin_eq_qPoch_div (by omega) hq, qBin_eq_qPoch_div (by omega) hq]
          have hsub : n + 1 - k = n - (k - 1) := by omega
          have hks : k = (k - 1) + 1 := by omega
          have hkpoch : qPoch q q k = qPoch q q (k - 1) * (1 - q ^ k) := by
            nth_rw 1 [hks]
            rw [qPoch_succ, ← pow_succ', ← hks]
          rw [qPoch_succ q q n, hsub, hkpoch]
          have hp1 : qPoch q q (k - 1) ≠ 0 := qPoch_self_ne_zero hq (k - 1)
          have hp2 : qPoch q q (n - (k - 1)) ≠ 0 := qPoch_self_ne_zero hq (n - (k - 1))
          have hp3 : (1 : ℝ) - q ^ (n + 1) ≠ 0 := by
            have := one_lt_pow₀ hq (by omega : n + 1 ≠ 0); linarith
          have hp4 : (1 : ℝ) - q * q ^ n = 1 - q ^ (n + 1) := by rw [pow_succ']
          rw [hp4]
          have hp6 : (1 : ℝ) - q ^ k ≠ 0 := by
            have := one_lt_pow₀ hq (by omega : k ≠ 0); linarith
          field_simp
        have he1 : q ^ ((k : ℤ) * ((k : ℤ) - (n : ℤ))) =
            q ^ ((k : ℤ) * ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * q ^ (k : ℤ) := by
          rw [← zpow_add₀ hqne]; congr 1; push_cast; ring
        have he2 : q ^ (((k - 1 : ℕ) : ℤ) * (((k - 1 : ℕ) : ℤ) - (n : ℤ))) =
            q ^ ((k : ℤ) * ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * q ^ ((n : ℤ) - (k : ℤ) + 1) := by
          rw [← zpow_add₀ hqne, Nat.cast_sub h1k]; congr 1; push_cast; ring
        -- Express the two fractions cleanly in zpow
        have hf1 : q ^ k / (q ^ k + q ^ (n - k)) = 1 / (1 + q ^ ((n : ℤ) - 2 * (k : ℤ))) := by
          have hz : q ^ (n - k) = q ^ k * q ^ ((n : ℤ) - 2 * (k : ℤ)) := by
            rw [← zpow_natCast q (n - k), ← zpow_natCast q k, ← zpow_add₀ hqne, Nat.cast_sub hkn']
            congr 1; ring
          have hp : 0 < q ^ k := pow_pos hq0 k
          have hden1 : q ^ k + q ^ (n - k) ≠ 0 := ne_of_gt (by positivity)
          have hden2 : 1 + q ^ ((n : ℤ) - 2 * (k : ℤ)) ≠ 0 := ne_of_gt (by positivity)
          rw [hz]; field_simp
        have hf2 : q ^ (n - (k - 1)) / (q ^ (k - 1) + q ^ (n - (k - 1))) =
            1 / (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 2)) := by
          have hz : q ^ (k - 1) = q ^ (n - (k - 1)) * q ^ (2 * (k : ℤ) - (n : ℤ) - 2) := by
            rw [← zpow_natCast q (k - 1), ← zpow_natCast q (n - (k - 1)), ← zpow_add₀ hqne,
                Nat.cast_sub (by omega : k - 1 ≤ n), Nat.cast_sub h1k]
            congr 1; push_cast; ring
          have hp : 0 < q ^ (n - (k - 1)) := pow_pos hq0 _
          have hden1 : q ^ (k - 1) + q ^ (n - (k - 1)) ≠ 0 := ne_of_gt (by positivity)
          have hden2 : 1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 2) ≠ 0 := ne_of_gt (by positivity)
          rw [hz]; field_simp; ring
        -- Key algebraic ratios for the two summands
        have hr1 : q ^ (k : ℤ) * (1 + q ^ ((k : ℤ) - (n : ℤ) - 1)) /
            (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 1)) =
            (1 + q ^ (n + 1 - k)) / (1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)) := by
          have hden1 : 1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 1) ≠ 0 := ne_of_gt (by positivity)
          have hden2 : 1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) ≠ 0 := ne_of_gt (by positivity)
          rw [div_eq_div_iff hden1 hden2]
          have h1 : q ^ (k : ℤ) * q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) = q ^ (n + 1 - k) := by
            rw [← zpow_add₀ hqne, ← zpow_natCast q (n + 1 - k), Nat.cast_sub (by omega)]
            congr 1; push_cast; ring
          have h2 : q ^ (k : ℤ) * q ^ ((k : ℤ) - (n : ℤ) - 1) = q ^ (2 * (k : ℤ) - (n : ℤ) - 1) := by
            rw [← zpow_add₀ hqne]; congr 1; ring
          have h3 : q ^ (n + 1 - k) * q ^ (2 * (k : ℤ) - (n : ℤ) - 1) = q ^ (k : ℤ) := by
            rw [← zpow_natCast q (n + 1 - k), ← zpow_add₀ hqne, Nat.cast_sub (by omega)]
            congr 1; push_cast; ring
          have h4 : q ^ ((k : ℤ) - (n : ℤ) - 1) * q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) =
              q ^ (-(k : ℤ)) := by
            rw [← zpow_add₀ hqne]; congr 1; ring
          have h5 : q ^ (k : ℤ) * q ^ (-(k : ℤ)) = 1 := by
            rw [← zpow_add₀ hqne, add_neg_cancel, zpow_zero]
          linear_combination h1 + h2 - h3 + q ^ (k : ℤ) * h4 + h5
        have hr2 : q ^ ((n : ℤ) - (k : ℤ) + 1) * (1 + q ^ (-(k : ℤ))) =
            q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) * (1 + q ^ k) := by
          have h1 : q ^ ((n : ℤ) - (k : ℤ) + 1) * q ^ (-(k : ℤ)) =
              q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) := by
            rw [← zpow_add₀ hqne]; congr 1; ring
          have h2 : q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) * q ^ k =
              q ^ ((n : ℤ) - (k : ℤ) + 1) := by
            rw [← zpow_natCast q k, ← zpow_add₀ hqne]; congr 1; ring
          linear_combination h1 - h2
        -- Final combination
        have hsum_num :
            (1 - q ^ (n + 1 - k)) * (1 + q ^ (n + 1 - k)) +
            q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) * (1 - q ^ k) * (1 + q ^ k) =
            (1 - q ^ (n + 1)) * (1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)) := by
          have ha : q ^ (n + 1 - k) * q ^ (n + 1 - k) =
              q ^ (n + 1) * q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) := by
            rw [← pow_add, ← zpow_natCast q (n + 1 - k + (n + 1 - k)),
                ← zpow_natCast q (n + 1), ← zpow_add₀ hqne]
            congr 1; omega
          have hb : q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) * (q ^ k * q ^ k) = q ^ (n + 1) := by
            rw [← pow_add, ← zpow_natCast q (k + k), ← zpow_add₀ hqne, ← zpow_natCast q (n + 1)]
            congr 1; push_cast; ring
          linear_combination -ha - hb
        -- Put everything together
        have hden_1mq : (1 : ℝ) - q ^ (n + 1) ≠ 0 := by
          have := one_lt_pow₀ hq (by omega : n + 1 ≠ 0); linarith
        have hden_s : 1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) ≠ 0 := ne_of_gt (by positivity)
        have hden_t1 : 1 + q ^ ((n : ℤ) - 2 * (k : ℤ)) ≠ 0 := ne_of_gt (by positivity)
        have hden_t2 : 1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 2) ≠ 0 := ne_of_gt (by positivity)
        have hden_b1 : 1 + q ^ ((k : ℤ) - (n : ℤ) - 1) ≠ 0 := ne_of_gt (by positivity)
        have hden_b2 : 1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 1) ≠ 0 := ne_of_gt (by positivity)
        have hden_a2 : 1 + q ^ (-(k : ℤ)) ≠ 0 := ne_of_gt (by positivity)
        have hA0_eq : A0 = A1 / (1 + q ^ ((n : ℤ) - 2 * (k : ℤ))) := by
          rw [hA_rel1]; field_simp
        have hB0_eq : B0 = B1 * (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 1)) /
            (1 + q ^ ((k : ℤ) - (n : ℤ) - 1)) := by
          rw [eq_div_iff hden_b1, mul_comm]; exact hB_rel1
        have hAm_eq : Am = A1 * (1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)) /
            (1 + q ^ (-(k : ℤ))) := by
          rw [eq_div_iff hden_a2, mul_comm]; exact hA_rel2
        have hBm_eq : Bm = B1 / (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 2)) := by
          rw [hB_rel2]; field_simp
        rw [hf1, hf2, he1, he2, hqb1, hqb2, hA0_eq, hB0_eq, hAm_eq, hBm_eq]
        have hterm1 :
            1 / (1 + q ^ ((n : ℤ) - 2 * (k : ℤ))) *
              (q ^ ((k : ℤ) * ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * q ^ (k : ℤ) *
                (qBin (n + 1) k q * (1 - q ^ (n + 1 - k)) / (1 - q ^ (n + 1))) /
                (A1 / (1 + q ^ ((n : ℤ) - 2 * (k : ℤ))) *
                  (B1 * (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 1)) /
                    (1 + q ^ ((k : ℤ) - (n : ℤ) - 1))))) =
            (q ^ ((k : ℤ) * ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * qBin (n + 1) k q / (A1 * B1)) *
              (((1 - q ^ (n + 1 - k)) * (1 + q ^ (n + 1 - k))) /
                ((1 - q ^ (n + 1)) * (1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)))) := by
          have hA1ne : A1 ≠ 0 := ne_of_gt hA1_pos
          have hB1ne : B1 ≠ 0 := ne_of_gt hB1_pos
          calc _ = (q ^ ((k : ℤ) * ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * qBin (n + 1) k q / (A1 * B1)) *
                ((1 - q ^ (n + 1 - k)) / (1 - q ^ (n + 1))) *
                (q ^ (k : ℤ) * (1 + q ^ ((k : ℤ) - (n : ℤ) - 1)) /
                  (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 1))) := by
                field_simp
            _ = _ := by rw [hr1]; field_simp
        have hterm2 :
            1 / (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 2)) *
              (q ^ ((k : ℤ) * ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * q ^ ((n : ℤ) - (k : ℤ) + 1) *
                (qBin (n + 1) k q * (1 - q ^ k) / (1 - q ^ (n + 1))) /
                (A1 * (1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)) / (1 + q ^ (-(k : ℤ))) *
                  (B1 / (1 + q ^ (2 * (k : ℤ) - (n : ℤ) - 2))))) =
            (q ^ ((k : ℤ) * ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * qBin (n + 1) k q / (A1 * B1)) *
              ((q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) * (1 - q ^ k) * (1 + q ^ k)) /
                ((1 - q ^ (n + 1)) * (1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)))) := by
          have hA1ne : A1 ≠ 0 := ne_of_gt hA1_pos
          have hB1ne : B1 ≠ 0 := ne_of_gt hB1_pos
          calc _ = (q ^ ((k : ℤ) * ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) * qBin (n + 1) k q / (A1 * B1)) *
                ((1 - q ^ k) / ((1 - q ^ (n + 1)) * (1 + q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)))) *
                (q ^ ((n : ℤ) - (k : ℤ) + 1) * (1 + q ^ (-(k : ℤ)))) := by
                field_simp
            _ = _ := by rw [hr2]; field_simp
        rw [hterm1, hterm2, ← mul_add, ← add_div, hsum_num,
            div_self (mul_ne_zero hden_1mq hden_s), mul_one]

/-! ### 4. Eigenmatrix Generating Function, Eq. (35) Binding & Bipartite Symmetry -/

/-- Generating polynomial `G_k^{(n)}(t) = ∏_{a<k}(1 - q^a t) ∏_{c<n-k}(1 + q^c t)`. -/
noncomputable def genPoly (n k : ℕ) (q : ℝ) : Polynomial ℝ :=
  (∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X)) *
  (∏ c ∈ Finset.range (n - k), (1 + Polynomial.C (q ^ c) * Polynomial.X))

/-- First eigenmatrix entry `P_i(k) = [t^i] G_k^{(n)}(t)`. -/
noncomputable def P_mat (n i k : ℕ) (q : ℝ) : ℝ :=
  (genPoly n k q).coeff i

/-- Normalized second eigenmatrix entry `Q_k^{\mathrm{norm}}(i) = P_i(k) / v_i`. -/
noncomputable def Q_norm (n k i : ℕ) (q : ℝ) : ℝ :=
  P_mat n i k q / valency n i q

/-- Second eigenmatrix entry `Q_k(i) = μ_k P_i(k) / v_i`. -/
noncomputable def Q_mat (n k i : ℕ) (q : ℝ) : ℝ :=
  mult n k q * Q_norm n k i q

private lemma two_mul_choose_two_int (m : ℕ) :
    (2 : ℤ) * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hnat : 2 * Nat.choose (m + 1) 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hint : ((2 * Nat.choose (m + 1) 2 : ℕ) : ℤ) = (((m + 1) * m : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast at hint ⊢
    linarith

/-- Exact binding to `arXiv:2508.12806v2` Eq. (35) (with `if l ≤ k` encoding the standard
    convention `[n-i; k-l]_q = 0` for `l > k`). -/
theorem P_mat_eq_paper_eq35 {n i k : ℕ} {q : ℝ} (hi : i ≤ n) (hk : k ≤ n) (hq : 1 < q) :
    P_mat n i k q =
      (valency n i q / qBin n k q) *
        ∑ l ∈ Finset.range (i + 1),
          if l ≤ k then
            (-1 : ℝ) ^ l * qBin (n - i) (k - l) q * qBin i l q *
              q ^ ((l : ℤ) * ((l : ℤ) - (i : ℤ)))
          else 0 := by
  unfold P_mat genPoly
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  have hli : l ≤ i := by omega
  rw [coeff_prod_one_sub_X k l hq, coeff_prod_one_add_X (n - k) (i - l) hq]
  by_cases hlk : l ≤ k
  · rw [ite_eq_left hlk]
    by_cases hil : i - l ≤ n - k
    · have hkl : k - l ≤ n - i := by omega
      unfold valency
      rw [qBin_eq_qPoch_div hlk hq, qBin_eq_qPoch_div hil hq,
          qBin_eq_qPoch_div hi hq, qBin_eq_qPoch_div hk hq,
          qBin_eq_qPoch_div hkl hq, qBin_eq_qPoch_div hli hq]
      have hsub : n - k - (i - l) = n - i - (k - l) := by omega
      rw [hsub]
      have hqne : q ≠ 0 := by linarith
      have hexp : q ^ Nat.choose l 2 * q ^ Nat.choose (i - l) 2 =
          q ^ Nat.choose i 2 * q ^ ((l : ℤ) * ((l : ℤ) - (i : ℤ))) := by
        rw [← pow_add, ← zpow_natCast q (Nat.choose l 2 + Nat.choose (i - l) 2),
            ← zpow_natCast q (Nat.choose i 2), ← zpow_add₀ hqne]
        congr 1
        have h2a := two_mul_choose_two_int l
        have h2b := two_mul_choose_two_int (i - l)
        rw [Nat.cast_sub hli] at h2b
        have h2c := two_mul_choose_two_int i
        have h2eq : (2 : ℤ) * (((Nat.choose l 2 + Nat.choose (i - l) 2 : ℕ) : ℤ)) =
            (2 : ℤ) * ((Nat.choose i 2 : ℤ) + (l : ℤ) * ((l : ℤ) - (i : ℤ))) := by
          push_cast; linear_combination h2a + h2b - h2c
        omega
      have hp1 := qPoch_self_ne_zero hq n
      have hp2 := qPoch_self_ne_zero hq i
      have hp3 := qPoch_self_ne_zero hq (n - i)
      have hp4 := qPoch_self_ne_zero hq k
      have hp5 := qPoch_self_ne_zero hq (n - k)
      have hp6 := qPoch_self_ne_zero hq l
      have hp7 := qPoch_self_ne_zero hq (k - l)
      have hp8 := qPoch_self_ne_zero hq (i - l)
      have hp9 := qPoch_self_ne_zero hq (n - i - (k - l))
      calc (-1 : ℝ) ^ l * q ^ Nat.choose l 2 *
              (qPoch q q k / (qPoch q q l * qPoch q q (k - l))) *
              (q ^ Nat.choose (i - l) 2 *
                (qPoch q q (n - k) / (qPoch q q (i - l) * qPoch q q (n - i - (k - l)))))
          = (-1 : ℝ) ^ l * (q ^ Nat.choose l 2 * q ^ Nat.choose (i - l) 2) *
              (qPoch q q k * qPoch q q (n - k)) /
              (qPoch q q l * qPoch q q (k - l) * qPoch q q (i - l) * qPoch q q (n - i - (k - l))) := by
              ring
        _ = (-1 : ℝ) ^ l * (q ^ Nat.choose i 2 * q ^ ((l : ℤ) * ((l : ℤ) - (i : ℤ)))) *
              (qPoch q q k * qPoch q q (n - k)) /
              (qPoch q q l * qPoch q q (k - l) * qPoch q q (i - l) * qPoch q q (n - i - (k - l))) := by
              rw [hexp]
        _ = _ := by field_simp
    · rw [qBin_of_gt (by omega : n - k < i - l), qBin_of_gt (by omega : n - i < k - l)]
      ring
  · rw [ite_eq_right hlk, qBin_of_gt (by omega : k < l)]
    ring

@[simp] theorem P_mat_zero_k (n k : ℕ) (q : ℝ) : P_mat n 0 k q = 1 := by
  unfold P_mat genPoly
  rw [Polynomial.mul_coeff_zero]
  have h1 : (∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X)).coeff 0 = 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero, ih]; simp
  have h2 : (∏ c ∈ Finset.range (n - k), (1 + Polynomial.C (q ^ c) * Polynomial.X)).coeff 0 = 1 := by
    induction (n - k) with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero, ih]; simp
  rw [h1, h2, mul_one]

theorem P_mat_i_zero (n i : ℕ) {q : ℝ} (hq : 1 < q) : P_mat n i 0 q = valency n i q := by
  unfold P_mat genPoly valency
  rw [Nat.sub_zero, Finset.range_zero, Finset.prod_empty, one_mul]
  exact coeff_prod_one_add_X n i hq

theorem Q_mat_zero_i {n i : ℕ} {q : ℝ} (hi : i ≤ n) (hq : 1 < q) : Q_mat n 0 i q = 1 := by
  unfold Q_mat Q_norm
  rw [mult_zero_eq_one n hq, P_mat_i_zero n i hq, one_mul,
      div_self (ne_of_gt (valency_pos hi hq))]

theorem Q_mat_k_zero (n k : ℕ) (q : ℝ) : Q_mat n k 0 q = mult n k q := by
  unfold Q_mat Q_norm
  rw [P_mat_zero_k, valency_zero, div_one, mul_one]

theorem Q_norm_n {n k : ℕ} {q : ℝ} (hk : k ≤ n) (hq : 1 < q) :
    Q_norm n k n q = (-1 : ℝ) ^ k * q ^ (-(k : ℤ) * ((n : ℤ) - (k : ℤ))) := by
  unfold Q_norm P_mat genPoly valency
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsingle :
      ∑ l ∈ Finset.range (n + 1),
        (∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X)).coeff l *
        (∏ c ∈ Finset.range (n - k), (1 + Polynomial.C (q ^ c) * Polynomial.X)).coeff (n - l) =
      (∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X)).coeff k *
      (∏ c ∈ Finset.range (n - k), (1 + Polynomial.C (q ^ c) * Polynomial.X)).coeff (n - k) := by
    refine Finset.sum_eq_single k ?_ ?_
    · intro l hl hlk
      rw [Finset.mem_range] at hl
      rw [coeff_prod_one_sub_X k l hq, coeff_prod_one_add_X (n - k) (n - l) hq]
      rcases lt_or_gt_of_ne hlk with hlt | hgt
      · rw [qBin_of_gt (by omega : n - k < n - l)]; ring
      · rw [qBin_of_gt (by omega : k < l)]; ring
    · intro hkmem; exact absurd (Finset.mem_range.mpr (by omega)) hkmem
  rw [hsingle, coeff_prod_one_sub_X k k hq, coeff_prod_one_add_X (n - k) (n - k) hq,
      qBin_self k hq, qBin_self (n - k) hq, qBin_self n hq]
  have hqne : q ≠ 0 := by linarith
  have hexp : q ^ Nat.choose k 2 * q ^ Nat.choose (n - k) 2 / q ^ Nat.choose n 2 =
      q ^ (-(k : ℤ) * ((n : ℤ) - (k : ℤ))) := by
    rw [← pow_add, ← zpow_natCast q (Nat.choose k 2 + Nat.choose (n - k) 2),
        ← zpow_natCast q (Nat.choose n 2), ← zpow_sub₀ hqne]
    congr 1
    have h2k := two_mul_choose_two_int k
    have h2n := two_mul_choose_two_int n
    have h2nk := two_mul_choose_two_int (n - k)
    rw [Nat.cast_sub hk] at h2nk
    have h2eq : (2 : ℤ) * (((Nat.choose k 2 + Nat.choose (n - k) 2 : ℕ) : ℤ) - (Nat.choose n 2 : ℤ)) =
        (2 : ℤ) * (-(k : ℤ) * ((n : ℤ) - (k : ℤ))) := by
      push_cast; linear_combination h2k + h2nk - h2n
    omega
  calc (-1 : ℝ) ^ k * q ^ Nat.choose k 2 * 1 * (q ^ Nat.choose (n - k) 2 * 1) /
          (q ^ Nat.choose n 2 * 1)
      = (-1 : ℝ) ^ k * (q ^ Nat.choose k 2 * q ^ Nat.choose (n - k) 2 / q ^ Nat.choose n 2) := by
        ring
    _ = (-1 : ℝ) ^ k * q ^ (-(k : ℤ) * ((n : ℤ) - (k : ℤ))) := by rw [hexp]

theorem P_mat_symm {n i k : ℕ} {q : ℝ} (hk : k ≤ n) (hq : 1 < q) :
    P_mat n i (n - k) q = (-1 : ℝ) ^ i * P_mat n i k q := by
  unfold P_mat genPoly
  rw [Nat.sub_sub_self hk]
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_bij (fun l _ => i - l) ?_ ?_ ?_ ?_
  · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
  · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_range] at hl₁ hl₂; omega
  · intro l hl; rw [Finset.mem_range] at hl
    exact ⟨i - l, Finset.mem_range.mpr (by omega), by omega⟩
  · intro l hl
    rw [Finset.mem_range] at hl
    have hli : l ≤ i := by omega
    rw [Nat.sub_sub_self hli,
        coeff_prod_one_sub_X (n - k) l hq, coeff_prod_one_add_X k (i - l) hq,
        coeff_prod_one_sub_X k (i - l) hq, coeff_prod_one_add_X (n - k) l hq]
    have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i - l) = (-1 : ℝ) ^ l := by
      rw [← pow_add]
      have : i + (i - l) = 2 * (i - l) + l := by omega
      rw [this, pow_add, pow_mul]; norm_num
    calc (-1 : ℝ) ^ l * q ^ Nat.choose l 2 * qBin (n - k) l q *
            (q ^ Nat.choose (i - l) 2 * qBin k (i - l) q)
        = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (i - l)) * q ^ Nat.choose l 2 * qBin (n - k) l q *
            (q ^ Nat.choose (i - l) 2 * qBin k (i - l) q) := by rw [hsign]
      _ = _ := by ring

theorem Q_norm_symm {n k i : ℕ} {q : ℝ} (hk : k ≤ n) (hq : 1 < q) :
    Q_norm n (n - k) i q = (-1 : ℝ) ^ i * Q_norm n k i q := by
  unfold Q_norm
  rw [P_mat_symm hk hq, mul_div_assoc]

theorem Q_mat_symm {n k i : ℕ} {q : ℝ} (hk : k ≤ n) (hq : 1 < q) :
    Q_mat n (n - k) i q = (-1 : ℝ) ^ i * Q_mat n k i q := by
  unfold Q_mat
  rw [mult_symm hk hq, Q_norm_symm hk hq]; ring

/-! ### 5. Eigenmatrix Orthogonality (`n`-Induction) -/

theorem genPoly_orthogonality (n : ℕ) (q s : ℝ) (hq : 1 < q) :
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (w n k q * (genPoly n k q).eval s) * genPoly n k q =
    ∏ a ∈ Finset.range n, (1 + Polynomial.C (q ^ a * s) * Polynomial.X) := by
  induction n with
  | zero =>
    simp [genPoly, w, mult, cardX]
  | succ n ih =>
    have hq0 : 0 < q := by linarith
    -- Split via `w_rec`
    have hsplit :
        ∑ k ∈ Finset.range (n + 2),
          Polynomial.C (w (n + 1) k q * (genPoly (n + 1) k q).eval s) * genPoly (n + 1) k q =
        (∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((q ^ k / (q ^ k + q ^ (n - k))) * w n k q *
            (genPoly (n + 1) k q).eval s) * genPoly (n + 1) k q) +
        (∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((q ^ (n - k) / (q ^ k + q ^ (n - k))) * w n k q *
            (genPoly (n + 1) (k + 1) q).eval s) * genPoly (n + 1) (k + 1) q) := by
      have hrw : ∀ k ∈ Finset.range (n + 2),
          Polynomial.C (w (n + 1) k q * (genPoly (n + 1) k q).eval s) * genPoly (n + 1) k q =
          (if k ≤ n then Polynomial.C ((q ^ k / (q ^ k + q ^ (n - k))) * w n k q *
            (genPoly (n + 1) k q).eval s) * genPoly (n + 1) k q else 0) +
          (if 1 ≤ k then Polynomial.C ((q ^ (n - (k - 1)) / (q ^ (k - 1) + q ^ (n - (k - 1)))) *
            w n (k - 1) q * (genPoly (n + 1) k q).eval s) * genPoly (n + 1) k q else 0) := by
        intro k _
        rw [w_rec n k hq]
        split_ifs <;> simp [add_mul, map_add, map_mul]
      rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ite_eq_left hkn]
      · rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ite_eq_left (by omega), Nat.add_sub_cancel]
    rw [hsplit, ← Finset.sum_add_distrib, Finset.prod_range_succ, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hG1 : genPoly (n + 1) k q = genPoly n k q * (1 + Polynomial.C (q ^ (n - k)) * Polynomial.X) := by
      unfold genPoly
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, Finset.prod_range_succ]; ring
    have hG2 : genPoly (n + 1) (k + 1) q = genPoly n k q * (1 - Polynomial.C (q ^ k) * Polynomial.X) := by
      unfold genPoly
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, Finset.prod_range_succ]; ring
    have he1 : (genPoly (n + 1) k q).eval s = (genPoly n k q).eval s * (1 + q ^ (n - k) * s) := by
      rw [hG1, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have he2 : (genPoly (n + 1) (k + 1) q).eval s = (genPoly n k q).eval s * (1 - q ^ k * s) := by
      rw [hG2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [he1, he2, hG1, hG2]
    have hkey :
        Polynomial.C (q ^ k / (q ^ k + q ^ (n - k)) * (1 + q ^ (n - k) * s)) *
          (1 + Polynomial.C (q ^ (n - k)) * Polynomial.X) +
        Polynomial.C (q ^ (n - k) / (q ^ k + q ^ (n - k)) * (1 - q ^ k * s)) *
          (1 - Polynomial.C (q ^ k) * Polynomial.X) =
        1 + Polynomial.C (q ^ n * s) * Polynomial.X := by
      have hden : q ^ k + q ^ (n - k) ≠ 0 := ne_of_gt (by positivity)
      have hpow : q ^ k * q ^ (n - k) = q ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      have hconst :
          q ^ k / (q ^ k + q ^ (n - k)) * (1 + q ^ (n - k) * s) +
          q ^ (n - k) / (q ^ k + q ^ (n - k)) * (1 - q ^ k * s) = 1 := by
        field_simp; ring
      have hlin :
          q ^ k / (q ^ k + q ^ (n - k)) * (1 + q ^ (n - k) * s) * q ^ (n - k) -
          q ^ (n - k) / (q ^ k + q ^ (n - k)) * (1 - q ^ k * s) * q ^ k = q ^ n * s := by
        field_simp
        linear_combination (q ^ k + q ^ (n - k)) * s * hpow
      calc Polynomial.C (q ^ k / (q ^ k + q ^ (n - k)) * (1 + q ^ (n - k) * s)) *
              (1 + Polynomial.C (q ^ (n - k)) * Polynomial.X) +
            Polynomial.C (q ^ (n - k) / (q ^ k + q ^ (n - k)) * (1 - q ^ k * s)) *
              (1 - Polynomial.C (q ^ k) * Polynomial.X)
          = Polynomial.C (q ^ k / (q ^ k + q ^ (n - k)) * (1 + q ^ (n - k) * s) +
              q ^ (n - k) / (q ^ k + q ^ (n - k)) * (1 - q ^ k * s)) +
            Polynomial.C (q ^ k / (q ^ k + q ^ (n - k)) * (1 + q ^ (n - k) * s) * q ^ (n - k) -
              q ^ (n - k) / (q ^ k + q ^ (n - k)) * (1 - q ^ k * s) * q ^ k) * Polynomial.X := by
            simp only [map_add, map_sub, map_mul]; ring
        _ = 1 + Polynomial.C (q ^ n * s) * Polynomial.X := by
            rw [hconst, hlin, map_one]
    calc Polynomial.C (q ^ k / (q ^ k + q ^ (n - k)) * w n k q *
            ((genPoly n k q).eval s * (1 + q ^ (n - k) * s))) *
            (genPoly n k q * (1 + Polynomial.C (q ^ (n - k)) * Polynomial.X)) +
          Polynomial.C (q ^ (n - k) / (q ^ k + q ^ (n - k)) * w n k q *
            ((genPoly n k q).eval s * (1 - q ^ k * s))) *
            (genPoly n k q * (1 - Polynomial.C (q ^ k) * Polynomial.X))
        = Polynomial.C (w n k q * (genPoly n k q).eval s) * genPoly n k q *
            (Polynomial.C (q ^ k / (q ^ k + q ^ (n - k)) * (1 + q ^ (n - k) * s)) *
              (1 + Polynomial.C (q ^ (n - k)) * Polynomial.X) +
            Polynomial.C (q ^ (n - k) / (q ^ k + q ^ (n - k)) * (1 - q ^ k * s)) *
              (1 - Polynomial.C (q ^ k) * Polynomial.X)) := by
            simp only [map_mul]; ring
      _ = _ := by rw [hkey]

private lemma coeff_finset_sum' {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℝ) (d : ℕ) :
    (∑ k ∈ S, f k).coeff d = ∑ k ∈ S, (f k).coeff d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

theorem weighted_P_orthogonality {n i j : ℕ} {q : ℝ} (hq : 1 < q) :
    ∑ k ∈ Finset.range (n + 1), w n k q * P_mat n i k q * P_mat n j k q =
      if i = j then valency n j q else 0 := by
  have hpoly :
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (w n k q * P_mat n j k q) * genPoly n k q =
      Polynomial.C (valency n j q) * Polynomial.X ^ j := by
    refine Polynomial.funext fun s => ?_
    have hc := congr_arg (fun p => p.coeff j) (genPoly_orthogonality n q s hq)
    rw [coeff_finset_sum', coeff_prod_one_add_mul_X n j s hq] at hc
    have heval_sum :
        (∑ k ∈ Finset.range (n + 1), Polynomial.C (w n k q * P_mat n j k q) * genPoly n k q).eval s =
        ∑ k ∈ Finset.range (n + 1),
          (Polynomial.C (w n k q * P_mat n j k q) * genPoly n k q).eval s :=
      map_sum (Polynomial.evalRingHom s) _ _
    rw [heval_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc ∑ k ∈ Finset.range (n + 1),
            (Polynomial.C (w n k q * P_mat n j k q) * genPoly n k q).eval s
        = ∑ k ∈ Finset.range (n + 1),
            (Polynomial.C (w n k q * (genPoly n k q).eval s) * genPoly n k q).coeff j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coeff_C_mul]
            unfold P_mat; ring
      _ = s ^ j * q ^ Nat.choose j 2 * qBin n j q := hc
      _ = valency n j q * s ^ j := by unfold valency; ring
  have hcoeff := congr_arg (fun p => p.coeff i) hpoly
  rw [coeff_finset_sum', Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  calc ∑ k ∈ Finset.range (n + 1), w n k q * P_mat n i k q * P_mat n j k q
      = ∑ k ∈ Finset.range (n + 1),
          (Polynomial.C (w n k q * P_mat n j k q) * genPoly n k q).coeff i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.coeff_C_mul]; unfold P_mat; ring
    _ = valency n j q * (if i = j then 1 else 0) := hcoeff
    _ = if i = j then valency n j q else 0 := by split_ifs <;> ring

theorem PQ_orthogonality {n i j : ℕ} {q : ℝ} (hj : j ≤ n) (hq : 1 < q) :
    ∑ k ∈ Finset.range (n + 1), P_mat n i k q * Q_mat n k j q =
      if i = j then cardX n q else 0 := by
  have hv : valency n j q ≠ 0 := ne_of_gt (valency_pos hj hq)
  have hX : cardX n q ≠ 0 := ne_of_gt (cardX_pos n hq)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      P_mat n i k q * Q_mat n k j q =
      (cardX n q / valency n j q) * (w n k q * P_mat n i k q * P_mat n j k q) := by
    intro k _
    unfold Q_mat Q_norm w
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, weighted_P_orthogonality hq]
  split_ifs
  · field_simp
  · ring

theorem QP_orthogonality {n k l : ℕ} {q : ℝ} (hk : k ≤ n) (hl : l ≤ n) (hq : 1 < q) :
    ∑ i ∈ Finset.range (n + 1), Q_mat n k i q * P_mat n i l q =
      if k = l then cardX n q else 0 := by
  have hX : cardX n q ≠ 0 := ne_of_gt (cardX_pos n hq)
  let P_M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => P_mat n i.val j.val q
  let Q_M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => Q_mat n i.val j.val q / cardX n q
  have hPQ : P_M * Q_M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [P_M, Q_M, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun k => P_mat n i.val k q * Q_mat n k j.val q)]
    rw [PQ_orthogonality (Nat.lt_succ_iff.mp j.isLt) hq]
    by_cases hij : i = j
    · subst hij; simp [div_self hX]
    · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, this]
  have hQP : Q_M * P_M = 1 := mul_eq_one_comm.mp hPQ
  have hentry := congr_fun (congr_fun hQP ⟨k, Nat.lt_succ_of_le hk⟩) ⟨l, Nat.lt_succ_of_le hl⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simp only [P_M, Q_M, Matrix.of_apply, div_mul_eq_mul_div, ← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun i => Q_mat n k i q * P_mat n i l q)] at hentry
  rw [div_eq_iff hX] at hentry
  by_cases hkl : k = l
  · subst hkl; simpa using hentry
  · have hne : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ≠ ⟨l, Nat.lt_succ_of_le hl⟩ := by
      intro h; exact hkl (congr_arg Fin.val h)
    simpa [hkl, hne] using hentry

theorem Q_weighted_orthogonality {n i j : ℕ} {q : ℝ} (hi : i ≤ n) (hj : j ≤ n) (hq : 1 < q) :
    ∑ k ∈ Finset.range (n + 1), (1 / mult n k q) * Q_mat n k i q * Q_mat n k j q =
      if i = j then cardX n q / valency n i q else 0 := by
  have hvi : valency n i q ≠ 0 := ne_of_gt (valency_pos hi hq)
  have hvj : valency n j q ≠ 0 := ne_of_gt (valency_pos hj hq)
  have hX : cardX n q ≠ 0 := ne_of_gt (cardX_pos n hq)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (1 / mult n k q) * Q_mat n k i q * Q_mat n k j q =
      (cardX n q / (valency n i q * valency n j q)) * (w n k q * P_mat n i k q * P_mat n j k q) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hm : mult n k q ≠ 0 := ne_of_gt (mult_pos hkn hq)
    unfold Q_mat Q_norm w
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, weighted_P_orthogonality hq]
  split_ifs with hij
  · subst hij; field_simp
  · ring

/-! ### 6. Lemma 1 (4-Term `P`-Recurrence) -/

theorem lemma1_P_recurrence {n i k : ℕ} (hi1 : 1 ≤ i) (_hin : i ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (q : ℝ) :
    P_mat n i (k - 1) q - P_mat n i k q =
      q ^ (n - k) * P_mat n (i - 1) k q + q ^ (k - 1) * P_mat n (i - 1) (k - 1) q := by
  have hpoly :
      (1 - Polynomial.C (q ^ (k - 1)) * Polynomial.X) * genPoly n (k - 1) q =
      (1 + Polynomial.C (q ^ (n - k)) * Polynomial.X) * genPoly n k q := by
    unfold genPoly
    have h1 : (1 - Polynomial.C (q ^ (k - 1)) * Polynomial.X) *
        ∏ a ∈ Finset.range (k - 1), (1 - Polynomial.C (q ^ a) * Polynomial.X) =
        ∏ a ∈ Finset.range k, (1 - Polynomial.C (q ^ a) * Polynomial.X) := by
      have hk : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk, Finset.prod_range_succ]
      ring
    have h2 : ∏ c ∈ Finset.range (n - (k - 1)), (1 + Polynomial.C (q ^ c) * Polynomial.X) =
        (1 + Polynomial.C (q ^ (n - k)) * Polynomial.X) *
        ∏ c ∈ Finset.range (n - k), (1 + Polynomial.C (q ^ c) * Polynomial.X) := by
      have hnk : n - (k - 1) = (n - k) + 1 := by omega
      rw [hnk, Finset.prod_range_succ]; ring
    rw [← mul_assoc, h1, h2]; ring
  have hc := congr_arg (fun p => p.coeff i) hpoly
  have his : i = (i - 1) + 1 := by omega
  have hcoeff_X_mul : ∀ (p : Polynomial ℝ), (Polynomial.X * p).coeff i = p.coeff (i - 1) := by
    intro p
    cases i with
    | zero => omega
    | succ m => simp [Polynomial.coeff_X_mul]
  have hlhs : ((1 - Polynomial.C (q ^ (k - 1)) * Polynomial.X) * genPoly n (k - 1) q).coeff i =
      P_mat n i (k - 1) q - q ^ (k - 1) * P_mat n (i - 1) (k - 1) q := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul]
    rfl
  have hrhs : ((1 + Polynomial.C (q ^ (n - k)) * Polynomial.X) * genPoly n k q).coeff i =
      P_mat n i k q + q ^ (n - k) * P_mat n (i - 1) k q := by
    rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul]
    rfl
  rw [hlhs, hrhs] at hc
  linarith

/-! ### 7. Odd Euler Product Identity & `twoBeta` -/

theorem euler_product_odd (m : ℕ) {q : ℝ} (hq : 1 < q) :
    ∏ j ∈ Finset.range (2 * m), (1 + q ^ (j + 1)) =
      ∏ i ∈ Finset.range m, (q ^ (2 * m + 2 * i + 2) - 1) / (q ^ (2 * i + 1) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    nth_rw 1 [h2]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    have hnum_shift :
        (∏ i ∈ Finset.range (m + 1), (q ^ (2 * (m + 1) + 2 * i + 2) - 1)) * (q ^ (2 * m + 2) - 1) =
        (∏ i ∈ Finset.range m, (q ^ (2 * m + 2 * i + 2) - 1)) *
          (q ^ (4 * m + 2) - 1) * (q ^ (4 * m + 4) - 1) := by
      have hL : (q ^ (2 * m + 2) - 1) *
          ∏ i ∈ Finset.range (m + 1), (q ^ (2 * (m + 1) + 2 * i + 2) - 1) =
          ∏ i ∈ Finset.range (m + 2), (q ^ (2 * m + 2 * i + 2) - 1) := by
        symm
        rw [Finset.prod_range_succ', mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          congr 2; omega
      rw [mul_comm, hL, Finset.prod_range_succ, Finset.prod_range_succ]
      have ha : 2 * m + 2 * m + 2 = 4 * m + 2 := by omega
      have hb : 2 * m + 2 * (m + 1) + 2 = 4 * m + 4 := by omega
      rw [ha, hb]
    have hden_step :
        ∏ i ∈ Finset.range (m + 1), (q ^ (2 * i + 1) - 1) =
        (∏ i ∈ Finset.range m, (q ^ (2 * i + 1) - 1)) * (q ^ (2 * m + 1) - 1) := by
      rw [Finset.prod_range_succ]
    have hprod_ne : ∏ i ∈ Finset.range m, (q ^ (2 * i + 1) - 1) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      have := one_lt_pow₀ hq (by omega : 2 * i + 1 ≠ 0); linarith
    have hne1 : q ^ (2 * m + 1) - 1 ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 2 * m + 1 ≠ 0); linarith
    have hne2 : q ^ (2 * m + 2) - 1 ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 2 * m + 2 ≠ 0); linarith
    have hfac1 : q ^ (4 * m + 2) - 1 = (q ^ (2 * m + 1) - 1) * (1 + q ^ (2 * m + 1)) := by
      have : q ^ (4 * m + 2) = q ^ (2 * m + 1) * q ^ (2 * m + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hfac2 : q ^ (4 * m + 4) - 1 = (q ^ (2 * m + 2) - 1) * (1 + q ^ (2 * m + 2)) := by
      have : q ^ (4 * m + 4) = q ^ (2 * m + 2) * q ^ (2 * m + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [hden_step]
    have hnum_eq :
        ∏ i ∈ Finset.range (m + 1), (q ^ (2 * (m + 1) + 2 * i + 2) - 1) =
        (∏ i ∈ Finset.range m, (q ^ (2 * m + 2 * i + 2) - 1)) *
          (q ^ (4 * m + 2) - 1) * (q ^ (4 * m + 4) - 1) / (q ^ (2 * m + 2) - 1) := by
      rw [eq_div_iff hne2]; exact hnum_shift
    rw [hnum_eq, hfac1, hfac2]
    field_simp

/-- Target LP optimum `2β(n, δ)` from `arXiv:2508.12806v2` §3 / `arXiv:2203.06709v2` Cor. 3.4(d). -/
def twoBeta (n δ : ℕ) (q : ℝ) : ℝ :=
  2 * ∏ i ∈ Finset.Icc δ ((n - 1) / 2), (q ^ (n - 1 + 2 * i) - 1) / (q ^ (2 * i - 1) - 1)

theorem twoBeta_eq_cardX_prod {m δ : ℕ} {q : ℝ} (hδ1 : 1 ≤ δ) (hδm : δ ≤ m + 1) (hq : 1 < q) :
    twoBeta (2 * m + 1) δ q =
      cardX (2 * m + 1) q *
        ∏ i ∈ Finset.range (δ - 1), (q ^ (2 * i + 1) - 1) / (q ^ (2 * m + 2 * i + 2) - 1) := by
  unfold twoBeta
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hdiv, hsub]
  have hcard : cardX (2 * m + 1) q =
      2 * ∏ i ∈ Finset.range m, (q ^ (2 * m + 2 * i + 2) - 1) / (q ^ (2 * i + 1) - 1) := by
    rw [cardX, Finset.prod_range_succ', pow_zero, euler_product_odd m hq]
    ring
  rw [hcard, mul_assoc]
  congr 1
  have hsplit :
      ∏ i ∈ Finset.range m, (q ^ (2 * m + 2 * i + 2) - 1) / (q ^ (2 * i + 1) - 1) =
      (∏ i ∈ Finset.range (δ - 1), (q ^ (2 * m + 2 * i + 2) - 1) / (q ^ (2 * i + 1) - 1)) *
      (∏ i ∈ Finset.Ico (δ - 1) m, (q ^ (2 * m + 2 * i + 2) - 1) / (q ^ (2 * i + 1) - 1)) := by
    rw [← Finset.prod_union]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
  rw [hsplit, mul_right_comm, ← Finset.prod_mul_distrib]
  have hcancel :
      ∏ i ∈ Finset.range (δ - 1),
        ((q ^ (2 * m + 2 * i + 2) - 1) / (q ^ (2 * i + 1) - 1) *
          ((q ^ (2 * i + 1) - 1) / (q ^ (2 * m + 2 * i + 2) - 1))) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 : q ^ (2 * m + 2 * i + 2) - 1 ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 2 * m + 2 * i + 2 ≠ 0); linarith
    have h2 : q ^ (2 * i + 1) - 1 ≠ 0 := by
      have := one_lt_pow₀ hq (by omega : 2 * i + 1 ≠ 0); linarith
    field_simp
  rw [hcancel, one_mul]
  refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_Ico] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi
    have h1 : 2 * m + 2 * i = 2 * m + 2 * (i - 1) + 2 := by omega
    have h2 : 2 * i - 1 = 2 * (i - 1) + 1 := by omega
    rw [h1, h2]

/-! ### 8. Delsarte Primal–Dual LP & 3-Line Weak Duality -/

def primalObj (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), x i

def dualObj (n : ℕ) (q : ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), mult n k q * y k

def IsPrimalFeasible (n d : ℕ) (q : ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = 1 ∧
  (∀ i, 1 ≤ i → i < d → x i = 0) ∧
  (∀ i, i ≤ n → 0 ≤ x i) ∧
  (∀ k, k ≤ n → 0 ≤ ∑ i ∈ Finset.range (n + 1), Q_mat n k i q * x i)

def IsDualFeasible (n d : ℕ) (q : ℝ) (y : ℕ → ℝ) : Prop :=
  y 0 = 1 ∧
  (∀ k, k ≤ n → 0 ≤ y k) ∧
  (∀ i, d ≤ i → i ≤ n → ∑ k ∈ Finset.range (n + 1), y k * Q_mat n k i q ≤ 0)

def IsDelsarteLPOptimum (n d : ℕ) (q opt : ℝ) : Prop :=
  (∃ x, IsPrimalFeasible n d q x ∧ primalObj n x = opt) ∧
  (∃ y, IsDualFeasible n d q y ∧ dualObj n q y = opt) ∧
  (∀ x, IsPrimalFeasible n d q x → primalObj n x ≤ opt) ∧
  (∀ y, IsDualFeasible n d q y → opt ≤ dualObj n q y)

theorem delsarte_weak_duality {n d : ℕ} {q : ℝ} (hq : 1 < q)
    {x y : ℕ → ℝ} (hx : IsPrimalFeasible n d q x) (hy : IsDualFeasible n d q y) :
    primalObj n x ≤ dualObj n q y := by
  rcases hx with ⟨hx0, hxzero, hxnn, hxQ⟩
  rcases hy with ⟨hy0, hynn, hyQ⟩
  have h1 : primalObj n x = y 0 * ∑ i ∈ Finset.range (n + 1), Q_mat n 0 i q * x i := by
    rw [hy0, one_mul, primalObj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Q_mat_zero_i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hq, one_mul]
  have h2 : y 0 * (∑ i ∈ Finset.range (n + 1), Q_mat n 0 i q * x i) ≤
      ∑ k ∈ Finset.range (n + 1), y k * ∑ i ∈ Finset.range (n + 1), Q_mat n k i q * x i := by
    conv_rhs => rw [Finset.sum_range_succ']
    have hnn : 0 ≤ ∑ k ∈ Finset.range n,
        y (k + 1) * ∑ i ∈ Finset.range (n + 1), Q_mat n (k + 1) i q * x i := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hk' : k + 1 ≤ n := by have := Finset.mem_range.mp hk; omega
      exact mul_nonneg (hynn (k + 1) hk') (hxQ (k + 1) hk')
    linarith
  have hswap :
      ∑ k ∈ Finset.range (n + 1), y k * ∑ i ∈ Finset.range (n + 1), Q_mat n k i q * x i =
      ∑ i ∈ Finset.range (n + 1), x i * ∑ k ∈ Finset.range (n + 1), y k * Q_mat n k i q := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : ∑ i ∈ Finset.range (n + 1), x i * ∑ k ∈ Finset.range (n + 1), y k * Q_mat n k i q ≤
      dualObj n q y := by
    conv_lhs => rw [Finset.sum_range_succ']
    rw [hx0, one_mul]
    have h0 : ∑ k ∈ Finset.range (n + 1), y k * Q_mat n k 0 q = dualObj n q y := by
      unfold dualObj
      refine Finset.sum_congr rfl fun k _ => by rw [Q_mat_k_zero]; ring
    rw [h0]
    have hnp : ∑ i ∈ Finset.range n,
        x (i + 1) * ∑ k ∈ Finset.range (n + 1), y k * Q_mat n k (i + 1) q ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      have hi' : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
      by_cases hid : i + 1 < d
      · rw [hxzero (i + 1) (by omega) hid, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hxnn (i + 1) hi') (hyQ (i + 1) (by omega) hi')
    linarith
  linarith

end

end DnOddLP
