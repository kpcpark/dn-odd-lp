import DnOddLP.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# DnOddLP.Moments: Even `q²`-Moments, `₂φ₁` `q`-Chu–Vandermonde, Lagrange Inverse & Dual LP

Primary source:
- Kai-Uwe Schmidt & Charlene Weiß, *"The linear programming optimum for packings in classical
  association schemes"*, `arXiv:2508.12806v2` (27 Mar 2026), §3.

This module proves:
1. Formal power series (`PowerSeries ℝ`, zero convergence hypotheses) factorization `C P^{even} = B`.
2. Terminating `₂φ₁` `q`-Chu–Vandermonde identity via elementary induction on `R`.
3. Even-distance orthogonality and `B Q^{even} = (|X|/2) C`.
4. Explicit matrix inverse `B_rev = diag(d) * M`, `M * N = N * M = I` via Lagrange interpolation
   at nodes `x_r = b^r + b^{-r-1}` (zero `₃φ₂`).
5. Explicit closed-form dual feasible vector `y*` attaining `2β(n, δ)` for all real `q > 1`,
   odd `n = 2m + 1`, and odd `d = 2δ - 1` (`1 ≤ δ ≤ m + 1`).
-/

namespace DnOddLP

noncomputable section

open Finset BigOperators

/-! ### 1. Formal Power Series `F_j` and `C P^{even} = B` Setup (`PowerSeries ℝ`) -/

/-- Formal power series `F_j(X) = ∑_{r ≥ 0} [r + j; j]_b X^r ∈ PowerSeries ℝ`. -/
def qGeomSeries (j : ℕ) (b : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun r => qBin (r + j) j b

/-- Shifted formal power series `∑_{r ≥ 0} b^{k r} [r + (j - k); j - k]_b X^r`. -/
def qShiftSeries (j k : ℕ) (b : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun r => b ^ (k * r) * qBin (r + (j - k)) (j - k) b

/-- Even-index formal power series extracting `[t^{2i}] p(t)`. -/
def evenSeries (p : Polynomial ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun i => p.coeff (2 * i)

private lemma coeff_one_sub_C_mul_X_mul (a : ℝ) (φ : PowerSeries ℝ) (r : ℕ) :
    PowerSeries.coeff r ((1 - PowerSeries.C a * PowerSeries.X) * φ) =
      if r = 0 then PowerSeries.coeff 0 φ
      else PowerSeries.coeff r φ - a * PowerSeries.coeff (r - 1) φ := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases r with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ r => simp [PowerSeries.coeff_succ_X_mul]

lemma one_sub_mul_qGeomSeries_succ (j : ℕ) {b : ℝ} (hb : 1 < b) :
    (1 - PowerSeries.C (b ^ (j + 1)) * PowerSeries.X) * qGeomSeries (j + 1) b =
      qGeomSeries j b := by
  ext r
  rw [coeff_one_sub_C_mul_X_mul]
  cases r with
  | zero =>
    simp [qGeomSeries, qBin_self _ hb]
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, qGeomSeries, PowerSeries.coeff_mk]
    have hp := qBin_pascal_left (r + j + 1) j hb
    have h1 : r + 1 + (j + 1) = (r + j + 1) + 1 := by omega
    have h2 : r + (j + 1) = r + j + 1 := by omega
    have h3 : r + 1 + j = r + j + 1 := by omega
    rw [h1, h2, h3, hp]
    ring

theorem prod_one_sub_mul_qGeomSeries (j : ℕ) {b : ℝ} (hb : 1 < b) :
    (∏ a ∈ Finset.range (j + 1), (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) *
      qGeomSeries j b = 1 := by
  induction j with
  | zero =>
    ext r
    rw [Finset.prod_range_one, pow_zero, coeff_one_sub_C_mul_X_mul]
    cases r with
    | zero => simp [qGeomSeries]
    | succ r => simp [qGeomSeries, PowerSeries.coeff_one]
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_assoc, one_sub_mul_qGeomSeries_succ j hb, ih]

lemma one_sub_mul_qShiftSeries {j k : ℕ} (hkj : k < j) {b : ℝ} (hb : 1 < b) :
    (1 - PowerSeries.C (b ^ k) * PowerSeries.X) * qShiftSeries j k b =
      qShiftSeries j (k + 1) b := by
  ext r
  rw [coeff_one_sub_C_mul_X_mul]
  cases r with
  | zero =>
    simp [qShiftSeries, qBin_self _ hb]
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, qShiftSeries, PowerSeries.coeff_mk]
    set d := j - k
    have hd1 : 1 ≤ d := by omega
    have hdsub : j - (k + 1) = d - 1 := by omega
    have hp := qBin_pascal_right (r + d) (d - 1) hb
    have h1 : d - 1 + 1 = d := by omega
    have h2 : r + 1 + d = r + d + 1 := by omega
    have h3 : r + d - (d - 1) = r + 1 := by omega
    have h4 : r + 1 + (d - 1) = r + d := by omega
    rw [hdsub, h2, h4]
    rw [h1, h3] at hp
    rw [hp]
    have hpow1 : b ^ (k * (r + 1)) = b ^ k * b ^ (k * r) := by
      rw [← pow_add]; congr 1; ring
    have hpow2 : b ^ (k * (r + 1)) * b ^ (r + 1) = b ^ ((k + 1) * (r + 1)) := by
      rw [← pow_add]; congr 1; ring
    calc b ^ (k * (r + 1)) * (qBin (r + d) d b + b ^ (r + 1) * qBin (r + d) (d - 1) b) -
            b ^ k * (b ^ (k * r) * qBin (r + d) d b)
        = (b ^ (k * (r + 1)) - b ^ k * b ^ (k * r)) * qBin (r + d) d b +
            (b ^ (k * (r + 1)) * b ^ (r + 1)) * qBin (r + d) (d - 1) b := by ring
      _ = b ^ ((k + 1) * (r + 1)) * qBin (r + d) (d - 1) b := by rw [hpow2, hpow1]; ring

theorem prod_one_sub_mul_qGeomSeries_le {j k : ℕ} (hkj : k ≤ j) {b : ℝ} (hb : 1 < b) :
    (∏ a ∈ Finset.range k, (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) *
      qGeomSeries j b = qShiftSeries j k b := by
  induction k with
  | zero =>
    ext r
    simp [qGeomSeries, qShiftSeries]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm _ (1 - PowerSeries.C (b ^ k) * PowerSeries.X),
        mul_assoc, ih (by omega), one_sub_mul_qShiftSeries (by omega) hb]

lemma evenSeries_one_sub_sq_mul (a : ℝ) (p : Polynomial ℝ) :
    evenSeries ((1 - Polynomial.C a * Polynomial.X ^ 2) * p) =
      (1 - PowerSeries.C a * PowerSeries.X) * evenSeries p := by
  ext i
  rw [coeff_one_sub_C_mul_X_mul]
  simp only [evenSeries, PowerSeries.coeff_mk]
  rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
  cases i with
  | zero =>
    simp
  | succ i =>
    have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, h2]
    have hX2 : (Polynomial.X ^ 2 * p).coeff (2 * i + 2) = p.coeff (2 * i) := by
      rw [mul_comm, Polynomial.coeff_mul_X_pow]
    rw [hX2]

lemma evenSeries_prod_one_sub_sq_mul (k : ℕ) (b : ℝ) (p : Polynomial ℝ) :
    evenSeries ((∏ a ∈ Finset.range k, (1 - Polynomial.C (b ^ a) * Polynomial.X ^ 2)) * p) =
      (∏ a ∈ Finset.range k, (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) * evenSeries p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
        mul_comm _ (1 - Polynomial.C (b ^ k) * Polynomial.X ^ 2),
        mul_comm _ (1 - PowerSeries.C (b ^ k) * PowerSeries.X),
        mul_assoc, mul_assoc, evenSeries_one_sub_sq_mul, ih]

lemma genPoly_even_factor {m k : ℕ} (hk : k ≤ m) (q : ℝ) :
    genPoly (2 * m + 1) k q =
      (∏ a ∈ Finset.range k, (1 - Polynomial.C ((q ^ 2) ^ a) * Polynomial.X ^ 2)) *
      (∏ c ∈ Finset.range (2 * (m - k) + 1), (1 + Polynomial.C (q ^ c * q ^ k) * Polynomial.X)) := by
  unfold genPoly
  have hsplit :
      ∏ c ∈ Finset.range (2 * m + 1 - k), (1 + Polynomial.C (q ^ c) * Polynomial.X) =
      (∏ c ∈ Finset.range k, (1 + Polynomial.C (q ^ c) * Polynomial.X)) *
      (∏ c ∈ Finset.range (2 * (m - k) + 1), (1 + Polynomial.C (q ^ c * q ^ k) * Polynomial.X)) := by
    have hlen : 2 * m + 1 - k = k + (2 * (m - k) + 1) := by omega
    rw [hlen, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [pow_add, mul_comm (q ^ k)]
  rw [hsplit, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  have hpow : (q ^ 2) ^ a = q ^ a * q ^ a := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow, map_mul]
  ring

/-! ### 2. Terminating `₂φ₁` `q`-Chu–Vandermonde Identity -/

lemma qPoch_odd_ne_zero {q : ℝ} (hq : 1 < q) (k : ℕ) : qPoch q (q ^ 2) k ≠ 0 := by
  refine qPoch_ne_zero fun j _ => ne_of_gt ?_
  have h1 : (1 : ℝ) ≤ (q ^ 2) ^ j := one_le_pow₀ (by nlinarith)
  nlinarith

theorem q_chu_vandermonde (R : ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ {a c : ℝ}, a ≠ 0 → qPoch c b R ≠ 0 →
      ∑ s ∈ Finset.range (R + 1),
        (-1 : ℝ) ^ s * b ^ (Nat.choose s 2) * qBin R s b *
          (qPoch a b s / qPoch c b s) * (c / a) ^ s =
      qPoch (c / a) b R / qPoch c b R := by
  induction R with
  | zero =>
    intro a c _ _
    simp
  | succ R ih =>
    intro a c ha hcR1
    have hcR : qPoch c b R ≠ 0 := by
      rw [qPoch_succ] at hcR1
      exact left_ne_zero_of_mul hcR1
    have h1mc : (1 : ℝ) - c ≠ 0 := by
      rw [qPoch_succ'] at hcR1
      exact left_ne_zero_of_mul hcR1
    have hcbR : qPoch (c * b) b R ≠ 0 := by
      rw [qPoch_succ'] at hcR1
      exact right_ne_zero_of_mul hcR1
    have hsplit :
        ∑ s ∈ Finset.range (R + 2),
          (-1 : ℝ) ^ s * b ^ (Nat.choose s 2) * qBin (R + 1) s b *
            (qPoch a b s / qPoch c b s) * (c / a) ^ s =
        (∑ s ∈ Finset.range (R + 1),
          (-1 : ℝ) ^ s * b ^ (Nat.choose s 2) * qBin R s b *
            (qPoch a b s / qPoch c b s) * (c / a) ^ s) +
        (∑ t ∈ Finset.range (R + 1),
          (-1 : ℝ) ^ (t + 1) * b ^ (Nat.choose (t + 1) 2) *
            (b ^ (R - t) * qBin R t b) *
            (qPoch a b (t + 1) / qPoch c b (t + 1)) * (c / a) ^ (t + 1)) := by
      rw [Finset.sum_range_succ']
      conv_rhs =>
        arg 1
        rw [Finset.sum_range_succ']
      rw [add_assoc]
      have h0 : (-1 : ℝ) ^ 0 * b ^ (Nat.choose 0 2) * qBin (R + 1) 0 b *
          (qPoch a b 0 / qPoch c b 0) * (c / a) ^ 0 =
        (-1 : ℝ) ^ 0 * b ^ (Nat.choose 0 2) * qBin R 0 b *
          (qPoch a b 0 / qPoch c b 0) * (c / a) ^ 0 := by simp
      rw [h0]
      have htail :
          ∑ t ∈ Finset.range (R + 1),
            (-1 : ℝ) ^ (t + 1) * b ^ (Nat.choose (t + 1) 2) * qBin (R + 1) (t + 1) b *
              (qPoch a b (t + 1) / qPoch c b (t + 1)) * (c / a) ^ (t + 1) =
          (∑ t ∈ Finset.range R,
            (-1 : ℝ) ^ (t + 1) * b ^ (Nat.choose (t + 1) 2) * qBin R (t + 1) b *
              (qPoch a b (t + 1) / qPoch c b (t + 1)) * (c / a) ^ (t + 1)) +
          (∑ t ∈ Finset.range (R + 1),
            (-1 : ℝ) ^ (t + 1) * b ^ (Nat.choose (t + 1) 2) *
              (b ^ (R - t) * qBin R t b) *
              (qPoch a b (t + 1) / qPoch c b (t + 1)) * (c / a) ^ (t + 1)) := by
        have hstep : ∀ t ∈ Finset.range (R + 1),
            (-1 : ℝ) ^ (t + 1) * b ^ (Nat.choose (t + 1) 2) * qBin (R + 1) (t + 1) b *
              (qPoch a b (t + 1) / qPoch c b (t + 1)) * (c / a) ^ (t + 1) =
            (-1 : ℝ) ^ (t + 1) * b ^ (Nat.choose (t + 1) 2) * qBin R (t + 1) b *
              (qPoch a b (t + 1) / qPoch c b (t + 1)) * (c / a) ^ (t + 1) +
            (-1 : ℝ) ^ (t + 1) * b ^ (Nat.choose (t + 1) 2) *
              (b ^ (R - t) * qBin R t b) *
              (qPoch a b (t + 1) / qPoch c b (t + 1)) * (c / a) ^ (t + 1) := by
          intro t _
          rw [qBin_pascal_right R t hb]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_range_succ, qBin_of_gt (Nat.lt_succ_self R)]
        ring
      rw [htail]
      ring
    have hsecond :
        ∑ t ∈ Finset.range (R + 1),
          (-1 : ℝ) ^ (t + 1) * b ^ (Nat.choose (t + 1) 2) *
            (b ^ (R - t) * qBin R t b) *
            (qPoch a b (t + 1) / qPoch c b (t + 1)) * (c / a) ^ (t + 1) =
        (-(b ^ R * ((1 - a) / (1 - c)) * (c / a))) *
          (∑ t ∈ Finset.range (R + 1),
            (-1 : ℝ) ^ t * b ^ (Nat.choose t 2) * qBin R t b *
              (qPoch (a * b) b t / qPoch (c * b) b t) * (c * b / (a * b)) ^ t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htR : t ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hcbt : qPoch (c * b) b t ≠ 0 := by
        have hmul : qPoch (c * b) b R = qPoch (c * b) b t * qPoch (c * b * b ^ t) b (R - t) := by
          have hadd : R = t + (R - t) := (Nat.add_sub_of_le htR).symm
          conv_lhs => rw [hadd]
          exact qPoch_add (c * b) b t (R - t)
        rw [hmul] at hcbR
        exact left_ne_zero_of_mul hcbR
      have hchoose : Nat.choose (t + 1) 2 = Nat.choose t 2 + t := by
        simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hpow : b ^ Nat.choose (t + 1) 2 * b ^ (R - t) = b ^ R * b ^ Nat.choose t 2 := by
        rw [hchoose, ← pow_add, ← pow_add]; congr 1; omega
      have hcb_eq : c * b / (a * b) = c / a := by
        have hb0 : b ≠ 0 := by linarith
        field_simp
      rw [hcb_eq, qPoch_succ' a b t, qPoch_succ' c b t, pow_succ (-1 : ℝ), pow_succ (c / a)]
      calc (-1 : ℝ) ^ t * -1 * b ^ (t + 1).choose 2 * (b ^ (R - t) * qBin R t b) *
              ((1 - a) * qPoch (a * b) b t / ((1 - c) * qPoch (c * b) b t)) *
              ((c / a) ^ t * (c / a))
          = -(b ^ (t + 1).choose 2 * b ^ (R - t)) * ((1 - a) / (1 - c)) * (c / a) *
              ((-1 : ℝ) ^ t * qBin R t b *
                (qPoch (a * b) b t / qPoch (c * b) b t) * (c / a) ^ t) := by
              field_simp
        _ = -(b ^ R * b ^ t.choose 2) * ((1 - a) / (1 - c)) * (c / a) *
              ((-1 : ℝ) ^ t * qBin R t b *
                (qPoch (a * b) b t / qPoch (c * b) b t) * (c / a) ^ t) := by
              rw [hpow]
        _ = _ := by ring
    rw [hsplit, hsecond, ih ha hcR]
    have hab0 : a * b ≠ 0 := mul_ne_zero ha (by linarith)
    rw [ih hab0 hcbR]
    have hcb_eq : c * b / (a * b) = c / a := by
      have hb0 : b ≠ 0 := by linarith
      field_simp
    rw [hcb_eq]
    have hsucc1 : qPoch c b (R + 1) = qPoch c b R * (1 - c * b ^ R) := qPoch_succ c b R
    have hsucc2 : qPoch c b (R + 1) = (1 - c) * qPoch (c * b) b R := qPoch_succ' c b R
    rw [qPoch_succ (c / a) b R]
    have hden1 : qPoch c b R * (1 - c * b ^ R) = (1 - c) * qPoch (c * b) b R :=
      hsucc1.symm.trans hsucc2
    have h1mcR : (1 : ℝ) - c * b ^ R ≠ 0 := by
      rw [hsucc1] at hcR1; exact right_ne_zero_of_mul hcR1
    rw [hsucc1]
    have hfrac : (1 - c) * qPoch (c * b) b R = qPoch c b R * (1 - c * b ^ R) := hden1.symm
    have hterm2 :
        -(b ^ R * ((1 - a) / (1 - c)) * (c / a)) * (qPoch (c / a) b R / qPoch (c * b) b R) =
        -(qPoch (c / a) b R * (b ^ R * (1 - a) * (c / a)) / (qPoch c b R * (1 - c * b ^ R))) := by
      rw [← hfrac]
      field_simp
    rw [hterm2]
    field_simp
    ring

private lemma prod_range_two_mul (s : ℕ) (f : ℕ → ℝ) :
    ∏ j ∈ Finset.range (2 * s), f j =
      (∏ r ∈ Finset.range s, f (2 * r)) * (∏ r ∈ Finset.range s, f (2 * r + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h2 : 2 * (s + 1) = 2 * s + 2 := by omega
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Finset.prod_range_succ, Finset.prod_range_succ]
    ring

lemma q_chu_vandermonde_odd_term {N R s : ℕ} (hRN : R ≤ N) (hsR : s ≤ R) {q : ℝ} (hq : 1 < q) :
    qBin (N - s) (R - s) (q ^ 2) * q ^ (s * (2 * s - 1)) * qBin (2 * N + 1) (2 * s) q =
      qBin N R (q ^ 2) * ((-1 : ℝ) ^ s * (q ^ 2) ^ (Nat.choose s 2) * qBin R s (q ^ 2) *
        (qPoch (q ^ (-((2 * N + 1 : ℕ) : ℤ))) (q ^ 2) s / qPoch q (q ^ 2) s) *
        (q / q ^ (-((2 * N + 1 : ℕ) : ℤ))) ^ s) := by
  have hb : 1 < q ^ 2 := by nlinarith
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hsN : s ≤ N := le_trans hsR hRN
  -- Step 1: qBin identity [N - s; R - s]_b * [N; s]_b = [N; R]_b * [R; s]_b
  have hqb_rel : qBin (N - s) (R - s) (q ^ 2) * qBin N s (q ^ 2) =
      qBin N R (q ^ 2) * qBin R s (q ^ 2) := by
    rw [qBin_eq_qPoch_div (by omega : R - s ≤ N - s) hb,
        qBin_eq_qPoch_div hsN hb, qBin_eq_qPoch_div hRN hb, qBin_eq_qPoch_div hsR hb]
    have hsub : N - s - (R - s) = N - R := by omega
    rw [hsub]
    have h1 := qPoch_self_ne_zero hb (N - s)
    have h2 := qPoch_self_ne_zero hb (R - s)
    have h3 := qPoch_self_ne_zero hb (N - R)
    have h4 := qPoch_self_ne_zero hb s
    have h5 := qPoch_self_ne_zero hb R
    field_simp
  -- Step 2: Split [2N+1; 2s]_q into [N; s]_{q^2} times odd-index ratio
  have hqb_split : qBin (2 * N + 1) (2 * s) q =
      qBin N s (q ^ 2) *
        ((∏ r ∈ Finset.range s, (q ^ (2 * N + 1 - 2 * r) - 1)) /
          (∏ r ∈ Finset.range s, (q ^ (2 * s - (2 * r + 1)) - 1))) := by
    rw [qBin, ite_eq_left (by omega : 2 * s ≤ 2 * N + 1),
        qBin, ite_eq_left hsN,
        prod_range_two_mul s (fun j => q ^ (2 * N + 1 - j) - 1),
        prod_range_two_mul s (fun j => q ^ (2 * s - j) - 1)]
    have hnum_even : ∏ r ∈ Finset.range s, (q ^ (2 * N + 1 - (2 * r + 1)) - 1) =
        ∏ r ∈ Finset.range s, ((q ^ 2) ^ (N - r) - 1) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← pow_mul]; congr 2; omega
    have hden_even : ∏ r ∈ Finset.range s, (q ^ (2 * s - 2 * r) - 1) =
        ∏ r ∈ Finset.range s, ((q ^ 2) ^ (s - r) - 1) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← pow_mul]; congr 2; omega
    rw [hnum_even, hden_even]
    ring
  -- Step 3: Odd denominator = (-1)^s * qPoch q (q^2) s
  have hden_odd : ∏ r ∈ Finset.range s, (q ^ (2 * s - (2 * r + 1)) - 1) =
      (-1 : ℝ) ^ s * qPoch q (q ^ 2) s := by
    have hbij : ∏ r ∈ Finset.range s, (q ^ (2 * s - (2 * r + 1)) - 1) =
        ∏ r ∈ Finset.range s, (q ^ (2 * r + 1) - 1) := by
      refine Finset.prod_bij (fun r _ => s - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨s - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr; rw [Finset.mem_range] at hr; congr 2; omega
    rw [hbij]
    have hcard : (-1 : ℝ) ^ s = ∏ _r ∈ Finset.range s, (-1 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [qPoch, hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hp : q * (q ^ 2) ^ r = q ^ (2 * r + 1) := by
      rw [← pow_mul, ← pow_succ']
    rw [hp]; ring
  -- Step 4: Odd numerator = qPoch (q^{-(2N+1)}) (q^2) s * q^{(2N+1)s - s(s-1)}
  have hnum_odd :
      qPoch (q ^ (-((2 * N + 1 : ℕ) : ℤ))) (q ^ 2) s *
        q ^ ((2 * N + 1 : ℤ) * (s : ℤ) - (s : ℤ) * ((s : ℤ) - 1)) =
      ∏ r ∈ Finset.range s, (q ^ (2 * N + 1 - 2 * r) - 1) := by
    have hprod_zpow :
        ∏ r ∈ Finset.range s, q ^ ((2 * N + 1 - 2 * r : ℕ) : ℤ) =
        q ^ ((2 * N + 1 : ℤ) * (s : ℤ) - (s : ℤ) * ((s : ℤ) - 1)) := by
      clear hqb_rel hqb_split hden_odd hRN hsR
      induction s with
      | zero => simp
      | succ s ihs =>
        rw [Finset.prod_range_succ, ihs (by omega), ← zpow_add₀ hqne]
        congr 1
        rw [Nat.cast_sub (by omega : 2 * s ≤ 2 * N + 1)]
        push_cast; ring
    rw [← hprod_zpow, qPoch, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hrN : 2 * r ≤ 2 * N + 1 := by omega
    have hmul : q ^ (-((2 * N + 1 : ℕ) : ℤ)) * (q ^ 2) ^ r * q ^ ((2 * N + 1 - 2 * r : ℕ) : ℤ) = 1 := by
      rw [← pow_mul, ← zpow_natCast q (2 * r), ← zpow_add₀ hqne, ← zpow_add₀ hqne]
      have hz : -((2 * N + 1 : ℕ) : ℤ) + ((2 * r : ℕ) : ℤ) + ((2 * N + 1 - 2 * r : ℕ) : ℤ) = 0 := by
        rw [Nat.cast_sub hrN]; push_cast; ring
      rw [hz, zpow_zero]
    rw [sub_mul, one_mul, hmul, zpow_natCast]
  -- Step 5: Combine all pieces cleanly
  have hpow_tot :
      q ^ (s * (2 * s - 1)) * q ^ ((2 * N + 1 : ℤ) * (s : ℤ) - (s : ℤ) * ((s : ℤ) - 1)) =
      (q ^ 2) ^ (Nat.choose s 2) * (q / q ^ (-((2 * N + 1 : ℕ) : ℤ))) ^ s := by
    have hdiv : q / q ^ (-((2 * N + 1 : ℕ) : ℤ)) = q ^ (2 * N + 2) := by
      rw [div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast, ← pow_succ']
    rw [hdiv, ← pow_mul, ← pow_mul, ← pow_add,
        ← zpow_natCast q (s * (2 * s - 1)), ← zpow_add₀ hqne, ← zpow_natCast q]
    congr 1
    have hch : 2 * Nat.choose s 2 = s * (s - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
    cases s with
    | zero => simp
    | succ s =>
      have h1 : (s + 1) * (2 * (s + 1) - 1) = (s + 1) * (2 * s + 1) := rfl
      have h2 : 2 * Nat.choose (s + 1) 2 = (s + 1) * s := by
        simpa [Nat.add_sub_cancel] using hch
      rw [h1, h2]
      push_cast
      ring
  have hden_ne : qPoch q (q ^ 2) s ≠ 0 := qPoch_odd_ne_zero hq s
  have hneg_sq : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
    rw [← mul_pow]; norm_num
  have hsign_ne : (-1 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have hsign_inv : ∀ x : ℝ, x / (-1 : ℝ) ^ s = (-1 : ℝ) ^ s * x := by
    intro x
    rw [div_eq_iff hsign_ne]
    calc x = 1 * x := (one_mul x).symm
      _ = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) * x := by rw [hneg_sq]
      _ = _ := by ring
  rw [hqb_split, hden_odd, ← hnum_odd]
  calc qBin (N - s) (R - s) (q ^ 2) * q ^ (s * (2 * s - 1)) *
        (qBin N s (q ^ 2) *
          (qPoch (q ^ (-((2 * N + 1 : ℕ) : ℤ))) (q ^ 2) s *
            q ^ ((2 * N + 1 : ℤ) * (s : ℤ) - (s : ℤ) * ((s : ℤ) - 1)) /
            ((-1 : ℝ) ^ s * qPoch q (q ^ 2) s)))
      = (qBin (N - s) (R - s) (q ^ 2) * qBin N s (q ^ 2)) *
          (q ^ (s * (2 * s - 1)) * q ^ ((2 * N + 1 : ℤ) * (s : ℤ) - (s : ℤ) * ((s : ℤ) - 1))) *
          (qPoch (q ^ (-((2 * N + 1 : ℕ) : ℤ))) (q ^ 2) s / qPoch q (q ^ 2) s) /
          (-1 : ℝ) ^ s := by ring
    _ = (qBin N R (q ^ 2) * qBin R s (q ^ 2)) *
          ((q ^ 2) ^ (Nat.choose s 2) * (q / q ^ (-((2 * N + 1 : ℕ) : ℤ))) ^ s) *
          (qPoch (q ^ (-((2 * N + 1 : ℕ) : ℤ))) (q ^ 2) s / qPoch q (q ^ 2) s) /
          (-1 : ℝ) ^ s := by rw [hqb_rel, hpow_tot]
    _ = (-1 : ℝ) ^ s * ((qBin N R (q ^ 2) * qBin R s (q ^ 2)) *
          ((q ^ 2) ^ (Nat.choose s 2) * (q / q ^ (-((2 * N + 1 : ℕ) : ℤ))) ^ s) *
          (qPoch (q ^ (-((2 * N + 1 : ℕ) : ℤ))) (q ^ 2) s / qPoch q (q ^ 2) s)) := hsign_inv _
    _ = _ := by ring

theorem q_chu_vandermonde_odd {N R : ℕ} (hRN : R ≤ N) {q : ℝ} (hq : 1 < q) :
    ∑ s ∈ Finset.range (R + 1),
      qBin (N - s) (R - s) (q ^ 2) * q ^ (s * (2 * s - 1)) * qBin (2 * N + 1) (2 * s) q =
    qBin N R (q ^ 2) * qPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) R / qPoch q (q ^ 2) R := by
  have hb : 1 < q ^ 2 := by nlinarith
  have hqne : q ≠ 0 := by linarith
  have ha : q ^ (-((2 * N + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hqne
  have hc : qPoch q (q ^ 2) R ≠ 0 := qPoch_odd_ne_zero hq R
  have hsum :
      ∑ s ∈ Finset.range (R + 1),
        qBin (N - s) (R - s) (q ^ 2) * q ^ (s * (2 * s - 1)) * qBin (2 * N + 1) (2 * s) q =
      qBin N R (q ^ 2) *
        ∑ s ∈ Finset.range (R + 1),
          (-1 : ℝ) ^ s * (q ^ 2) ^ (Nat.choose s 2) * qBin R s (q ^ 2) *
            (qPoch (q ^ (-((2 * N + 1 : ℕ) : ℤ))) (q ^ 2) s / qPoch q (q ^ 2) s) *
            (q / q ^ (-((2 * N + 1 : ℕ) : ℤ))) ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs =>
      q_chu_vandermonde_odd_term hRN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hq
  rw [hsum, q_chu_vandermonde R hb ha hc]
  have hca : q / q ^ (-((2 * N + 1 : ℕ) : ℤ)) = (q ^ 2) ^ (N + 1) := by
    rw [div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast, ← pow_succ',
        show (2 * N + 1) + 1 = 2 * (N + 1) by omega, pow_mul]
  rw [hca, mul_div_assoc]

/-! ### 3. Even `q²`-Moment Matrices `C_mat`, `B_mat` & Identities -/

/-- Even-moment matrix `C_{j, i} = [m - i; j]_{q^2}`. -/
def C_mat (m j i : ℕ) (q : ℝ) : ℝ :=
  qBin (m - i) j (q ^ 2)

/-- Lower-triangular moment matrix `B_{j, k}` (`0` for `k > j`). -/
def B_mat (m j k : ℕ) (q : ℝ) : ℝ :=
  if k ≤ j then
    (q ^ 2) ^ (k * (m - j)) * qBin (m - k) (m - j) (q ^ 2) *
      qPoch ((q ^ 2) ^ (m - k + 1)) (q ^ 2) (m - j) / qPoch q (q ^ 2) (m - j)
  else 0

lemma qPoch_div_qPoch_pos {a c r : ℝ} (ha : 1 < a) (hc : 1 < c) (hr : 1 < r) (k : ℕ) :
    0 < qPoch a r k / qPoch c r k := by
  unfold qPoch
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_pos fun j _ => ?_
  have hrj : 1 ≤ r ^ j := one_le_pow₀ (le_of_lt hr)
  have h1 : 1 - a * r ^ j < 0 := by nlinarith
  have h2 : 1 - c * r ^ j < 0 := by nlinarith
  exact div_pos_of_neg_of_neg h1 h2

theorem B_mat_pos {m j k : ℕ} (hkj : k ≤ j) (hjm : j ≤ m) {q : ℝ} (hq : 1 < q) :
    0 < B_mat m j k q := by
  have hb : 1 < q ^ 2 := by nlinarith
  unfold B_mat
  rw [ite_eq_left hkj, mul_div_assoc]
  refine mul_pos (mul_pos (pow_pos (by positivity) _) (qBin_pos (by omega) hb)) ?_
  exact qPoch_div_qPoch_pos (one_lt_pow₀ hb (by omega)) hq hb (m - j)

theorem B_mat_nonneg (m j k : ℕ) (hjm : j ≤ m) {q : ℝ} (hq : 1 < q) :
    0 ≤ B_mat m j k q := by
  by_cases hkj : k ≤ j
  · exact le_of_lt (B_mat_pos hkj hjm hq)
  · simp [B_mat, hkj]

theorem CP_even_eq_B {m j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) {q : ℝ} (hq : 1 < q) :
    ∑ i ∈ Finset.range (m + 1), C_mat m j i q * P_mat (2 * m + 1) (2 * i) k q =
      B_mat m j k q := by
  have hb : 1 < q ^ 2 := by nlinarith
  let b := q ^ 2
  let H : Polynomial ℝ :=
    ∏ c ∈ Finset.range (2 * (m - k) + 1), (1 + Polynomial.C (q ^ c * q ^ k) * Polynomial.X)
  have hH_coeff : ∀ s : ℕ, (evenSeries H).coeff s =
      b ^ (k * s) * q ^ (s * (2 * s - 1)) * qBin (2 * (m - k) + 1) (2 * s) q := by
    intro s
    simp only [evenSeries, PowerSeries.coeff_mk]
    have hc := coeff_prod_one_add_mul_X (2 * (m - k) + 1) (2 * s) (q ^ k) hq
    have hch : Nat.choose (2 * s) 2 = s * (2 * s - 1) := by
      rw [Nat.choose_two_right]
      have hmul : 2 * s * (2 * s - 1) = 2 * (s * (2 * s - 1)) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
    have hpow : (q ^ k) ^ (2 * s) = b ^ (k * s) := by
      dsimp only [b]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hc, hch, hpow]
  have hG_even : evenSeries (genPoly (2 * m + 1) k q) =
      (∏ a ∈ Finset.range k, (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) * evenSeries H := by
    rw [genPoly_even_factor hk q]
    exact evenSeries_prod_one_sub_sq_mul k b H
  -- Coefficient [X^{m - j}] of (qGeomSeries j b * evenSeries G_k) equals the LHS sum
  have hlhs_coeff :
      PowerSeries.coeff (m - j) (qGeomSeries j b * evenSeries (genPoly (2 * m + 1) k q)) =
      ∑ i ∈ Finset.range (m + 1), C_mat m j i q * P_mat (2 * m + 1) (2 * i) k q := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum_flip :
        ∑ r ∈ Finset.range (m - j + 1),
          PowerSeries.coeff r (qGeomSeries j b) *
            PowerSeries.coeff (m - j - r) (evenSeries (genPoly (2 * m + 1) k q)) =
        ∑ i ∈ Finset.range (m - j + 1),
          C_mat m j i q * P_mat (2 * m + 1) (2 * i) k q := by
      refine Finset.sum_bij (fun r _ => m - j - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨m - j - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        rw [Finset.mem_range] at hr
        simp only [qGeomSeries, evenSeries, PowerSeries.coeff_mk, C_mat, P_mat]
        congr 1
        · congr 1; omega
    rw [hsum_flip]
    refine Finset.sum_subset (Finset.range_mono (by omega : m - j + 1 ≤ m + 1)) ?_
    intro i hi hnot
    rw [Finset.mem_range] at hi hnot
    simp [C_mat, qBin_of_gt (by omega : m - i < j)]
  rw [← hlhs_coeff, hG_even, ← mul_assoc, mul_comm (qGeomSeries j b)]
  by_cases hkj : k ≤ j
  · -- Case k ≤ j: apply prod_one_sub_mul_qGeomSeries_le + q_chu_vandermonde_odd
    rw [prod_one_sub_mul_qGeomSeries_le hkj hb, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hflip :
        ∑ r ∈ Finset.range (m - j + 1),
          PowerSeries.coeff r (qShiftSeries j k b) * PowerSeries.coeff (m - j - r) (evenSeries H) =
        ∑ s ∈ Finset.range (m - j + 1),
          PowerSeries.coeff (m - j - s) (qShiftSeries j k b) * PowerSeries.coeff s (evenSeries H) := by
      refine Finset.sum_bij (fun r _ => m - j - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
      · intro s hs; rw [Finset.mem_range] at hs
        exact ⟨m - j - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [show m - j - (m - j - r) = r by omega]
    rw [hflip]
    have hterm_eq :
        ∑ s ∈ Finset.range (m - j + 1),
          PowerSeries.coeff (m - j - s) (qShiftSeries j k b) * PowerSeries.coeff s (evenSeries H) =
        b ^ (k * (m - j)) *
          ∑ s ∈ Finset.range (m - j + 1),
            qBin ((m - k) - s) ((m - j) - s) b * q ^ (s * (2 * s - 1)) *
              qBin (2 * (m - k) + 1) (2 * s) q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsmj : s ≤ m - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp only [qShiftSeries, PowerSeries.coeff_mk]
      rw [hH_coeff s]
      have hsub1 : m - j - s + (j - k) = m - k - s := by omega
      have hsub2 : m - k - s - (j - k) = m - j - s := by omega
      rw [hsub1, ← qBin_symm (by omega : j - k ≤ m - k - s) hb, hsub2]
      have hpow : b ^ (k * (m - j - s)) * b ^ (k * s) = b ^ (k * (m - j)) := by
        rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hsmj]
      calc b ^ (k * (m - j - s)) * qBin (m - k - s) (m - j - s) b *
            (b ^ (k * s) * q ^ (s * (2 * s - 1)) * qBin (2 * (m - k) + 1) (2 * s) q)
          = (b ^ (k * (m - j - s)) * b ^ (k * s)) *
              (qBin (m - k - s) (m - j - s) b * q ^ (s * (2 * s - 1)) *
                qBin (2 * (m - k) + 1) (2 * s) q) := by ring
        _ = _ := by rw [hpow]
    rw [hterm_eq, q_chu_vandermonde_odd (by omega : m - j ≤ m - k) hq]
    unfold B_mat
    rw [ite_eq_left hkj]
    dsimp only [b]
    ring
  · -- Case k > j: product has degree ≤ (k - j - 1) + (m - k) = m - j - 1 < m - j
    unfold B_mat
    rw [ite_eq_right hkj]
    have hsplit_prod :
        ∏ a ∈ Finset.range k, (1 - PowerSeries.C (b ^ a) * PowerSeries.X) =
        (∏ a ∈ Finset.range (j + 1), (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) *
        (∏ a ∈ Finset.Ico (j + 1) k, (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) := by
      rw [← Finset.prod_union]
      · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro a h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hb' : 1 < b := hb
    have hsimp_prod :
        (∏ a ∈ Finset.range k, (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) *
          qGeomSeries j b * evenSeries H =
        (∏ a ∈ Finset.Ico (j + 1) k, (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) *
          evenSeries H := by
      calc _ = (∏ a ∈ Finset.Ico (j + 1) k, (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) *
              (((∏ a ∈ Finset.range (j + 1), (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) *
                qGeomSeries j b) * evenSeries H) := by rw [hsplit_prod]; ring
        _ = _ := by rw [prod_one_sub_mul_qGeomSeries j hb', one_mul]
    rw [hsimp_prod]
    -- Show coeff (m - j) of (∏_{a ∈ Ico (j+1) k} (1 - C(b^a)*X)) * evenSeries H is 0
    have hpoly_deg : ∀ (S : Finset ℕ) (d : ℕ), S.card < d →
        PowerSeries.coeff d (∏ a ∈ S, (1 - PowerSeries.C (b ^ a) * PowerSeries.X)) = 0 := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        intro d hd
        simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.card_empty] at hd ⊢
        exact ite_eq_right (by omega)
      | insert a s ha ih =>
        intro d hd
        rw [Finset.card_insert_of_notMem ha] at hd
        rw [Finset.prod_insert ha, coeff_one_sub_C_mul_X_mul, ite_eq_right (by omega)]
        rw [ih d (by omega), ih (d - 1) (by omega)]
        ring
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    by_cases hrc : (Finset.Ico (j + 1) k).card < r
    · rw [hpoly_deg _ r hrc, zero_mul]
    · have hcard : (Finset.Ico (j + 1) k).card = k - (j + 1) := Nat.card_Ico (j + 1) k
      have hs_gt : m - k < m - j - r := by omega
      rw [hH_coeff (m - j - r), qBin_of_gt (by omega : 2 * (m - k) + 1 < 2 * (m - j - r))]
      ring

theorem even_PQ_orthogonality {m i k : ℕ} (hk : k ≤ m) {q : ℝ} (hq : 1 < q) :
    ∑ r ∈ Finset.range (m + 1),
      P_mat (2 * m + 1) (2 * i) r q * Q_mat (2 * m + 1) r (2 * k) q =
    if i = k then cardX (2 * m + 1) q / 2 else 0 := by
  have hfull := PQ_orthogonality (n := 2 * m + 1) (i := 2 * i) (j := 2 * k) (by omega) hq
  have hsplit :
      ∑ r ∈ Finset.range (2 * m + 2),
        P_mat (2 * m + 1) (2 * i) r q * Q_mat (2 * m + 1) r (2 * k) q =
      2 * ∑ r ∈ Finset.range (m + 1),
        P_mat (2 * m + 1) (2 * i) r q * Q_mat (2 * m + 1) r (2 * k) q := by
    have hlen : 2 * m + 2 = (m + 1) + (m + 1) := by omega
    rw [hlen, Finset.sum_range_add]
    conv_rhs => rw [two_mul]
    congr 1
    refine Finset.sum_bij (fun r _ => m - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      have hidx : m + 1 + r = (2 * m + 1) - (m - r) := by omega
      rw [hidx, P_mat_symm (by omega : m - r ≤ 2 * m + 1) hq,
          Q_mat_symm (by omega : m - r ≤ 2 * m + 1) hq]
      have he1 : (-1 : ℝ) ^ (2 * i) = 1 := by rw [pow_mul]; norm_num
      have he2 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [he1, he2]; ring
  rw [hsplit] at hfull
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte] at hfull ⊢
    linarith
  · have hne : 2 * i ≠ 2 * k := by omega
    rw [ite_eq_right hne] at hfull
    rw [ite_eq_right hik]
    linarith

theorem BQ_even_eq_half_cardX_C {m j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) {q : ℝ} (hq : 1 < q) :
    ∑ r ∈ Finset.range (m + 1), B_mat m j r q * Q_mat (2 * m + 1) r (2 * k) q =
      (cardX (2 * m + 1) q / 2) * C_mat m j k q := by
  have hrw :
      ∑ r ∈ Finset.range (m + 1), B_mat m j r q * Q_mat (2 * m + 1) r (2 * k) q =
      ∑ r ∈ Finset.range (m + 1),
        (∑ i ∈ Finset.range (m + 1), C_mat m j i q * P_mat (2 * m + 1) (2 * i) r q) *
          Q_mat (2 * m + 1) r (2 * k) q := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [CP_even_eq_B hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hq]
  rw [hrw]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hinner :
      ∑ i ∈ Finset.range (m + 1),
        ∑ r ∈ Finset.range (m + 1),
          C_mat m j i q * (P_mat (2 * m + 1) (2 * i) r q * Q_mat (2 * m + 1) r (2 * k) q) =
      ∑ i ∈ Finset.range (m + 1),
        C_mat m j i q * (if i = k then cardX (2 * m + 1) q / 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, even_PQ_orthogonality hk hq]
  rw [hinner]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro i _ hik; simp [hik]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-! ### 4. Lagrange Interpolation Inverse `M * N = I` & `B_rev = diag(d) * M` -/

/-- Diagonal factor `d_u = b^{m u} / ((q; b)_u (b; b)_u)`. -/
def d_u (m u : ℕ) (q : ℝ) : ℝ :=
  (q ^ 2) ^ (m * u) / (qPoch q (q ^ 2) u * qPoch (q ^ 2) (q ^ 2) u)

/-- Upper-triangular core factor `M_{u, v} = b^{-u v} (b; b)_{v + u} / (b; b)_{v - u}`. -/
def M_mat (u v : ℕ) (q : ℝ) : ℝ :=
  if u ≤ v then
    (q ^ 2) ^ (-(u : ℤ) * (v : ℤ)) * qPoch (q ^ 2) (q ^ 2) (v + u) /
      qPoch (q ^ 2) (q ^ 2) (v - u)
  else 0

/-- Explicit inverse `N_{v, w}` of `M`. -/
def N_mat (v w : ℕ) (q : ℝ) : ℝ :=
  if v ≤ w then
    (-1 : ℝ) ^ (w - v) * (q ^ 2) ^ (Nat.choose (w + 1) 2 + Nat.choose v 2) *
      (1 - (q ^ 2) ^ (2 * v + 1)) /
      (qPoch (q ^ 2) (q ^ 2) (w - v) * qPoch (q ^ 2) (q ^ 2) (v + w + 1))
  else 0

/-- Distinct interpolation nodes `x_r = b^r + b^{-r - 1}` (`b = q^2`). -/
def xNode (r : ℕ) (q : ℝ) : ℝ :=
  (q ^ 2) ^ r + (q ^ 2) ^ (-(r : ℤ) - 1)

lemma d_u_ne_zero (m u : ℕ) {q : ℝ} (hq : 1 < q) : d_u m u q ≠ 0 := by
  have hb : 1 < q ^ 2 := by nlinarith
  unfold d_u
  exact div_ne_zero (pow_ne_zero _ (by positivity))
    (mul_ne_zero (qPoch_odd_ne_zero hq u) (qPoch_self_ne_zero hb u))

theorem B_rev_eq_d_mul_M {m u v : ℕ} (hu : u ≤ m) (hv : v ≤ m) {q : ℝ} (hq : 1 < q) :
    B_mat m (m - u) (m - v) q = d_u m u q * M_mat u v q := by
  have hb : 1 < q ^ 2 := by nlinarith
  have hbne : q ^ 2 ≠ 0 := by positivity
  by_cases huv : u ≤ v
  · unfold B_mat d_u M_mat
    rw [ite_eq_left (by omega : m - v ≤ m - u), ite_eq_left huv]
    have h1 : m - (m - u) = u := by omega
    have h2 : m - (m - v) = v := by omega
    rw [h1, h2, qBin_eq_qPoch_div huv hb]
    have hpoch : qPoch (q ^ 2) (q ^ 2) v * qPoch ((q ^ 2) ^ (v + 1)) (q ^ 2) u =
        qPoch (q ^ 2) (q ^ 2) (v + u) := by
      rw [qPoch_add (q ^ 2) (q ^ 2) v u]
      congr 2
      exact pow_succ' (q ^ 2) v
    have hpow : (q ^ 2) ^ ((m - v) * u) =
        (q ^ 2) ^ (m * u) * (q ^ 2) ^ (-(u : ℤ) * (v : ℤ)) := by
      rw [← zpow_natCast (q ^ 2) ((m - v) * u), ← zpow_natCast (q ^ 2) (m * u), ← zpow_add₀ hbne]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub hv]; push_cast; ring
    have hq1 := qPoch_odd_ne_zero hq u
    have hq2 := qPoch_self_ne_zero hb u
    have hq3 := qPoch_self_ne_zero hb (v - u)
    rw [hpow]
    calc (q ^ 2) ^ (m * u) * (q ^ 2) ^ (-(u : ℤ) * (v : ℤ)) *
          (qPoch (q ^ 2) (q ^ 2) v / (qPoch (q ^ 2) (q ^ 2) u * qPoch (q ^ 2) (q ^ 2) (v - u))) *
          qPoch ((q ^ 2) ^ (v + 1)) (q ^ 2) u / qPoch q (q ^ 2) u
        = (q ^ 2) ^ (m * u) * (q ^ 2) ^ (-(u : ℤ) * (v : ℤ)) *
          (qPoch (q ^ 2) (q ^ 2) v * qPoch ((q ^ 2) ^ (v + 1)) (q ^ 2) u) /
          (qPoch q (q ^ 2) u * qPoch (q ^ 2) (q ^ 2) u * qPoch (q ^ 2) (q ^ 2) (v - u)) := by
          field_simp
      _ = (q ^ 2) ^ (m * u) * (q ^ 2) ^ (-(u : ℤ) * (v : ℤ)) *
          qPoch (q ^ 2) (q ^ 2) (v + u) /
          (qPoch q (q ^ 2) u * qPoch (q ^ 2) (q ^ 2) u * qPoch (q ^ 2) (q ^ 2) (v - u)) := by
          rw [hpoch]
      _ = _ := by field_simp
  · unfold B_mat M_mat
    rw [ite_eq_right (by omega : ¬(m - v ≤ m - u)), ite_eq_right huv, mul_zero]

lemma xNode_sub_factor (v r : ℕ) {q : ℝ} (hq : 1 < q) :
    xNode v q - xNode r q =
      ((q ^ 2) ^ v - (q ^ 2) ^ r) * (1 - (q ^ 2) ^ (-((v + r + 1 : ℕ) : ℤ))) := by
  have hbne : q ^ 2 ≠ 0 := by positivity
  unfold xNode
  have h1 : (q ^ 2) ^ v * (q ^ 2) ^ (-((v + r + 1 : ℕ) : ℤ)) = (q ^ 2) ^ (-(r : ℤ) - 1) := by
    rw [← zpow_natCast (q ^ 2) v, ← zpow_add₀ hbne]; congr 1; push_cast; ring
  have h2 : (q ^ 2) ^ r * (q ^ 2) ^ (-((v + r + 1 : ℕ) : ℤ)) = (q ^ 2) ^ (-(v : ℤ) - 1) := by
    rw [← zpow_natCast (q ^ 2) r, ← zpow_add₀ hbne]; congr 1; push_cast; ring
  linear_combination h1 - h2

lemma xNode_strictMono {q : ℝ} (hq : 1 < q) : StrictMono (fun r => xNode r q) := by
  have hb : 1 < q ^ 2 := by nlinarith
  have hb0 : 0 < q ^ 2 := by positivity
  intro a b hab
  have hdiff := xNode_sub_factor b a hq
  have h1 : 0 < (q ^ 2) ^ b - (q ^ 2) ^ a := sub_pos.mpr (pow_lt_pow_right₀ hb hab)
  have h2 : (q ^ 2) ^ (-((b + a + 1 : ℕ) : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb (by omega))
  nlinarith

lemma prod_qPoch_Ico (b : ℝ) (a c : ℕ) (hac : a ≤ c) (hb : 1 < b) :
    ∏ r ∈ Finset.Ico a c, (1 - b ^ (r + 1)) = qPoch b b c / qPoch b b a := by
  have hsplit : qPoch b b c = qPoch b b a * ∏ r ∈ Finset.Ico a c, (1 - b ^ (r + 1)) := by
    have hlen : c = a + (c - a) := (Nat.add_sub_of_le hac).symm
    conv_lhs => rw [hlen, qPoch_add]
    congr 1
    unfold qPoch
    refine Finset.prod_bij (fun j _ => a + j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro r hr; rw [Finset.mem_Ico] at hr
      exact ⟨r - a, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      have hp : b * b ^ a * b ^ j = b ^ (a + j + 1) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hp]
  rw [hsplit, mul_div_cancel_left₀ _ (qPoch_self_ne_zero hb a)]

theorem MN_mul_node_prod {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) {q : ℝ} (hq : 1 < q) :
    M_mat u v q * N_mat v w q *
      (∏ r ∈ (Finset.Icc u w).erase v, (xNode v q - xNode r q)) =
    (q ^ 2) ^ (-((w - u : ℕ) : ℤ)) := by
  have hb : 1 < q ^ 2 := by nlinarith
  have hbne : q ^ 2 ≠ 0 := by positivity
  set b := q ^ 2
  -- Split (Icc u w).erase v into Ico u v (r < v) and Ioc v w (v < r ≤ w)
  have hset : (Finset.Icc u w).erase v = Finset.Ico u v ∪ Finset.Ioc v w := by
    ext r
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ico u v) (Finset.Ioc v w) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [hset, Finset.prod_union hdisj]
  -- Left product: r ∈ Ico u v (r < v)
  have hleft :
      ∏ r ∈ Finset.Ico u v, (xNode v q - xNode r q) =
      b ^ (-(((v + 1) * (v - u) : ℕ) : ℤ)) *
        qPoch b b (v - u) * (qPoch b b (2 * v) / qPoch b b (v + u)) := by
    have hfactor : ∀ r ∈ Finset.Ico u v,
        xNode v q - xNode r q =
        b ^ (-((v + 1 : ℕ) : ℤ)) * (1 - b ^ (v - r)) * (1 - b ^ (v + r + 1)) := by
      intro r hr
      have hrv : r < v := (Finset.mem_Ico.mp hr).2
      rw [xNode_sub_factor v r hq]
      have ha : b ^ v - b ^ r = b ^ r * (b ^ (v - r) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hrv)]
      have hc : 1 - b ^ (-((v + r + 1 : ℕ) : ℤ)) =
          b ^ (-((v + r + 1 : ℕ) : ℤ)) * (b ^ (v + r + 1) - 1) := by
        rw [mul_sub, mul_one, ← zpow_natCast b (v + r + 1), ← zpow_add₀ hbne, neg_add_cancel, zpow_zero]
      have hp : b ^ r * b ^ (-((v + r + 1 : ℕ) : ℤ)) = b ^ (-((v + 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast b r, ← zpow_add₀ hbne]; congr 1; push_cast; ring
      rw [ha, hc]
      calc b ^ r * (b ^ (v - r) - 1) * (b ^ (-((v + r + 1 : ℕ) : ℤ)) * (b ^ (v + r + 1) - 1))
          = (b ^ r * b ^ (-((v + r + 1 : ℕ) : ℤ))) * (1 - b ^ (v - r)) * (1 - b ^ (v + r + 1)) := by
            ring
        _ = _ := by rw [hp]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hp1 : ∏ _r ∈ Finset.Ico u v, b ^ (-((v + 1 : ℕ) : ℤ)) =
        b ^ (-(((v + 1) * (v - u) : ℕ) : ℤ)) := by
      rw [Finset.prod_const, Nat.card_Ico, ← zpow_natCast, ← zpow_mul]
      congr 1
    have hp2 : ∏ r ∈ Finset.Ico u v, (1 - b ^ (v - r)) = qPoch b b (v - u) := by
      unfold qPoch
      refine Finset.prod_bij (fun r _ => v - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨v - 1 - j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro r hr; rw [Finset.mem_Ico] at hr
        have hpow : b * b ^ (v - 1 - r) = b ^ (v - r) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow]
    have hp3 : ∏ r ∈ Finset.Ico u v, (1 - b ^ (v + r + 1)) =
        qPoch b b (2 * v) / qPoch b b (v + u) := by
      rw [← prod_qPoch_Ico b (v + u) (2 * v) (by omega) hb]
      refine Finset.prod_bij (fun r _ => v + r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
      · intro r₁ _ r₂ _ h; omega
      · intro t ht; rw [Finset.mem_Ico] at ht
        exact ⟨t - v, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro r _; rfl
    rw [hp1, hp2, hp3]
  -- Right product: r ∈ Ioc v w (v < r ≤ w)
  have hright :
      ∏ r ∈ Finset.Ioc v w, (xNode v q - xNode r q) =
      (-1 : ℝ) ^ (w - v) * b ^ (-((Nat.choose (w + 2) 2 - Nat.choose (v + 2) 2 : ℕ) : ℤ)) *
        qPoch b b (w - v) * (qPoch b b (v + w + 1) / qPoch b b (2 * v + 1)) := by
    have hfactor : ∀ r ∈ Finset.Ioc v w,
        xNode v q - xNode r q =
        ((-1 : ℝ) * b ^ (-((r + 1 : ℕ) : ℤ))) * (1 - b ^ (r - v)) * (1 - b ^ (v + r + 1)) := by
      intro r hr
      have hvr : v < r := (Finset.mem_Ioc.mp hr).1
      rw [xNode_sub_factor v r hq]
      have ha : b ^ v - b ^ r = -(b ^ v * (b ^ (r - v) - 1)) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hvr)]; ring
      have hc : 1 - b ^ (-((v + r + 1 : ℕ) : ℤ)) =
          b ^ (-((v + r + 1 : ℕ) : ℤ)) * (b ^ (v + r + 1) - 1) := by
        rw [mul_sub, mul_one, ← zpow_natCast b (v + r + 1), ← zpow_add₀ hbne, neg_add_cancel, zpow_zero]
      have hp : b ^ v * b ^ (-((v + r + 1 : ℕ) : ℤ)) = b ^ (-((r + 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast b v, ← zpow_add₀ hbne]; congr 1; push_cast; ring
      rw [ha, hc]
      calc -(b ^ v * (b ^ (r - v) - 1)) * (b ^ (-((v + r + 1 : ℕ) : ℤ)) * (b ^ (v + r + 1) - 1))
          = ((-1 : ℝ) * (b ^ v * b ^ (-((v + r + 1 : ℕ) : ℤ)))) *
              (1 - b ^ (r - v)) * (1 - b ^ (v + r + 1)) := by ring
        _ = _ := by rw [hp]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib]
    have hp0 : ∏ _r ∈ Finset.Ioc v w, (-1 : ℝ) = (-1 : ℝ) ^ (w - v) := by
      rw [Finset.prod_const, Nat.card_Ioc]
    have hp1 : ∏ r ∈ Finset.Ioc v w, b ^ (-((r + 1 : ℕ) : ℤ)) =
        b ^ (-((Nat.choose (w + 2) 2 - Nat.choose (v + 2) 2 : ℕ) : ℤ)) := by
      have hsum_nat : ∑ r ∈ Finset.Ioc v w, (r + 1) =
          Nat.choose (w + 2) 2 - Nat.choose (v + 2) 2 := by
        clear hleft hfactor hp0 huv hset hdisj
        induction w, hvw using Nat.le_induction with
        | base => simp
        | succ w hvw' ih =>
          have hIoc : Finset.Ioc v (w + 1) = insert (w + 1) (Finset.Ioc v w) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc, Finset.sum_insert (by simp), ih]
          have hch1 : Nat.choose (w + 1 + 2) 2 = Nat.choose (w + 2) 2 + (w + 2) := by
            have h3 : w + 1 + 2 = (w + 2) + 1 := by omega
            rw [h3, Nat.choose_succ_succ, Nat.choose_one_right]
            change (w + 2) + Nat.choose (w + 2) 2 = Nat.choose (w + 2) 2 + (w + 2)
            omega
          have hmono : Nat.choose (v + 2) 2 ≤ Nat.choose (w + 2) 2 :=
            Nat.choose_le_choose 2 (by omega)
          omega
      have hprod_z : ∀ (S : Finset ℕ), ∏ r ∈ S, b ^ (-((r + 1 : ℕ) : ℤ)) =
          b ^ (-((∑ r ∈ S, (r + 1) : ℕ) : ℤ)) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ihs, ← zpow_add₀ hbne]
          congr 1; push_cast; ring
      rw [hprod_z, hsum_nat]
    have hp2 : ∏ r ∈ Finset.Ioc v w, (1 - b ^ (r - v)) = qPoch b b (w - v) := by
      unfold qPoch
      refine Finset.prod_bij (fun r _ => r - v - 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ioc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ioc] at hr₁ hr₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨v + 1 + j, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro r hr; rw [Finset.mem_Ioc] at hr
        have hpow : b * b ^ (r - v - 1) = b ^ (r - v) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow]
    have hp3 : ∏ r ∈ Finset.Ioc v w, (1 - b ^ (v + r + 1)) =
        qPoch b b (v + w + 1) / qPoch b b (2 * v + 1) := by
      rw [← prod_qPoch_Ico b (2 * v + 1) (v + w + 1) (by omega) hb]
      refine Finset.prod_bij (fun r _ => v + r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ioc] at hr; rw [Finset.mem_Ico]; omega
      · intro r₁ _ r₂ _ h; omega
      · intro t ht; rw [Finset.mem_Ico] at ht
        exact ⟨t - v, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro r _; rfl
    rw [hp0, hp1, hp2, hp3]
  -- Assemble M * N * hleft * hright
  rw [hleft, hright]
  unfold M_mat N_mat
  rw [ite_eq_left huv, ite_eq_left hvw]
  have h2v_succ : qPoch b b (2 * v + 1) = qPoch b b (2 * v) * (1 - b ^ (2 * v + 1)) := by
    rw [qPoch_succ, ← pow_succ']
  have h1m2v : (1 : ℝ) - b ^ (2 * v + 1) ≠ 0 := by
    have := one_lt_pow₀ hb (by omega : 2 * v + 1 ≠ 0); linarith
  have hne1 := qPoch_self_ne_zero hb (v - u)
  have hne2 := qPoch_self_ne_zero hb (v + u)
  have hne3 := qPoch_self_ne_zero hb (w - v)
  have hne4 := qPoch_self_ne_zero hb (v + w + 1)
  have hne5 := qPoch_self_ne_zero hb (2 * v)
  have hsign : (-1 : ℝ) ^ (w - v) * (-1 : ℝ) ^ (w - v) = 1 := by
    rw [← mul_pow]; norm_num
  have hexp :
      b ^ (-(u : ℤ) * (v : ℤ)) * b ^ (Nat.choose (w + 1) 2 + Nat.choose v 2) *
        b ^ (-(((v + 1) * (v - u) : ℕ) : ℤ)) *
        b ^ (-((Nat.choose (w + 2) 2 - Nat.choose (v + 2) 2 : ℕ) : ℤ)) =
      b ^ (-((w - u : ℕ) : ℤ)) := by
    rw [← zpow_natCast b (Nat.choose (w + 1) 2 + Nat.choose v 2),
        ← zpow_add₀ hbne, ← zpow_add₀ hbne, ← zpow_add₀ hbne]
    congr 1
    have hmono : Nat.choose (v + 2) 2 ≤ Nat.choose (w + 2) 2 :=
      Nat.choose_le_choose 2 (by omega)
    rw [Nat.cast_sub hmono, Nat.cast_sub (le_trans huv hvw)]
    have hch_w : (Nat.choose (w + 2) 2 : ℤ) = (Nat.choose (w + 1) 2 : ℤ) + ((w : ℤ) + 1) := by
      have hnat : Nat.choose (w + 2) 2 = Nat.choose (w + 1) 2 + (w + 1) := by
        simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      exact_mod_cast hnat
    have hch_v : (Nat.choose (v + 2) 2 : ℤ) = (Nat.choose v 2 : ℤ) + (2 * (v : ℤ) + 1) := by
      have h1 : Nat.choose (v + 1) 2 = Nat.choose v 2 + v := by
        simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have h2 : Nat.choose (v + 2) 2 = Nat.choose (v + 1) 2 + (v + 1) := by
        simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hnat : Nat.choose (v + 2) 2 = Nat.choose v 2 + (2 * v + 1) := by omega
      exact_mod_cast hnat
    have h2v_ch : (2 : ℤ) * (Nat.choose v 2 : ℤ) = (v : ℤ) * ((v : ℤ) - 1) := by
      cases v with
      | zero => simp
      | succ v =>
        have hnat : 2 * Nat.choose (v + 1) 2 = (v + 1) * v := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (v + 1)).two_dvd
        have hint : ((2 * Nat.choose (v + 1) 2 : ℕ) : ℤ) = (((v + 1) * v : ℕ) : ℤ) :=
          congrArg Nat.cast hnat
        push_cast at hint ⊢
        linarith
    have hsub_vu : ((v - u : ℕ) : ℤ) = (v : ℤ) - (u : ℤ) := Nat.cast_sub huv
    rw [Nat.cast_add, Nat.cast_mul, hsub_vu, hch_w, hch_v]
    push_cast
    linear_combination h2v_ch
  dsimp only [b] at h2v_succ h1m2v hne1 hne2 hne3 hne4 hne5 hexp ⊢
  rw [h2v_succ]
  calc (q ^ 2) ^ (-(u : ℤ) * (v : ℤ)) * qPoch (q ^ 2) (q ^ 2) (v + u) /
          qPoch (q ^ 2) (q ^ 2) (v - u) *
        ((-1 : ℝ) ^ (w - v) * (q ^ 2) ^ ((w + 1).choose 2 + v.choose 2) *
          (1 - (q ^ 2) ^ (2 * v + 1)) /
          (qPoch (q ^ 2) (q ^ 2) (w - v) * qPoch (q ^ 2) (q ^ 2) (v + w + 1))) *
        ((q ^ 2) ^ (-(((v + 1) * (v - u) : ℕ) : ℤ)) * qPoch (q ^ 2) (q ^ 2) (v - u) *
          (qPoch (q ^ 2) (q ^ 2) (2 * v) / qPoch (q ^ 2) (q ^ 2) (v + u)) *
        ((-1 : ℝ) ^ (w - v) * (q ^ 2) ^ (-(((w + 2).choose 2 - (v + 2).choose 2 : ℕ) : ℤ)) *
          qPoch (q ^ 2) (q ^ 2) (w - v) *
          (qPoch (q ^ 2) (q ^ 2) (v + w + 1) /
            (qPoch (q ^ 2) (q ^ 2) (2 * v) * (1 - (q ^ 2) ^ (2 * v + 1))))))
      = ((-1 : ℝ) ^ (w - v) * (-1 : ℝ) ^ (w - v)) *
        ((q ^ 2) ^ (-(u : ℤ) * (v : ℤ)) * (q ^ 2) ^ ((w + 1).choose 2 + v.choose 2) *
          (q ^ 2) ^ (-(((v + 1) * (v - u) : ℕ) : ℤ)) *
          (q ^ 2) ^ (-(((w + 2).choose 2 - (v + 2).choose 2 : ℕ) : ℤ))) := by
        field_simp
    _ = (q ^ 2) ^ (-((w - u : ℕ) : ℤ)) := by rw [hsign, one_mul, hexp]

private lemma coeff_finset_sum_poly {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℝ) (d : ℕ) :
    (∑ k ∈ S, f k).coeff d = ∑ k ∈ S, (f k).coeff d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

theorem lagrange_inv_prod_sum_zero {u w : ℕ} (huw : u < w) {f : ℕ → ℝ} (hf : StrictMono f) :
    ∑ v ∈ Finset.Icc u w, (∏ r ∈ (Finset.Icc u w).erase v, (f v - f r))⁻¹ = 0 := by
  let S := Finset.Icc u w
  let deg := w - u
  have hScard : S.card = deg + 1 := by
    dsimp only [S, deg]; rw [Nat.card_Icc]; omega
  let P : Polynomial ℝ :=
    (∑ v ∈ S,
      Polynomial.C (∏ r ∈ S.erase v, (f v - f r))⁻¹ *
        ∏ r ∈ S.erase v, (Polynomial.X - Polynomial.C (f r))) - 1
  -- Step 1: P vanishes at f(u + i) for every i : Fin (deg + 1)
  have heval : ∀ i : Fin (deg + 1), P.eval (f (u + i.val)) = 0 := by
    intro i
    have hmem : u + i.val ∈ S := Finset.mem_Icc.mpr (by omega)
    have hsum_eval :
        (∑ v ∈ S,
          Polynomial.C (∏ r ∈ S.erase v, (f v - f r))⁻¹ *
            ∏ r ∈ S.erase v, (Polynomial.X - Polynomial.C (f r))).eval (f (u + i.val)) =
        ∑ v ∈ S,
          (∏ r ∈ S.erase v, (f v - f r))⁻¹ *
            ∏ r ∈ S.erase v, (f (u + i.val) - f r) := by
      change (Polynomial.evalRingHom (f (u + i.val))) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, map_prod]
      simp [Polynomial.evalRingHom]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_one]
    rw [hsum_eval, Finset.sum_eq_single (u + i.val)]
    · have hne : ∏ r ∈ S.erase (u + i.val), (f (u + i.val) - f r) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro r hr
        have hneq : r ≠ u + i.val := (Finset.mem_erase.mp hr).1
        exact sub_ne_zero.mpr (hf.injective.ne hneq.symm)
      rw [inv_mul_cancel₀ hne, sub_self]
    · intro v hv hne
      have hin : u + i.val ∈ S.erase v := Finset.mem_erase.mpr ⟨hne.symm, hmem⟩
      have hzero : ∏ r ∈ S.erase v, (f (u + i.val) - f r) = 0 :=
        Finset.prod_eq_zero hin (sub_self _)
      rw [hzero, mul_zero]
    · intro hnot; exact absurd hmem hnot
  -- Step 2: natDegree P ≤ deg < deg + 1
  have hprod_monic : ∀ v ∈ S,
      (∏ r ∈ S.erase v, (Polynomial.X - Polynomial.C (f r))).Monic ∧
      (∏ r ∈ S.erase v, (Polynomial.X - Polynomial.C (f r))).natDegree = deg := by
    intro v hv
    refine ⟨Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _, ?_⟩
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hv, hScard]
    omega
  have hdeg : P.natDegree < Fintype.card (Fin (deg + 1)) := by
    rw [Fintype.card_fin]
    have hsum_deg :
        (∑ v ∈ S,
          Polynomial.C (∏ r ∈ S.erase v, (f v - f r))⁻¹ *
            ∏ r ∈ S.erase v, (Polynomial.X - Polynomial.C (f r))).natDegree ≤ deg := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun v hv => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [(hprod_monic v hv).2]
    have hP_le : P.natDegree ≤ deg := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_one, max_le_iff]
      exact ⟨hsum_deg, Nat.zero_le _⟩
    omega
  -- Step 3: P = 0 by Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
  have hinj : Function.Injective (fun i : Fin (deg + 1) => f (u + i.val)) := by
    intro i j h
    have := hf.injective h
    exact Fin.ext (by omega)
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj heval hdeg
  -- Step 4: Extract [X^deg] of P = 0 (since deg = w - u ≥ 1, coeff deg 1 = 0)
  have hc := congr_arg (fun p : Polynomial ℝ => p.coeff deg) hP0
  simp only [P, Polynomial.coeff_sub, Polynomial.coeff_zero, Polynomial.coeff_one,
    ite_eq_right (by omega : deg ≠ 0), sub_zero] at hc
  rw [coeff_finset_sum_poly] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Polynomial.coeff_C_mul]
  have hm := (hprod_monic v hv).1
  have hd := (hprod_monic v hv).2
  have hlc : (∏ r ∈ S.erase v, (Polynomial.X - Polynomial.C (f r))).coeff deg = 1 := by
    rw [← hd]; exact hm.leadingCoeff
  rw [hlc, mul_one]

theorem MN_eq_identity (m u w : ℕ) (hu : u ≤ m) (hw : w ≤ m) {q : ℝ} (hq : 1 < q) :
    ∑ v ∈ Finset.range (m + 1), M_mat u v q * N_mat v w q = if u = w then 1 else 0 := by
  by_cases huw : u = w
  · subst huw
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single u]
    · have h := MN_mul_node_prod (u := u) (v := u) (w := u) le_rfl le_rfl hq
      have herase : (Finset.Icc u u).erase u = ∅ := by simp
      rw [herase, Finset.prod_empty, mul_one, Nat.sub_self, Nat.cast_zero, neg_zero, zpow_zero] at h
      exact h
    · intro v _ hvu
      by_cases huv : u ≤ v
      · simp [N_mat, show ¬(v ≤ u) by omega]
      · simp [M_mat, huv]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right huw]
    by_cases hlt : u < w
    · have hsub :
          ∑ v ∈ Finset.range (m + 1), M_mat u v q * N_mat v w q =
          ∑ v ∈ Finset.Icc u w, M_mat u v q * N_mat v w q := by
        symm
        refine Finset.sum_subset (fun v hv => Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hv; omega)) ?_
        intro v hv hnot
        rw [Finset.mem_range] at hv
        rw [Finset.mem_Icc] at hnot
        by_cases huv : u ≤ v
        · simp [N_mat, show ¬(v ≤ w) by omega]
        · simp [M_mat, huv]
      rw [hsub]
      have hterm : ∀ v ∈ Finset.Icc u w,
          M_mat u v q * N_mat v w q =
          (q ^ 2) ^ (-((w - u : ℕ) : ℤ)) *
            (∏ r ∈ (Finset.Icc u w).erase v, (xNode v q - xNode r q))⁻¹ := by
        intro v hv
        have ⟨huv, hvw⟩ := Finset.mem_Icc.mp hv
        have hprod_ne : ∏ r ∈ (Finset.Icc u w).erase v, (xNode v q - xNode r q) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro r hr
          exact sub_ne_zero.mpr ((xNode_strictMono hq).injective.ne (Finset.mem_erase.mp hr).1.symm)
        have h := MN_mul_node_prod huv hvw hq
        rw [← h, mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          lagrange_inv_prod_sum_zero hlt (xNode_strictMono hq), mul_zero]
    · refine Finset.sum_eq_zero fun v _ => ?_
      by_cases huv : u ≤ v
      · simp [N_mat, show ¬(v ≤ w) by omega]
      · simp [M_mat, huv]

theorem NM_eq_identity (m u w : ℕ) (hu : u ≤ m) (hw : w ≤ m) {q : ℝ} (hq : 1 < q) :
    ∑ v ∈ Finset.range (m + 1), N_mat u v q * M_mat v w q = if u = w then 1 else 0 := by
  let MM : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => M_mat i.val j.val q
  let NM : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => N_mat i.val j.val q
  have hMN : MM * NM = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [MM, NM, Matrix.of_apply,
      Fin.sum_univ_eq_sum_range (fun v => M_mat i.val v q * N_mat v j.val q)]
    rw [MN_eq_identity m i.val j.val (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hq]
    by_cases hij : i = j
    · subst hij; simp
    · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, this]
  have hNM : NM * MM = 1 := mul_eq_one_comm.mp hMN
  have hentry := congr_fun (congr_fun hNM ⟨u, Nat.lt_succ_of_le hu⟩) ⟨w, Nat.lt_succ_of_le hw⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simp only [MM, NM, Matrix.of_apply,
    Fin.sum_univ_eq_sum_range (fun v => N_mat u v q * M_mat v w q)] at hentry
  by_cases huw : u = w
  · subst huw; simpa using hentry
  · have hne : (⟨u, Nat.lt_succ_of_le hu⟩ : Fin (m + 1)) ≠ ⟨w, Nat.lt_succ_of_le hw⟩ := by
      intro h; exact huw (congr_arg Fin.val h)
    simpa [huw, hne] using hentry

/-- Inversion of `B Q^{even} = (|X|/2) C`: expresses `Q_{m - v}(2k)` via `N_mat`, `d_u`, `C_mat`. -/
theorem Q_even_from_N_C {m v k : ℕ} (hv : v ≤ m) (hk : k ≤ m) {q : ℝ} (hq : 1 < q) :
    Q_mat (2 * m + 1) (m - v) (2 * k) q =
      (cardX (2 * m + 1) q / 2) *
        ∑ u ∈ Finset.range (m + 1), (N_mat v u q / d_u m u q) * C_mat m (m - u) k q := by
  have hsum :
      ∑ u ∈ Finset.range (m + 1), (N_mat v u q / d_u m u q) *
        ((cardX (2 * m + 1) q / 2) * C_mat m (m - u) k q) =
      ∑ r ∈ Finset.range (m + 1),
        (∑ u ∈ Finset.range (m + 1), N_mat v u q * M_mat u r q) *
          Q_mat (2 * m + 1) (m - r) (2 * k) q := by
    have hrw : ∀ u ∈ Finset.range (m + 1),
        (N_mat v u q / d_u m u q) * ((cardX (2 * m + 1) q / 2) * C_mat m (m - u) k q) =
        ∑ r ∈ Finset.range (m + 1),
          (N_mat v u q * M_mat u r q) * Q_mat (2 * m + 1) (m - r) (2 * k) q := by
      intro u hu
      have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [← BQ_even_eq_half_cardX_C (by omega : m - u ≤ m) hk hq]
      have hflip :
          ∑ r ∈ Finset.range (m + 1), B_mat m (m - u) r q * Q_mat (2 * m + 1) r (2 * k) q =
          ∑ r ∈ Finset.range (m + 1),
            B_mat m (m - u) (m - r) q * Q_mat (2 * m + 1) (m - r) (2 * k) q := by
        refine Finset.sum_bij (fun r _ => m - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr; rw [Finset.mem_range] at hr; rw [Nat.sub_sub_self (by omega)]
      rw [hflip, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [B_rev_eq_d_mul_M hum hrm hq]
      have hd : d_u m u q ≠ 0 := d_u_ne_zero m u hq
      field_simp
    rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
  have hcollapse :
      ∑ r ∈ Finset.range (m + 1),
        (∑ u ∈ Finset.range (m + 1), N_mat v u q * M_mat u r q) *
          Q_mat (2 * m + 1) (m - r) (2 * k) q =
      Q_mat (2 * m + 1) (m - v) (2 * k) q := by
    rw [Finset.sum_eq_single v]
    · rw [NM_eq_identity m v v hv hv hq, ite_eq_left rfl, one_mul]
    · intro r hr hrv
      rw [NM_eq_identity m v r hv (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hq,
          ite_eq_right hrv.symm, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [← hcollapse, ← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

/-! ### 5. Self-Contained Dual Feasible Vector `dualVec` & Upper Bound -/

/-- Closed-form dual feasible vector `y*` for odd `n = 2m + 1` and odd `d = 2δ - 1`
    with `t_gap = (n - d) / 2 = m - δ + 1`. -/
def dualVec (n d : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  if d = 1 then
    if k ≤ n then 1 else 0
  else
    let m := (n - 1) / 2
    let t_gap := (n - d) / 2
    if k ≤ t_gap then B_mat m t_gap k q / B_mat m t_gap 0 q
    else if n - t_gap ≤ k ∧ k ≤ n then B_mat m t_gap (n - k) q / B_mat m t_gap 0 q
    else 0

lemma dualVec_symm {m δ k : ℕ} (hδ1 : 1 ≤ δ) (hδm : δ ≤ m + 1) (hk : k ≤ 2 * m + 1) (q : ℝ) :
    dualVec (2 * m + 1) (2 * δ - 1) q (2 * m + 1 - k) =
      dualVec (2 * m + 1) (2 * δ - 1) q k := by
  unfold dualVec
  dsimp only
  by_cases hd1 : 2 * δ - 1 = 1
  · simp [hd1, hk]
  · simp only [hd1, ↓reduceIte]
    have htg : (2 * m + 1 - (2 * δ - 1)) / 2 = m + 1 - δ := by omega
    have hm' : (2 * m + 1 - 1) / 2 = m := by omega
    rw [htg, hm']
    by_cases h1 : k ≤ m + 1 - δ
    · rw [ite_eq_right (by omega : ¬(2 * m + 1 - k ≤ m + 1 - δ)),
          ite_eq_left (by omega : 2 * m + 1 - (m + 1 - δ) ≤ 2 * m + 1 - k ∧ 2 * m + 1 - k ≤ 2 * m + 1),
          ite_eq_left h1, Nat.sub_sub_self hk]
    · by_cases h2 : 2 * m + 1 - (m + 1 - δ) ≤ k
      · rw [ite_eq_left (by omega : 2 * m + 1 - k ≤ m + 1 - δ),
            ite_eq_right h1, ite_eq_left ⟨h2, hk⟩]
      · rw [ite_eq_right (by omega : ¬(2 * m + 1 - k ≤ m + 1 - δ)),
            ite_eq_right (by omega : ¬(2 * m + 1 - (m + 1 - δ) ≤ 2 * m + 1 - k ∧ 2 * m + 1 - k ≤ 2 * m + 1)),
            ite_eq_right h1, ite_eq_right (by omega)]

lemma sum_symm_Q_odd {m j : ℕ} (hj : 2 * j + 1 ≤ 2 * m + 1) {q : ℝ} (hq : 1 < q)
    {y : ℕ → ℝ} (hsym : ∀ k ≤ 2 * m + 1, y (2 * m + 1 - k) = y k) :
    ∑ k ∈ Finset.range (2 * m + 2), y k * Q_mat (2 * m + 1) k (2 * j + 1) q = 0 := by
  have hlen : 2 * m + 2 = (m + 1) + (m + 1) := by omega
  rw [hlen, Finset.sum_range_add]
  have hsecond :
      ∑ k ∈ Finset.range (m + 1), y (m + 1 + k) * Q_mat (2 * m + 1) (m + 1 + k) (2 * j + 1) q =
      -(∑ k ∈ Finset.range (m + 1), y k * Q_mat (2 * m + 1) k (2 * j + 1) q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hidx : m + 1 + k = (2 * m + 1) - (m - k) := by omega
      rw [hidx, hsym (m - k) (by omega), Q_mat_symm (by omega : m - k ≤ 2 * m + 1) hq]
      have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hodd]; ring
  rw [hsecond, add_neg_cancel]

lemma sum_symm_Q_even {m j : ℕ} {q : ℝ} (hq : 1 < q)
    {y : ℕ → ℝ} (hsym : ∀ k ≤ 2 * m + 1, y (2 * m + 1 - k) = y k) :
    ∑ k ∈ Finset.range (2 * m + 2), y k * Q_mat (2 * m + 1) k (2 * j) q =
      2 * ∑ k ∈ Finset.range (m + 1), y k * Q_mat (2 * m + 1) k (2 * j) q := by
  have hlen : 2 * m + 2 = (m + 1) + (m + 1) := by omega
  rw [hlen, Finset.sum_range_add]
  conv_rhs => rw [two_mul]
  congr 1
  refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hidx : m + 1 + k = (2 * m + 1) - (m - k) := by omega
    rw [hidx, hsym (m - k) (by omega), Q_mat_symm (by omega : m - k ≤ 2 * m + 1) hq]
    have heven : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    rw [heven]; ring

lemma dualVec_Q_even_eq {m δ j : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m + 1) (hj : j ≤ m)
    {q : ℝ} (hq : 1 < q) :
    ∑ k ∈ Finset.range (2 * m + 2),
      dualVec (2 * m + 1) (2 * δ - 1) q k * Q_mat (2 * m + 1) k (2 * j) q =
    (cardX (2 * m + 1) q / B_mat m (m + 1 - δ) 0 q) * C_mat m (m + 1 - δ) j q := by
  have htg_le : m + 1 - δ ≤ m := by omega
  have hd1 : 2 * δ - 1 ≠ 1 := by omega
  rw [sum_symm_Q_even hq (fun k hk => dualVec_symm (by omega) hδm hk q)]
  have hB0 : B_mat m (m + 1 - δ) 0 q ≠ 0 := ne_of_gt (B_mat_pos (Nat.zero_le _) htg_le hq)
  have hsum :
      ∑ k ∈ Finset.range (m + 1),
        dualVec (2 * m + 1) (2 * δ - 1) q k * Q_mat (2 * m + 1) k (2 * j) q =
      (1 / B_mat m (m + 1 - δ) 0 q) *
        ∑ k ∈ Finset.range (m + 1), B_mat m (m + 1 - δ) k q * Q_mat (2 * m + 1) k (2 * j) q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold dualVec
    dsimp only
    rw [ite_eq_right hd1]
    have htg : (2 * m + 1 - (2 * δ - 1)) / 2 = m + 1 - δ := by omega
    have hm' : (2 * m + 1 - 1) / 2 = m := by omega
    rw [htg, hm']
    by_cases hkt : k ≤ m + 1 - δ
    · rw [ite_eq_left hkt]; ring
    · have hgap : ¬(2 * m + 1 - (m + 1 - δ) ≤ k ∧ k ≤ 2 * m + 1) := by omega
      rw [ite_eq_right hkt, ite_eq_right hgap, zero_mul]
      simp [B_mat, hkt]
  rw [hsum, BQ_even_eq_half_cardX_C htg_le hj hq]
  field_simp

theorem dualVec_feasible {m δ : ℕ} (hδ1 : 1 ≤ δ) (hδm : δ ≤ m + 1) {q : ℝ} (hq : 1 < q) :
    IsDualFeasible (2 * m + 1) (2 * δ - 1) q (dualVec (2 * m + 1) (2 * δ - 1) q) := by
  by_cases hδeq1 : δ = 1
  · subst hδeq1
    refine ⟨?_, ?_, ?_⟩
    · simp [dualVec]
    · intro k hk; simp [dualVec, hk]
    · intro i hi1 hin
      have hsum :
          ∑ k ∈ Finset.range (2 * m + 2),
            dualVec (2 * m + 1) 1 q k * Q_mat (2 * m + 1) k i q =
          ∑ k ∈ Finset.range (2 * m + 2),
            P_mat (2 * m + 1) 0 k q * Q_mat (2 * m + 1) k i q := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [dualVec, hk']
      rw [hsum, PQ_orthogonality hin hq, ite_eq_right (by omega : 0 ≠ i)]
  · have hδ2 : 2 ≤ δ := by omega
    have hd1 : 2 * δ - 1 ≠ 1 := by omega
    have htg_le : m + 1 - δ ≤ m := by omega
    have hB0_pos : 0 < B_mat m (m + 1 - δ) 0 q := B_mat_pos (Nat.zero_le _) htg_le hq
    refine ⟨?_, ?_, ?_⟩
    · unfold dualVec
      dsimp only
      rw [ite_eq_right hd1]
      have htg : (2 * m + 1 - (2 * δ - 1)) / 2 = m + 1 - δ := by omega
      have hm' : (2 * m + 1 - 1) / 2 = m := by omega
      rw [htg, hm', ite_eq_left (Nat.zero_le _), div_self (ne_of_gt hB0_pos)]
    · intro k hk
      unfold dualVec
      dsimp only
      rw [ite_eq_right hd1]
      have htg : (2 * m + 1 - (2 * δ - 1)) / 2 = m + 1 - δ := by omega
      have hm' : (2 * m + 1 - 1) / 2 = m := by omega
      rw [htg, hm']
      split_ifs
      · exact div_nonneg (B_mat_nonneg m (m + 1 - δ) k htg_le hq) (le_of_lt hB0_pos)
      · exact div_nonneg (B_mat_nonneg m (m + 1 - δ) (2 * m + 1 - k) htg_le hq) (le_of_lt hB0_pos)
      · exact le_rfl
    · intro i hid hin
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h2j : j + j = 2 * j := by omega
        rw [h2j]
        rw [dualVec_Q_even_eq hδ2 hδm (by omega : j ≤ m) hq]
        have hC0 : C_mat m (m + 1 - δ) j q = 0 := by
          unfold C_mat; exact qBin_of_gt (by omega : m - j < m + 1 - δ) (q ^ 2)
        rw [hC0, mul_zero]
      · rw [sum_symm_Q_odd hin hq (fun k hk => dualVec_symm hδ1 hδm hk q)]

theorem dualVec_obj {m δ : ℕ} (hδ1 : 1 ≤ δ) (hδm : δ ≤ m + 1) {q : ℝ} (hq : 1 < q) :
    dualObj (2 * m + 1) q (dualVec (2 * m + 1) (2 * δ - 1) q) = twoBeta (2 * m + 1) δ q := by
  have hobj_eq :
      dualObj (2 * m + 1) q (dualVec (2 * m + 1) (2 * δ - 1) q) =
      ∑ k ∈ Finset.range (2 * m + 2),
        dualVec (2 * m + 1) (2 * δ - 1) q k * Q_mat (2 * m + 1) k 0 q := by
    unfold dualObj
    refine Finset.sum_congr rfl fun k _ => by rw [Q_mat_k_zero]; ring
  rw [hobj_eq, twoBeta_eq_cardX_prod hδ1 hδm hq]
  by_cases hδeq1 : δ = 1
  · subst hδeq1
    simp only [Nat.sub_self, Finset.range_zero, Finset.prod_empty, mul_one]
    have hsum :
        ∑ k ∈ Finset.range (2 * m + 2),
          dualVec (2 * m + 1) 1 q k * Q_mat (2 * m + 1) k 0 q =
        ∑ k ∈ Finset.range (2 * m + 2),
          P_mat (2 * m + 1) 0 k q * Q_mat (2 * m + 1) k 0 q := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [dualVec, hk']
    rw [hsum, PQ_orthogonality (Nat.zero_le _) hq, ite_eq_left rfl]
  · have hδ2 : 2 ≤ δ := by omega
    have h0 := dualVec_Q_even_eq hδ2 hδm (Nat.zero_le m) hq
    simp only [mul_zero] at h0
    rw [h0]
    have hb : 1 < q ^ 2 := by nlinarith
    have htg_le : m + 1 - δ ≤ m := by omega
    have hB0 : B_mat m (m + 1 - δ) 0 q =
        qBin m (δ - 1) (q ^ 2) * qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) /
          qPoch q (q ^ 2) (δ - 1) := by
      unfold B_mat
      rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero, zero_mul, pow_zero, one_mul]
      have hsub : m - (m + 1 - δ) = δ - 1 := by omega
      rw [hsub]
    have hC0 : C_mat m (m + 1 - δ) 0 q = qBin m (δ - 1) (q ^ 2) := by
      unfold C_mat
      rw [Nat.sub_zero, ← qBin_symm (by omega : δ - 1 ≤ m) hb]
      congr 1; omega
    have hqb_ne : qBin m (δ - 1) (q ^ 2) ≠ 0 := ne_of_gt (qBin_pos (by omega) hb)
    have hnum_ne : qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) ≠ 0 := by
      refine qPoch_ne_zero fun j _ => ne_of_gt ?_
      have h1 : 1 < (q ^ 2) ^ (m + 1) := one_lt_pow₀ hb (by omega)
      have h2 : 1 ≤ (q ^ 2) ^ j := one_le_pow₀ (le_of_lt hb)
      nlinarith
    have hden_ne : qPoch q (q ^ 2) (δ - 1) ≠ 0 := qPoch_odd_ne_zero hq (δ - 1)
    have hratio :
        qPoch q (q ^ 2) (δ - 1) / qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) =
        ∏ i ∈ Finset.range (δ - 1), (q ^ (2 * i + 1) - 1) / (q ^ (2 * m + 2 * i + 2) - 1) := by
      unfold qPoch
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hp1 : q * (q ^ 2) ^ i = q ^ (2 * i + 1) := by
        rw [← pow_mul, ← pow_succ']
      have hp2 : (q ^ 2) ^ (m + 1) * (q ^ 2) ^ i = q ^ (2 * m + 2 * i + 2) := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      rw [hp1, hp2]
      have hlt : 1 < q ^ (2 * m + 2 * i + 2) := one_lt_pow₀ hq (by omega)
      have hne2 : q ^ (2 * m + 2 * i + 2) - 1 ≠ 0 := by linarith
      have hne2' : (1 : ℝ) - q ^ (2 * m + 2 * i + 2) ≠ 0 := by linarith
      field_simp; ring
    rw [hB0, hC0, ← hratio]
    field_simp

theorem primalObj_le_twoBeta {m δ : ℕ} (hδ1 : 1 ≤ δ) (hδm : δ ≤ m + 1) {q : ℝ} (hq : 1 < q)
    {x : ℕ → ℝ} (hx : IsPrimalFeasible (2 * m + 1) (2 * δ - 1) q x) :
    primalObj (2 * m + 1) x ≤ twoBeta (2 * m + 1) δ q := by
  rw [← dualVec_obj hδ1 hδm hq]
  exact delsarte_weak_duality hq hx (dualVec_feasible hδ1 hδm hq)

end

end DnOddLP
