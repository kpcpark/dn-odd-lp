import DnOddLP.Primal

/-!
# DnOddLP.Bounds: Analytic Sandwich Bounds & Primal Dual-Nonnegativity

Primary source:
- Kai-Uwe Schmidt & Charlene Weiß, *"The linear programming optimum for packings in classical
  association schemes"*, `arXiv:2508.12806v2` (27 Mar 2026), §3.

This module proves for all real `q ≥ 2`, `2 ≤ δ ≤ m` (so `n = 2m + 1 ≥ 5`, `3 ≤ d = 2δ - 1 ≤ n - 2`):
1. Finite Weierstrass product inequality and `L_0(2m + 1, r) ∈ (1, 6/5)` (`L0_bounds`).
2. `eq69T` positivity, leading-term bounds `[31/32, 1]`, and strict step-ratio `> 2` (`eq69T_ratio_gt`),
   yielding the uniform sandwich `4/9 < 31/64 ≤ S_even(r) < 6/5` (`S_even_bounds`).
3. Uniform triangle bound `|S_odd(k)| < S_even(k)` for `t_gap < k ≤ m` (`m = 2` directly and `m ≥ 3`
   via the integer exponent identity giving `39/160 < 4/9`), concluding `primalVec_feasible` for ALL
   `1 ≤ δ ≤ m + 1` and `2 ≤ q`.
-/

namespace DnOddLP

noncomputable section

open Finset BigOperators

/-! ### 1. Finite Weierstrass Product Inequality & `L_0` Bounds -/

lemma prod_le_one_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx0 := h0 x (Finset.mem_insert_self x s)
    have hx1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx0 := h0 x (Finset.mem_insert_self x s)
    have hxl := hle x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    nlinarith

theorem prod_one_sub_ge_one_sub_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma geom_sum_odd_half_lt (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (3 + 2 * j) < 1 / 6 := by
  suffices h : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (3 + 2 * j) =
      (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) by
    rw [h]; have : 0 < (1 / 4 : ℝ) ^ k := by positivity
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hp : (1 / 2 : ℝ) ^ (3 + 2 * k) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [pow_add, pow_mul]; norm_num
    rw [hp]; ring

theorem L0_bounds {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) {q : ℝ} (hq : 2 ≤ q) :
    1 < L0 (2 * m + 1) r q ∧ L0 (2 * m + 1) r q < 6 / 5 := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hfac_gt1 : ∀ a ∈ Finset.range r,
      1 < (1 - q ^ (-((2 * (2 * m + 1) - 4 * r + 2 + 2 * a : ℕ) : ℤ))) /
        (1 - q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ))) := by
    intro a _
    have hexp : 2 * m + 1 - 2 * r + 2 * a + 2 < 2 * (2 * m + 1) - 4 * r + 2 + 2 * a := by omega
    have hlt_pow : q ^ (2 * m + 1 - 2 * r + 2 * a + 2) <
        q ^ (2 * (2 * m + 1) - 4 * r + 2 + 2 * a) := pow_lt_pow_right₀ hq1 hexp
    have hp1 : 0 < q ^ (2 * m + 1 - 2 * r + 2 * a + 2) := pow_pos hq0 _
    have hinv_lt : q ^ (-((2 * (2 * m + 1) - 4 * r + 2 + 2 * a : ℕ) : ℤ)) <
        q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact (inv_lt_inv₀ (pow_pos hq0 _) hp1).mpr hlt_pow
    have hden_pos : 0 < 1 - q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      have := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega : 2 * m + 1 - 2 * r + 2 * a + 2 ≠ 0))
      linarith
    exact (one_lt_div hden_pos).mpr (by linarith)
  constructor
  · unfold L0
    have hr_eq : r = (r - 1) + 1 := by omega
    rw [hr_eq, Finset.prod_range_succ']
    have h0 := hfac_gt1 0 (Finset.mem_range.mpr (by omega))
    have hrest : 1 ≤ ∏ a ∈ Finset.range (r - 1),
        (1 - q ^ (-((2 * (2 * m + 1) - 4 * ((r - 1) + 1) + 2 + 2 * (a + 1) : ℕ) : ℤ))) /
          (1 - q ^ (-((2 * m + 1 - 2 * ((r - 1) + 1) + 2 * (a + 1) + 2 : ℕ) : ℤ))) :=
      Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl fun a ha => by
        rw [← hr_eq]
        exact le_of_lt (hfac_gt1 (a + 1) (Finset.mem_range.mpr (by rw [Finset.mem_range] at ha; omega)))
    rw [← hr_eq] at hrest ⊢
    nlinarith
  · unfold L0
    rw [Finset.prod_div_distrib]
    have hnum_le : ∏ a ∈ Finset.range r,
        (1 - q ^ (-((2 * (2 * m + 1) - 4 * r + 2 + 2 * a : ℕ) : ℤ))) ≤ 1 :=
      prod_le_one_nonneg _ _
        (fun a _ => by
          rw [zpow_neg, zpow_natCast]
          have := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega : 2 * (2 * m + 1) - 4 * r + 2 + 2 * a ≠ 0))
          linarith)
        (fun a _ => by
          have : 0 < q ^ (-((2 * (2 * m + 1) - 4 * r + 2 + 2 * a : ℕ) : ℤ)) := zpow_pos hq0 _
          linarith)
    have hden_ge : 5 / 6 < ∏ a ∈ Finset.range r,
        (1 - q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ))) := by
      have hterm_ge : ∀ a ∈ Finset.range r,
          1 - (1 / 2 : ℝ) ^ (3 + 2 * a) ≤
          1 - q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ)) := by
        intro a _
        have hp : (2 : ℝ) ^ (3 + 2 * a) ≤ q ^ (2 * m + 1 - 2 * r + 2 * a + 2) :=
          le_trans (pow_le_pow_left₀ (by norm_num) hq _)
            (pow_le_pow_right₀ (by linarith) (by omega))
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        have hinv := (inv_le_inv₀ (pow_pos hq0 _) (by positivity)).mpr hp
        linarith
      have hprod_ge : ∏ a ∈ Finset.range r, (1 - (1 / 2 : ℝ) ^ (3 + 2 * a)) ≤
          ∏ a ∈ Finset.range r, (1 - q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ))) :=
        prod_le_prod_nonneg _ _ _ (fun a _ => by
          have : (1 / 2 : ℝ) ^ (3 + 2 * a) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith) hterm_ge
      have hweier := prod_one_sub_ge_one_sub_sum (Finset.range r) (fun a => (1 / 2 : ℝ) ^ (3 + 2 * a))
        (fun a _ => by positivity) (fun a _ => pow_le_one₀ (by norm_num) (by norm_num))
      have hsum := geom_sum_odd_half_lt r
      linarith
    have hden_pos : 0 < ∏ a ∈ Finset.range r,
        (1 - q ^ (-((2 * m + 1 - 2 * r + 2 * a + 2 : ℕ) : ℤ))) := by linarith
    rw [div_lt_iff₀ hden_pos]
    linarith

/-! ### 2. `eq69T` Factor Decomposition, Leading Bounds & Step Ratio `> 2` -/

/-- Prefactor part of `eq69T` (independent of `δ`). -/
def eq69Pref (m rv w : ℕ) (q : ℝ) : ℝ :=
  (q ^ 2) ^ ((Nat.choose (w + 1) 2 : ℤ) - (Nat.choose (rv + 1) 2 : ℤ) -
      (m : ℤ) * ((w : ℤ) - (rv : ℤ))) *
    (qPoch (q ^ 2) (q ^ 2) (2 * rv + 1) * qPoch (q ^ 2) (q ^ 2) (m - rv) * qPoch q (q ^ 2) w /
      (qPoch (q ^ 2) (q ^ 2) (w - rv) * qPoch (q ^ 2) (q ^ 2) (rv + w + 1) *
        qPoch (q ^ 2) (q ^ 2) (m - w) * qPoch q (q ^ 2) rv))

/-- Tail bracket `1 - (q; b)_{δ-1} (b^{m+1}; b)_w / ((b^{m+1}; b)_{δ-1} (q; b)_w)` of `eq69T`. -/
def eq69Tail (m δ w : ℕ) (q : ℝ) : ℝ :=
  1 - qPoch q (q ^ 2) (δ - 1) * qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w /
    (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) * qPoch q (q ^ 2) w)

lemma eq69T_eq_pref_mul_tail (m δ rv w : ℕ) (q : ℝ) :
    eq69T m δ rv w q = eq69Pref m rv w q * eq69Tail m δ w q := rfl

lemma eq69Tail_eq_one_sub_prod {m δ w : ℕ} (hw : w < δ - 1) {q : ℝ} (hq : 1 < q) :
    eq69Tail m δ w q =
      1 - ∏ j ∈ Finset.Ico w (δ - 1),
        (q ^ (2 * j + 1) - 1) / (q ^ (2 * m + 2 + 2 * j) - 1) := by
  unfold eq69Tail
  congr 1
  have h1 : qPoch q (q ^ 2) (δ - 1) =
      qPoch q (q ^ 2) w * ∏ j ∈ Finset.Ico w (δ - 1), (1 - q ^ (2 * j + 1)) := by
    conv_lhs => rw [show δ - 1 = w + (δ - 1 - w) by omega, qPoch_add]
    congr 1; unfold qPoch
    refine Finset.prod_bij (fun i _ => w + i)
      (fun i hi => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun _ _ _ _ h => by omega)
      (fun j hj => ⟨j - w, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega), by rw [Finset.mem_Ico] at hj; omega⟩)
      fun i _ => by rw [mul_assoc, ← pow_add, ← pow_mul, ← pow_succ']
  have h2 : qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) (δ - 1) =
      qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w *
        ∏ j ∈ Finset.Ico w (δ - 1), (1 - q ^ (2 * m + 2 + 2 * j)) := by
    conv_lhs => rw [show δ - 1 = w + (δ - 1 - w) by omega, qPoch_add]
    congr 1; unfold qPoch
    refine Finset.prod_bij (fun i _ => w + i)
      (fun i hi => Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun _ _ _ _ h => by omega)
      (fun j hj => ⟨j - w, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega), by rw [Finset.mem_Ico] at hj; omega⟩)
      fun i _ => by
        have hp : (q ^ 2) ^ (m + 1) * (q ^ 2) ^ w * (q ^ 2) ^ i = q ^ (2 * m + 2 + 2 * (w + i)) := by
          rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
        rw [hp]
  have hne1 := qPoch_odd_ne_zero hq w
  have hne2 := qPoch_b_shift_ne_zero m w hq
  have hprod_ne : ∏ j ∈ Finset.Ico w (δ - 1), (1 - q ^ (2 * m + 2 + 2 * j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      have := one_lt_pow₀ hq (by omega : 2 * m + 2 + 2 * j ≠ 0); linarith
  rw [h1, h2]
  have hcancel :
      qPoch q (q ^ 2) w * (∏ j ∈ Finset.Ico w (δ - 1), (1 - q ^ (2 * j + 1))) *
        qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w /
      (qPoch ((q ^ 2) ^ (m + 1)) (q ^ 2) w *
        (∏ j ∈ Finset.Ico w (δ - 1), (1 - q ^ (2 * m + 2 + 2 * j))) *
        qPoch q (q ^ 2) w) =
      (∏ j ∈ Finset.Ico w (δ - 1), (1 - q ^ (2 * j + 1))) /
        ∏ j ∈ Finset.Ico w (δ - 1), (1 - q ^ (2 * m + 2 + 2 * j)) := by field_simp
  rw [hcancel, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hlt := one_lt_pow₀ hq (by omega : 2 * m + 2 + 2 * j ≠ 0)
  have hneA : (1 : ℝ) - q ^ (2 * m + 2 + 2 * j) ≠ 0 := by linarith
  have hneB : q ^ (2 * m + 2 + 2 * j) - 1 ≠ 0 := by linarith
  field_simp; ring

lemma eq69Tail_bounds {m δ w : ℕ} (hm2 : 2 ≤ m) (hw : w < δ - 1) {q : ℝ} (hq : 2 ≤ q) :
    31 / 32 < eq69Tail m δ w q ∧ eq69Tail m δ w q < 1 := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  rw [eq69Tail_eq_one_sub_prod hw hq1]
  have hfac_pos : ∀ j ∈ Finset.Ico w (δ - 1),
      0 < (q ^ (2 * j + 1) - 1) / (q ^ (2 * m + 2 + 2 * j) - 1) := fun j _ =>
    div_pos (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))) (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))
  have hfac_lt : ∀ j ∈ Finset.Ico w (δ - 1),
      (q ^ (2 * j + 1) - 1) / (q ^ (2 * m + 2 + 2 * j) - 1) < (1 / 32 : ℝ) := by
    intro j _
    have hden : 0 < q ^ (2 * m + 2 + 2 * j) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
    rw [div_lt_iff₀ hden]
    have h32 : (32 : ℝ) ≤ q ^ (2 * m + 1) := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ q ^ 5 := pow_le_pow_left₀ (by norm_num) hq 5
        _ ≤ q ^ (2 * m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hpow : q ^ (2 * m + 1) * q ^ (2 * j + 1) = q ^ (2 * m + 2 + 2 * j) := by
      rw [← pow_add]; congr 1; omega
    have hgt1 : 1 < q ^ (2 * j + 1) := one_lt_pow₀ hq1 (by omega)
    nlinarith
  have hIco : Finset.Ico w (δ - 1) = insert w (Finset.Ico (w + 1) (δ - 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico w (δ - 1),
      (q ^ (2 * j + 1) - 1) / (q ^ (2 * m + 2 + 2 * j) - 1) :=
    Finset.prod_pos hfac_pos
  have hprod_lt : ∏ j ∈ Finset.Ico w (δ - 1),
      (q ^ (2 * j + 1) - 1) / (q ^ (2 * m + 2 + 2 * j) - 1) < 1 / 32 := by
    rw [hIco, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
    have hhead := hfac_lt w (Finset.mem_Ico.mpr ⟨le_rfl, hw⟩)
    have htail_le : ∏ j ∈ Finset.Ico (w + 1) (δ - 1),
        (q ^ (2 * j + 1) - 1) / (q ^ (2 * m + 2 + 2 * j) - 1) ≤ 1 :=
      prod_le_one_nonneg _ _
        (fun j hj => le_of_lt (hfac_pos j (Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))))
        (fun j hj => le_trans (le_of_lt (hfac_lt j (Finset.mem_Ico.mpr (by
          have := Finset.mem_Ico.mp hj; omega)))) (by norm_num))
    have hhead_pos := hfac_pos w (Finset.mem_Ico.mpr ⟨le_rfl, hw⟩)
    nlinarith
  constructor <;> linarith

lemma eq69Tail_anti {m δ w : ℕ} (hw : w + 1 < δ - 1) {q : ℝ} (hq : 1 < q) :
    eq69Tail m δ (w + 1) q < eq69Tail m δ w q := by
  rw [eq69Tail_eq_one_sub_prod (w := w + 1) hw hq, eq69Tail_eq_one_sub_prod (w := w) (by omega) hq]
  have hIco : Finset.Ico w (δ - 1) = insert w (Finset.Ico (w + 1) (δ - 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
  have htail_pos : 0 < ∏ j ∈ Finset.Ico (w + 1) (δ - 1),
      (q ^ (2 * j + 1) - 1) / (q ^ (2 * m + 2 + 2 * j) - 1) :=
    Finset.prod_pos fun j _ =>
      div_pos (sub_pos.mpr (one_lt_pow₀ hq (by omega))) (sub_pos.mpr (one_lt_pow₀ hq (by omega)))
  have hhead_lt1 : (q ^ (2 * w + 1) - 1) / (q ^ (2 * m + 2 + 2 * w) - 1) < 1 :=
    (div_lt_one (sub_pos.mpr (one_lt_pow₀ hq (by omega)))).mpr
      (sub_lt_sub_right (pow_lt_pow_right₀ hq (by omega)) 1)
  nlinarith

lemma eq69Pref_diag {m rv : ℕ} (_hrv : rv ≤ m) {q : ℝ} (hq : 1 < q) :
    eq69Pref m rv rv q = 1 := by
  have hb : 1 < q ^ 2 := by nlinarith
  unfold eq69Pref
  simp only [sub_self, mul_zero, zpow_zero, one_mul, Nat.sub_self, qPoch_zero]
  rw [show rv + rv + 1 = 2 * rv + 1 by omega]
  have h1 := qPoch_self_ne_zero hb (2 * rv + 1)
  have h2 := qPoch_self_ne_zero hb (m - rv)
  have h3 := qPoch_odd_ne_zero hq rv
  field_simp

lemma eq69Pref_step {m rv w : ℕ} (hrvw : rv ≤ w) (hw : w + 1 < m) {q : ℝ} (hq : 1 < q) :
    eq69Pref m rv w q =
      eq69Pref m rv (w + 1) q *
        ((q ^ 2) ^ (m - w - 1) * (((q ^ 2) ^ (w - rv + 1) - 1) * ((q ^ 2) ^ (rv + w + 2) - 1)) /
          (((q ^ 2) ^ (m - w) - 1) * (q * (q ^ 2) ^ w - 1))) := by
  have hb : 1 < q ^ 2 := by nlinarith
  have hbne : q ^ 2 ≠ 0 := by positivity
  set b := q ^ 2
  unfold eq69Pref
  have hpow :
      b ^ ((Nat.choose (w + 1) 2 : ℤ) - (Nat.choose (rv + 1) 2 : ℤ) - (m : ℤ) * ((w : ℤ) - (rv : ℤ))) =
      b ^ ((Nat.choose (w + 1 + 1) 2 : ℤ) - (Nat.choose (rv + 1) 2 : ℤ) -
          (m : ℤ) * (((w + 1 : ℕ) : ℤ) - (rv : ℤ))) * b ^ (m - w - 1) := by
    rw [← zpow_natCast b (m - w - 1), ← zpow_add₀ hbne]; congr 1
    have hch : (w + 1 + 1).choose 2 = (w + 1) + (w + 1).choose 2 := by
      rw [Nat.choose_succ_succ (w + 1) 1, Nat.choose_one_right]
    rw [hch, Nat.cast_sub (by omega : 1 ≤ m - w), Nat.cast_sub (by omega : w ≤ m)]
    push_cast; ring
  have hp1 : qPoch b b (w + 1 - rv) = qPoch b b (w - rv) * (1 - b ^ (w - rv + 1)) := by
    rw [show w + 1 - rv = (w - rv) + 1 by omega, qPoch_succ, ← pow_succ']
  have hp2 : qPoch b b (rv + (w + 1) + 1) = qPoch b b (rv + w + 1) * (1 - b ^ (rv + w + 2)) := by
    rw [show rv + (w + 1) + 1 = (rv + w + 1) + 1 by omega, qPoch_succ, ← pow_succ']
  have hp3 : qPoch b b (m - w) = qPoch b b (m - (w + 1)) * (1 - b ^ (m - w)) := by
    conv_lhs => rw [show m - w = (m - (w + 1)) + 1 by omega, qPoch_succ]
    congr 2; rw [← pow_succ']; congr 1; omega
  have hp4 : qPoch q b (w + 1) = qPoch q b w * (1 - q * b ^ w) := qPoch_succ q b w
  dsimp only [b] at hpow hp1 hp2 hp3 hp4
  rw [hpow, hp1, hp2, hp3, hp4]
  have h1 := qPoch_self_ne_zero hb (w - rv)
  have h2 := qPoch_self_ne_zero hb (rv + w + 1)
  have h3 := qPoch_self_ne_zero hb (m - (w + 1))
  have h4 := qPoch_odd_ne_zero hq rv
  dsimp only [b] at h1 h2 h3
  have hlt5 := one_lt_pow₀ hb (by omega : w - rv + 1 ≠ 0)
  have h5a : (1 : ℝ) - (q ^ 2) ^ (w - rv + 1) ≠ 0 := by linarith
  have hlt6 := one_lt_pow₀ hb (by omega : rv + w + 2 ≠ 0)
  have h6a : (1 : ℝ) - (q ^ 2) ^ (rv + w + 2) ≠ 0 := by linarith
  have hlt7 := one_lt_pow₀ hb (by omega : m - w ≠ 0)
  have h7a : (1 : ℝ) - (q ^ 2) ^ (m - w) ≠ 0 := by linarith
  have h7b : (q ^ 2) ^ (m - w) - 1 ≠ 0 := by linarith
  have hlt8 : 1 < q * (q ^ 2) ^ w := by
    have : 1 ≤ (q ^ 2) ^ w := one_le_pow₀ (le_of_lt hb); nlinarith
  have h8a : (1 : ℝ) - q * (q ^ 2) ^ w ≠ 0 := by linarith
  have h8b : q * (q ^ 2) ^ w - 1 ≠ 0 := by linarith
  dsimp only [b]
  field_simp; ring

lemma eq69Pref_step_factor_gt {m rv w : ℕ} (_hrvw : rv ≤ w) (hw : w + 1 < m) {q : ℝ} (hq : 2 ≤ q) :
    2 < (q ^ 2) ^ (m - w - 1) * (((q ^ 2) ^ (w - rv + 1) - 1) * ((q ^ 2) ^ (rv + w + 2) - 1)) /
      (((q ^ 2) ^ (m - w) - 1) * (q * (q ^ 2) ^ w - 1)) := by
  have hb : 1 < q ^ 2 := by nlinarith
  set b := q ^ 2
  have hden1 : 0 < b ^ (m - w) - 1 := sub_pos.mpr (one_lt_pow₀ hb (by omega))
  have hden2 : 0 < q * b ^ w - 1 := by
    have : 1 ≤ b ^ w := one_le_pow₀ (le_of_lt hb); nlinarith
  have h1 : 1 / b < b ^ (m - w - 1) / (b ^ (m - w) - 1) := by
    rw [div_lt_div_iff₀ (by positivity) hden1]
    have hp : b ^ (m - w - 1) * b = b ^ (m - w) := by rw [← pow_succ]; congr 1; omega
    linarith
  have h2 : q * b ^ (rv + 1) < (b ^ (rv + w + 2) - 1) / (q * b ^ w - 1) := by
    rw [lt_div_iff₀ hden2]
    have hp : q * b ^ (rv + 1) * (q * b ^ w) = b ^ (rv + w + 2) := by
      dsimp only [b]; rw [show q * (q ^ 2) ^ (rv + 1) * (q * (q ^ 2) ^ w) =
        q ^ 2 * (q ^ 2) ^ (rv + 1) * (q ^ 2) ^ w by ring, ← pow_succ', ← pow_add]; congr 1; omega
    have hgt1 : 1 < q * b ^ (rv + 1) := by
      have : 1 ≤ b ^ (rv + 1) := one_le_pow₀ (le_of_lt hb); nlinarith
    nlinarith
  have h3 : b - 1 ≤ b ^ (w - rv + 1) - 1 := by
    have hle : b ^ 1 ≤ b ^ (w - rv + 1) := pow_le_pow_right₀ (le_of_lt hb) (by omega)
    rw [pow_one] at hle; linarith
  have hpos1 : 0 < 1 / b := by positivity
  have hpos2 : 0 < q * b ^ (rv + 1) := by positivity
  have hpos3 : 0 < b - 1 := by nlinarith
  have hmul_eq : (1 / b) * (b - 1) * (q * b ^ (rv + 1)) = q * b ^ rv * (b - 1) := by
    rw [pow_succ]; have hbne : b ≠ 0 := by positivity
    field_simp
  have hgt2 : (2 : ℝ) < q * b ^ rv * (b - 1) := by
    have hbrv : 1 ≤ b ^ rv := one_le_pow₀ (le_of_lt hb)
    have hqb : 2 ≤ q * b ^ rv := by nlinarith
    have hb3 : 3 ≤ b - 1 := by dsimp only [b]; nlinarith
    nlinarith
  have hprod_lt : (1 / b) * (b - 1) * (q * b ^ (rv + 1)) <
      (b ^ (m - w - 1) / (b ^ (m - w) - 1)) * (b ^ (w - rv + 1) - 1) *
        ((b ^ (rv + w + 2) - 1) / (q * b ^ w - 1)) := by
    have hA : (1 / b) * (b - 1) < (b ^ (m - w - 1) / (b ^ (m - w) - 1)) * (b ^ (w - rv + 1) - 1) := by
      have : 0 < b ^ (m - w - 1) / (b ^ (m - w) - 1) := div_pos (by positivity) hden1
      nlinarith
    have hB : 0 < (b ^ (m - w - 1) / (b ^ (m - w) - 1)) * (b ^ (w - rv + 1) - 1) := by
      have : 0 < b ^ (m - w - 1) / (b ^ (m - w) - 1) := div_pos (by positivity) hden1
      nlinarith
    nlinarith
  have hrew : (b ^ (m - w - 1) / (b ^ (m - w) - 1)) * (b ^ (w - rv + 1) - 1) *
      ((b ^ (rv + w + 2) - 1) / (q * b ^ w - 1)) =
      b ^ (m - w - 1) * ((b ^ (w - rv + 1) - 1) * (b ^ (rv + w + 2) - 1)) /
        ((b ^ (m - w) - 1) * (q * b ^ w - 1)) := by
    have hd1 : b ^ (m - w) - 1 ≠ 0 := ne_of_gt hden1
    have hd2 : q * b ^ w - 1 ≠ 0 := ne_of_gt hden2
    field_simp
  dsimp only [b] at hrew hprod_lt hmul_eq hgt2
  linarith

lemma eq69Pref_pos {m rv w : ℕ} (hrvw : rv ≤ w) (hw : w < m) {q : ℝ} (hq : 2 ≤ q) :
    0 < eq69Pref m rv w q := by
  have hq1 : 1 < q := by linarith
  induction w, hrvw using Nat.le_induction with
  | base => rw [eq69Pref_diag (by omega) hq1]; norm_num
  | succ w hrvw' ih =>
    have hpos_w := ih (by omega)
    have hstep := eq69Pref_step hrvw' hw hq1
    have hfac := eq69Pref_step_factor_gt hrvw' hw hq
    nlinarith

theorem eq69T_pos {m δ rv w : ℕ} (hm2 : 2 ≤ m) (hδm : δ ≤ m) (hrvw : rv ≤ w) (hw : w < δ - 1)
    {q : ℝ} (hq : 2 ≤ q) : 0 < eq69T m δ rv w q := by
  rw [eq69T_eq_pref_mul_tail]
  exact mul_pos (eq69Pref_pos hrvw (by omega) hq) (by linarith [(eq69Tail_bounds hm2 hw hq).1])

theorem eq69T_ratio_gt {m δ rv w : ℕ} (hm2 : 2 ≤ m) (hδm : δ ≤ m) (hrvw : rv ≤ w)
    (hw : w + 1 < δ - 1) {q : ℝ} (hq : 2 ≤ q) :
    2 * eq69T m δ rv (w + 1) q < eq69T m δ rv w q := by
  have hq1 : 1 < q := by linarith
  rw [eq69T_eq_pref_mul_tail, eq69T_eq_pref_mul_tail, eq69Pref_step hrvw (by omega) hq1]
  have hp := eq69Pref_pos (m := m) (by omega : rv ≤ w + 1) (by omega) hq
  have hf := eq69Pref_step_factor_gt (m := m) hrvw (by omega) hq
  have ht1 : 0 < eq69Tail m δ (w + 1) q := by linarith [(eq69Tail_bounds hm2 hw hq).1]
  have ht2 := eq69Tail_anti (m := m) hw hq1
  have hpref_gt : 2 * eq69Pref m rv (w + 1) q <
      eq69Pref m rv (w + 1) q *
        ((q ^ 2) ^ (m - w - 1) * (((q ^ 2) ^ (w - rv + 1) - 1) * ((q ^ 2) ^ (rv + w + 2) - 1)) /
          (((q ^ 2) ^ (m - w) - 1) * (q * (q ^ 2) ^ w - 1))) := by nlinarith
  nlinarith

/-! ### 3. Uniform `S_even` Sandwich & `|S_odd| < S_even` Triangle Bound -/

theorem S_even_bounds {m δ r : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) (hr_gt : m + 1 - δ < r)
    (hrm : r ≤ m) {q : ℝ} (hq : 2 ≤ q) :
    4 / 9 < S_even m q (primalVec (2 * m + 1) (2 * δ - 1) q) r ∧
    S_even m q (primalVec (2 * m + 1) (2 * δ - 1) q) r < 6 / 5 := by
  have hm2 : 2 ≤ m := by omega
  have hq1 : 1 < q := by linarith
  set rv := m - r
  have hrv_lt : rv < δ - 1 := by omega
  rw [S_even_eq69 hδ2 hδm (by omega) hrm hq1]
  set k := δ - 1 - rv
  have hk1 : 1 ≤ k := by omega
  have hreindex :
      ∑ w ∈ Finset.Ico rv (δ - 1), (-1 : ℝ) ^ (w - rv) * eq69T m δ rv w q =
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * eq69T m δ rv (rv + j) q :=
    Finset.sum_bij (fun w _ => w - rv)
      (fun w hw => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hw; omega))
      (fun w₁ hw₁ w₂ hw₂ h => by rw [Finset.mem_Ico] at hw₁ hw₂; omega)
      (fun j hj => ⟨rv + j, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
      (fun w hw => by rw [Finset.mem_Ico] at hw; rw [Nat.add_sub_of_le hw.1])
  rw [hreindex]
  have hnn : ∀ j < k, 0 ≤ eq69T m δ rv (rv + j) q := fun j hj =>
    le_of_lt (eq69T_pos hm2 hδm (by omega) (by omega) hq)
  have hanti : ∀ j, j + 1 < k → eq69T m δ rv (rv + (j + 1)) q ≤ eq69T m δ rv (rv + j) q := by
    intro j hj
    have hrat := eq69T_ratio_gt (rv := rv) (w := rv + j) hm2 hδm (by omega) (by omega) hq
    have hp := eq69T_pos (rv := rv) (w := rv + j + 1) hm2 hδm (by omega) (by omega) hq
    rw [show rv + (j + 1) = rv + j + 1 by omega]; linarith
  have hT0 : 31 / 32 < eq69T m δ rv (rv + 0) q ∧ eq69T m δ rv (rv + 0) q < 1 := by
    rw [Nat.add_zero, eq69T_eq_pref_mul_tail, eq69Pref_diag (by omega) hq1, one_mul]
    exact eq69Tail_bounds hm2 hrv_lt hq
  have hL := L0_bounds (m := m) (r := r) (by omega) hrm hq
  have hsum_le : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * eq69T m δ rv (rv + j) q < 1 :=
    lt_of_le_of_lt (alt_sum_le_first hk1 hnn hanti) hT0.2
  have hsum_ge : 31 / 64 < ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * eq69T m δ rv (rv + j) q := by
    by_cases hk_eq : k = 1
    · rw [hk_eq, Finset.sum_range_one, pow_zero, one_mul]; linarith [hT0.1]
    · have hk2 : 2 ≤ k := by omega
      have hge := alt_sum_ge_first_sub_second hk2 hnn hanti
      have hrat := eq69T_ratio_gt (rv := rv) (w := rv) hm2 hδm le_rfl (by omega) hq
      rw [show rv + 0 = rv by omega] at hT0 hge
      linarith [hT0.1]
  constructor <;> nlinarith

lemma gamma_exp_z_ge {n k r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) (hkn : 2 * k < n) :
    ((n - k : ℕ) : ℤ) + ((k - 1 - r : ℕ) : ℤ) ≤
      (k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ)) -
        ((n - 2 * r : ℕ) : ℤ) := by
  have h1 : 0 ≤ ((k - 1 - r : ℕ) : ℤ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (n : ℤ) - (k : ℤ) - (r : ℤ) - 1 := by omega
  have hprod : 0 ≤ ((k - 1 - r : ℕ) : ℤ) * ((n : ℤ) - (k : ℤ) - (r : ℤ) - 1) := mul_nonneg h1 h2
  have hid :
      ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ)) -
        ((n - 2 * r : ℕ) : ℤ)) - (((n - k : ℕ) : ℤ) + ((k - 1 - r : ℕ) : ℤ)) =
      ((k - 1 - r : ℕ) : ℤ) * ((n : ℤ) - (k : ℤ) - (r : ℤ) - 1) := by
    rw [Nat.cast_sub hr1, Nat.cast_sub (by omega : 2 * r ≤ n), Nat.cast_sub (by omega : k ≤ n),
        Nat.cast_sub (by omega : r ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast; ring
  linarith

lemma geom_sum_half_lt_two (k : ℕ) : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j < 2 := by
  suffices h : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ k) by
    rw [h]; have : 0 < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem abs_S_odd_lt_S_even {m δ k : ℕ} (hδ2 : 2 ≤ δ) (hδm : δ ≤ m) (hk_gt : m + 1 - δ < k)
    (hkm : k ≤ m) {q : ℝ} (hq : 2 ≤ q) :
    |S_odd m q (primalVec (2 * m + 1) (2 * δ - 1) q) k| <
      S_even m q (primalVec (2 * m + 1) (2 * δ - 1) q) k := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  set n := 2 * m + 1
  set x := primalVec n (2 * δ - 1) q
  obtain ⟨hcouple, htop⟩ := primalVec_generic_couple_and_top hδ2 hδm hq1
  rw [lemma2_gamma_telescoping hq1 hcouple htop k (by omega) hkm]
  have hrestrict :
      ∑ r ∈ Finset.Icc 1 k, gammaEntry n k r q * S_even m q x r =
      ∑ r ∈ Finset.Icc (m + 2 - δ) k, gammaEntry n k r q * S_even m q x r := by
    symm
    refine Finset.sum_subset (fun r hr => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega)) ?_
    intro r hr hnot
    rw [Finset.mem_Icc] at hr hnot
    rw [S_even_gap_zero hδ2 hδm hr.1 (by omega) hq1, mul_zero]
  rw [hrestrict]
  have hIcc_split : Finset.Icc (m + 2 - δ) k = insert k (Finset.Icc (m + 2 - δ) (k - 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hdiag : |gammaEntry n k k q * S_even m q x k| =
      q ^ (-((n - k : ℕ) : ℤ)) * S_even m q x k := by
    unfold gammaEntry; rw [ite_eq_left rfl, abs_mul, abs_neg]
    have h1 : 0 < q ^ (-((n - k : ℕ) : ℤ)) := zpow_pos hq0 _
    have h2 : 0 < S_even m q x k := by linarith [(S_even_bounds hδ2 hδm hk_gt hkm hq).1]
    rw [abs_of_pos h1, abs_of_pos h2]
  by_cases hm2 : m = 2
  · have hempty : Finset.Icc (m + 2 - δ) (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero, hdiag]
    have hpow_lt : q ^ (-((n - k : ℕ) : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega))
    have hSe_pos : 0 < S_even m q x k := by linarith [(S_even_bounds hδ2 hδm hk_gt hkm hq).1]
    nlinarith
  · have hm3 : 3 ≤ m := by omega
    have hSe_k := S_even_bounds hδ2 hδm hk_gt hkm hq
    have hq_nk : q ^ (-((n - k : ℕ) : ℤ)) ≤ 1 / 16 := by
      rw [zpow_neg, zpow_natCast]
      have h16 : (16 : ℝ) ≤ q ^ (n - k) := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq 4
          _ ≤ q ^ (n - k) := pow_le_pow_right₀ (by linarith) (by omega)
      have := (inv_le_inv₀ (pow_pos hq0 _) (by norm_num : (0 : ℝ) < 16)).mpr h16
      linarith
    have hoff_term : ∀ r ∈ Finset.Icc (m + 2 - δ) (k - 1),
        |gammaEntry n k r q * S_even m q x r| ≤
        (9 / 8 : ℝ) * q ^ (-((n - k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (k - 1 - r) * (6 / 5 : ℝ) := by
      intro r hr
      have ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hr
      have hSe_r := S_even_bounds hδ2 hδm (r := r) (by omega) (by omega) hq
      have hgam_le : |gammaEntry n k r q| ≤
          (9 / 8 : ℝ) * q ^ (-((n - k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (k - 1 - r) := by
        unfold gammaEntry
        rw [ite_eq_right (by omega : r ≠ k), ite_eq_left (by omega : 1 ≤ r ∧ r < k),
            abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (by positivity : 0 < q ^ (n - 2 * r) + 1),
            abs_of_pos (zpow_pos hq0 _)]
        have hfac : q ^ (n - 2 * r) + 1 = q ^ (n - 2 * r) * (1 + q ^ (-((n - 2 * r : ℕ) : ℤ))) := by
          rw [mul_add, mul_one, ← zpow_natCast q (n - 2 * r), ← zpow_add₀ hqne, add_neg_cancel, zpow_zero]
        have hbr : 1 + q ^ (-((n - 2 * r : ℕ) : ℤ)) ≤ 9 / 8 := by
          rw [zpow_neg, zpow_natCast]
          have h8 : (8 : ℝ) ≤ q ^ (n - 2 * r) := by
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq 3
              _ ≤ q ^ (n - 2 * r) := pow_le_pow_right₀ (by linarith) (by omega)
          have := (inv_le_inv₀ (pow_pos hq0 _) (by norm_num : (0 : ℝ) < 8)).mpr h8
          linarith
        have hdiv_pow :
            q ^ (n - 2 * r) /
              q ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ))) ≤
            q ^ (-((n - k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (k - 1 - r) := by
          rw [← zpow_natCast q (n - 2 * r), ← zpow_sub₀ hqne]
          have hge := gamma_exp_z_ge (n := n) (k := k) (r := r) (by omega) (by omega) (by omega)
          have hle1 : q ^ (((n - 2 * r : ℕ) : ℤ) -
              ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ)))) ≤
              q ^ (-(((n - k : ℕ) : ℤ) + ((k - 1 - r : ℕ) : ℤ))) :=
            zpow_le_zpow_right₀ (le_of_lt hq1) (by linarith)
          have hle2 : q ^ (-(((n - k : ℕ) : ℤ) + ((k - 1 - r : ℕ) : ℤ))) ≤
              q ^ (-((n - k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (k - 1 - r) := by
            rw [neg_add, zpow_add₀ hqne, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, one_div, inv_pow]
            have hp : (2 : ℝ) ^ (k - 1 - r) ≤ q ^ (k - 1 - r) := pow_le_pow_left₀ (by norm_num) hq _
            have hinv := (inv_le_inv₀ (pow_pos hq0 _) (by positivity)).mpr hp
            have hpos : 0 < (q ^ (n - k))⁻¹ := inv_pos.mpr (pow_pos hq0 _)
            nlinarith
          linarith
        rw [hfac, mul_div_right_comm]
        have hp1 : 0 < 1 + q ^ (-((n - 2 * r : ℕ) : ℤ)) := by positivity
        have hp2 : 0 < q ^ (n - 2 * r) /
            q ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - ((r - 1 : ℕ) : ℤ) * ((n : ℤ) - (r : ℤ))) :=
          div_pos (pow_pos hq0 _) (zpow_pos hq0 _)
        nlinarith
      have hSe_r_pos : 0 < S_even m q x r := by dsimp only [x, n]; linarith [hSe_r.1]
      have hSe_r_lt : S_even m q x r < 6 / 5 := by dsimp only [x, n]; exact hSe_r.2
      rw [abs_mul, abs_of_pos hSe_r_pos]
      have h1 : 0 ≤ |gammaEntry n k r q| := abs_nonneg _
      have h2 : 0 < (9 / 8 : ℝ) * q ^ (-((n - k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (k - 1 - r) := by
        have := zpow_pos hq0 (-((n - k : ℕ) : ℤ)); positivity
      nlinarith
    have hoff_sum :
        |∑ r ∈ Finset.Icc (m + 2 - δ) (k - 1), gammaEntry n k r q * S_even m q x r| ≤
        (9 / 4 : ℝ) * q ^ (-((n - k : ℕ) : ℤ)) * (6 / 5 : ℝ) := by
      calc |∑ r ∈ Finset.Icc (m + 2 - δ) (k - 1), gammaEntry n k r q * S_even m q x r|
          ≤ ∑ r ∈ Finset.Icc (m + 2 - δ) (k - 1), |gammaEntry n k r q * S_even m q x r| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Icc (m + 2 - δ) (k - 1),
              (9 / 8 : ℝ) * q ^ (-((n - k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (k - 1 - r) * (6 / 5 : ℝ) :=
            Finset.sum_le_sum hoff_term
        _ = ((9 / 8 : ℝ) * q ^ (-((n - k : ℕ) : ℤ)) * (6 / 5 : ℝ)) *
              ∑ r ∈ Finset.Icc (m + 2 - δ) (k - 1), (1 / 2 : ℝ) ^ (k - 1 - r) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((9 / 8 : ℝ) * q ^ (-((n - k : ℕ) : ℤ)) * (6 / 5 : ℝ)) * 2 := by
            have hsum_le : ∑ r ∈ Finset.Icc (m + 2 - δ) (k - 1), (1 / 2 : ℝ) ^ (k - 1 - r) ≤ 2 := by
              have hre : ∑ r ∈ Finset.Icc (m + 2 - δ) (k - 1), (1 / 2 : ℝ) ^ (k - 1 - r) =
                  ∑ j ∈ Finset.range (k - (m + 2 - δ)), (1 / 2 : ℝ) ^ j :=
                Finset.sum_bij (fun r _ => k - 1 - r)
                  (fun r hr => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
                  (fun r₁ hr₁ r₂ hr₂ h => by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
                  (fun j hj => ⟨k - 1 - j, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by rw [Finset.mem_range] at hj; omega⟩)
                  (fun _ _ => rfl)
              rw [hre]; exact le_of_lt (geom_sum_half_lt_two _)
            have hc : 0 ≤ (9 / 8 : ℝ) * q ^ (-((n - k : ℕ) : ℤ)) * (6 / 5 : ℝ) := by
              have := zpow_pos hq0 (-((n - k : ℕ) : ℤ)); positivity
            nlinarith
        _ = _ := by ring
    have htri := abs_add_le (gammaEntry n k k q * S_even m q x k)
      (∑ r ∈ Finset.Icc (m + 2 - δ) (k - 1), gammaEntry n k r q * S_even m q x r)
    rw [hdiag] at htri
    have hq_pos : 0 < q ^ (-((n - k : ℕ) : ℤ)) := zpow_pos hq0 _
    nlinarith [hSe_k.1, hSe_k.2]

/-! ### 4. Complete Primal Feasibility for All Odd `n = 2m + 1`, Odd `d = 2δ - 1`, `q ≥ 2` -/

theorem primalVec_feasible {m δ : ℕ} (hδ1 : 1 ≤ δ) (hδm : δ ≤ m + 1) {q : ℝ} (hq : 2 ≤ q) :
    IsPrimalFeasible (2 * m + 1) (2 * δ - 1) q (primalVec (2 * m + 1) (2 * δ - 1) q) ∧
      primalObj (2 * m + 1) (primalVec (2 * m + 1) (2 * δ - 1) q) = twoBeta (2 * m + 1) δ q := by
  have hq1 : 1 < q := by linarith
  by_cases h1 : δ = 1
  · subst h1; simpa using primalVec_feasible_d1 m hq1
  · by_cases htop : δ = m + 1
    · subst htop
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      exact primalVec_feasible_dn m hq1
    · have hδ2 : 2 ≤ δ := by omega
      have hδle : δ ≤ m := by omega
      have hobj := primalVec_generic_obj hδ2 hδle hq1
      obtain ⟨h0, hgap, _, _, _⟩ := primalVec_generic_vals hδ2 hδle q
      obtain ⟨hnn, _⟩ := primalVec_generic_nonneg hδ2 hδle hq
      obtain ⟨_, htop_eq⟩ := primalVec_generic_couple_and_top hδ2 hδle hq1
      refine ⟨⟨h0, hgap, hnn, ?_⟩, hobj⟩
      intro k hk
      set x := primalVec (2 * m + 1) (2 * δ - 1) q
      by_cases hk0 : k = 0
      · subst hk0
        have hQ0 : ∑ i ∈ Finset.range (2 * m + 2), Q_mat (2 * m + 1) 0 i q * x i =
            primalObj (2 * m + 1) x := by
          unfold primalObj
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          unfold Q_mat Q_norm
          rw [mult_zero_eq_one _ hq1, P_mat_i_zero _ _ hq1,
              div_self (ne_of_gt (valency_pos hi' hq1)), one_mul, one_mul]
        rw [hQ0, hobj]
        unfold twoBeta
        exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun i hi => div_nonneg
          (sub_nonneg.mpr (le_of_lt (one_lt_pow₀ hq1 (by have := (Finset.mem_Icc.mp hi).1; omega))))
          (sub_nonneg.mpr (le_of_lt (one_lt_pow₀ hq1 (by have := (Finset.mem_Icc.mp hi).1; omega)))))
      · by_cases hkn : k = 2 * m + 1
        · subst hkn
          have hsp := (Qx_split_even_odd (m := m) (k := 0) (Nat.zero_le m) hq1 x).2
          rw [Nat.sub_zero] at hsp
          have hSe0 : S_odd m q x 0 = S_even m q x 0 := by
            unfold S_odd S_even
            have hQn0 : ∀ i ≤ 2 * m + 1, Q_norm (2 * m + 1) 0 i q = 1 := fun i hi => by
              unfold Q_norm; rw [P_mat_i_zero _ _ hq1, div_self (ne_of_gt (valency_pos hi hq1))]
            have hL : ∑ j ∈ Finset.range (m + 1), Q_norm (2 * m + 1) 0 (2 * j + 1) q * x (2 * j + 1) =
                (∑ j ∈ Finset.Icc 1 m, x (2 * j - 1)) + x (2 * m + 1) := by
              rw [Finset.sum_range_succ, hQn0 (2 * m + 1) le_rfl, one_mul]; congr 1
              exact Finset.sum_bij (fun j _ => j + 1)
                (fun j hj => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
                (fun _ _ _ _ h => by omega)
                (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
                (fun j hj => by rw [Finset.mem_range] at hj; rw [hQn0 (2 * j + 1) (by omega), one_mul]; rfl)
            have hR : ∑ j ∈ Finset.range (m + 1), Q_norm (2 * m + 1) 0 (2 * j) q * x (2 * j) =
                x 0 + ∑ j ∈ Finset.Icc 1 m, x (2 * j) := by
              rw [Finset.sum_range_succ', mul_zero, hQn0 0 (Nat.zero_le _), one_mul, add_comm]; congr 1
              exact Finset.sum_bij (fun j _ => j + 1)
                (fun j hj => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
                (fun _ _ _ _ h => by omega)
                (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
                (fun j hj => by rw [Finset.mem_range] at hj; rw [hQn0 (2 * (j + 1)) (by omega), one_mul])
            rw [hL, hR, htop_eq, Finset.sum_sub_distrib]; ring
          rw [hsp, hSe0, sub_self, mul_zero]
        · have hmid : ∀ j, 1 ≤ j → j ≤ m →
              0 ≤ S_even m q x j + S_odd m q x j ∧ 0 ≤ S_even m q x j - S_odd m q x j := by
            intro j hj1 hjm
            by_cases hjg : j ≤ m + 1 - δ
            · rw [S_even_gap_zero hδ2 hδle hj1 hjg hq1, S_odd_gap_zero hδ2 hδle hj1 hjg hq1]
              norm_num
            · have hlt := abs_S_odd_lt_S_even hδ2 hδle (by omega) hjm hq
              have ⟨hlo, hhi⟩ := abs_lt.mp hlt
              constructor <;> linarith
          by_cases hkm : k ≤ m
          · rw [(Qx_split_even_odd hkm hq1 x).1]
            exact mul_nonneg (le_of_lt (mult_pos hk hq1)) (hmid k (by omega) hkm).1
          · set j := 2 * m + 1 - k
            have hjk : 2 * m + 1 - j = k := by omega
            have hsp := (Qx_split_even_odd (m := m) (k := j) (by omega) hq1 x).2
            rw [hjk] at hsp; rw [hsp]
            exact mul_nonneg (le_of_lt (mult_pos (by omega) hq1)) (hmid j (by omega) (by omega)).2

end

end DnOddLP
