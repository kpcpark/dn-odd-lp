import DnOddLP

/-!
Axiom audit script for `DnOddLP`.
Verifies that all 43 principal theorems across the 5 implementation modules and
the barrel summary depend exclusively on the standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- DnOddLP.Basic (10)
#print axioms DnOddLP.qBin_eq_qPoch_div
#print axioms DnOddLP.P_mat_eq_paper_eq35
#print axioms DnOddLP.genPoly_orthogonality
#print axioms DnOddLP.PQ_orthogonality
#print axioms DnOddLP.QP_orthogonality
#print axioms DnOddLP.Q_weighted_orthogonality
#print axioms DnOddLP.lemma1_P_recurrence
#print axioms DnOddLP.euler_product_odd
#print axioms DnOddLP.twoBeta_eq_cardX_prod
#print axioms DnOddLP.delsarte_weak_duality

-- DnOddLP.Moments (12)
#print axioms DnOddLP.prod_one_sub_mul_qGeomSeries
#print axioms DnOddLP.q_chu_vandermonde
#print axioms DnOddLP.q_chu_vandermonde_odd
#print axioms DnOddLP.CP_even_eq_B
#print axioms DnOddLP.BQ_even_eq_half_cardX_C
#print axioms DnOddLP.MN_mul_node_prod
#print axioms DnOddLP.lagrange_inv_prod_sum_zero
#print axioms DnOddLP.MN_eq_identity
#print axioms DnOddLP.NM_eq_identity
#print axioms DnOddLP.dualVec_feasible
#print axioms DnOddLP.dualVec_obj
#print axioms DnOddLP.primalObj_le_twoBeta

-- DnOddLP.Primal (10)
#print axioms DnOddLP.eq60A_ratio_gt
#print axioms DnOddLP.primalEven_pos
#print axioms DnOddLP.primalVec_generic_nonneg
#print axioms DnOddLP.primalVec_generic_obj
#print axioms DnOddLP.Qx_split_even_odd
#print axioms DnOddLP.lemma2_gamma_telescoping
#print axioms DnOddLP.C_prefactor_eq_L0
#print axioms DnOddLP.S_even_eq69
#print axioms DnOddLP.S_even_gap_zero
#print axioms DnOddLP.S_odd_gap_zero

-- DnOddLP.Bounds (5)
#print axioms DnOddLP.L0_bounds
#print axioms DnOddLP.eq69T_ratio_gt
#print axioms DnOddLP.S_even_bounds
#print axioms DnOddLP.abs_S_odd_lt_S_even
#print axioms DnOddLP.primalVec_feasible

-- DnOddLP.Main & Barrel (6)
#print axioms DnOddLP.table2_and_eq35_binding
#print axioms DnOddLP.theorem1_dn_odd_lp_optimum
#print axioms DnOddLP.delsarte_clique_coclique
#print axioms DnOddLP.corollary2_dn_odd_ekr_bound
#print axioms DnOddLP.corollary2_t1_sharpness_witness
#print axioms DnOddLP.main_dn_odd_lp_summary
