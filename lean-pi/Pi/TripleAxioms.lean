import Pi.Triple
import Pi.TripleZ
import Pi.ThetaSeries
#print axioms Triple.cauchy
#print axioms Triple.finite_jtp
#print axioms Triple.jtp_coeff
#print axioms Triple.finite_jtp_z
#print axioms Triple.jtpz_coeff
-- the case used by the Rogers–Ramanujan quotients: a = 1, b = 4, c = 5 and a = 2, b = 3, c = 5
example (N n : ℕ) (hn : 2 * N ≤ n) := Triple.jtp_coeff 1 4 5 rfl le_rfl (by norm_num) N n hn
example (N n : ℕ) (hn : 2 * N ≤ n) := Triple.jtp_coeff 2 3 5 rfl (by norm_num) (by norm_num) N n hn
#print axioms Triple.dissect_theta
#print axioms Triple.dissect_prod
#print axioms Triple.dissect_Q3
#print axioms Triple.dissect_Q3_ring
#print axioms Triple.Q3_mul_D2
#print axioms Triple.dissect_series
#print axioms Triple.Q3s_mul_D2s
#print axioms Triple.Q3s_eq_div
#print axioms Triple.inv_D2s_eq
#print axioms Pi.P5s_mul_G
#print axioms Pi.P5s_mul_H
#print axioms Pi.theta_phiR_series
#print axioms Pi.PHs_eq
#print axioms Pi.PGs_eq
