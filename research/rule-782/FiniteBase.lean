import OMAReductions.R_oeis_a284027_R2_H3_R1

open OMA.R_oeis_a284027_R2

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a284027_R2_H3_R1.H1 := by
  intro t ht htop hmod
  have h : t = 25 := by omega
  subst t
  simp only [cell_succ 24, cell_succ 23, cell_succ 22, cell_eq_gridVal 22 le_rfl]
  decide

#print axioms OMA.solution
