import OMAReductions.R_oeis_a216496_R1

open OMA.S_oeis_a216496

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a216496_R1.H1 := by
  show a 25 = 557
  have hterm : IsTerm 557 := by decide +kernel
  have hcount : Nat.count IsTerm 557 = 24 := by decide +kernel
  unfold a
  rw [show 25 - 1 = 24 by norm_num, ← hcount]
  exact Nat.nth_count hterm
