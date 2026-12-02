import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro t i hi
  have hi18 := Finset.mem_range.mp hi
  have hdiv : (2431 * Nat.factorial 18) / 18 ≤ (2431 * Nat.factorial 18) / (i + 1) :=
    Nat.div_le_div_left hi18 i.succ_pos
  have hmul : (2431 * Nat.factorial 18) / (i + 1) ≤ (2431 * Nat.factorial 18) / (i + 1) * (t + 1) :=
    Nat.le_mul_of_pos_right _ t.succ_pos
  have hbase : 2 * 18 ^ 2 + 1 ≤ (2431 * Nat.factorial 18) / 18 := by decide
  omega
