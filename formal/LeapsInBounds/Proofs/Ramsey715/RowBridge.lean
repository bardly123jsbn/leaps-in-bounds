import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Graph
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.Bridge0
import LeapsInBounds.Proofs.Ramsey715.Bridge1
import LeapsInBounds.Proofs.Ramsey715.Bridge2
import LeapsInBounds.Proofs.Ramsey715.Bridge3
import LeapsInBounds.Proofs.Ramsey715.Bridge4

namespace LeapsInBounds.Proofs.Ramsey715.RowBridge
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Graph LeapsInBounds.Proofs.Ramsey715.Rows

theorem rowR10_eq_build (blk b : Nat) (hblk : blk < 10) (hb : b < 61) :
    rowR10 blk b = buildRowR10 (61 * blk + b) := by
  match blk with
  | 0 => exact checkRowsR10_sound 0 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge0.rowR10_ok_0 b (by omega) hb
  | 1 => exact checkRowsR10_sound 1 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge0.rowR10_ok_1 b (by omega) hb
  | 2 => exact checkRowsR10_sound 2 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge1.rowR10_ok_2 b (by omega) hb
  | 3 => exact checkRowsR10_sound 3 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge1.rowR10_ok_3 b (by omega) hb
  | 4 => exact checkRowsR10_sound 4 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge2.rowR10_ok_4 b (by omega) hb
  | 5 => exact checkRowsR10_sound 5 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge2.rowR10_ok_5 b (by omega) hb
  | 6 => exact checkRowsR10_sound 6 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge3.rowR10_ok_6 b (by omega) hb
  | 7 => exact checkRowsR10_sound 7 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge3.rowR10_ok_7 b (by omega) hb
  | 8 => exact checkRowsR10_sound 8 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge4.rowR10_ok_8 b (by omega) hb
  | 9 => exact checkRowsR10_sound 9 0 61 LeapsInBounds.Proofs.Ramsey715.Bridge4.rowR10_ok_9 b (by omega) hb
  | _ + 10 => omega

theorem rowR10_testBit (blk b v : Nat) (hblk : blk < 10) (hb : b < 61) :
    (rowR10 blk b).testBit v = (if v < 610 then adj610Nat (61 * blk + b) v else false) := by
  rw [rowR10_eq_build blk b hblk hb, buildRowR10_testBit]

theorem rowR10_symm (u w : Nat) (hu : u < 610) (hw : w < 610) :
    (rowR10 (u / 61) (u % 61)).testBit w = (rowR10 (w / 61) (w % 61)).testBit u := by
  rw [rowR10_testBit (u / 61) (u % 61) w (by omega) (Nat.mod_lt _ (by omega)),
      rowR10_testBit (w / 61) (w % 61) u (by omega) (Nat.mod_lt _ (by omega))]
  have hu' : 61 * (u / 61) + u % 61 = u := by omega
  have hw' : 61 * (w / 61) + w % 61 = w := by omega
  rw [hu', hw']
  simp only [hu, hw, ite_true]
  exact adj610Nat_symm u w hu hw

theorem rowB10_testBit (blk b v : Nat) (hblk : blk < 10) (hb : b < 61) :
    (rowB10 blk b).testBit v = (if v < 610 then (decide (61 * blk + b ≠ v) && !(adj610Nat (61 * blk + b) v)) else false) := by
  unfold rowB10
  have hself : (rowR10 blk b).testBit (61 * blk + b) = false := by
    rw [rowR10_testBit blk b (61 * blk + b) hblk hb]
    have hlt : 61 * blk + b < 610 := by omega
    simp only [hlt, ite_true]
    exact adj610Nat_irr _
  rw [compM10_testBit blk b v (rowR10 blk b) hblk hb hself, rowR10_testBit blk b v hblk hb]
  by_cases hv : v < 610 <;> simp [hv]

theorem rowB10_symm (u w : Nat) (hu : u < 610) (hw : w < 610) :
    (rowB10 (u / 61) (u % 61)).testBit w = (rowB10 (w / 61) (w % 61)).testBit u := by
  rw [rowB10_testBit (u / 61) (u % 61) w (by omega) (Nat.mod_lt _ (by omega)),
      rowB10_testBit (w / 61) (w % 61) u (by omega) (Nat.mod_lt _ (by omega))]
  have hu' : 61 * (u / 61) + u % 61 = u := by omega
  have hw' : 61 * (w / 61) + w % 61 = w := by omega
  rw [hu', hw']
  simp only [hu, hw, ite_true]
  rw [adj610Nat_symm u w hu hw]
  by_cases heq : u = w
  · subst heq; simp
  · have hne : w ≠ u := Ne.symm heq
    simp [heq, hne]

theorem rowB10_nonAdj_for_red (a b w : Nat) (ha : a < 10) (hb : b < 61)
    (h : (rowB10 a b).testBit w = true) :
    61 * a + b ≠ w ∧ (rowR10 a b).testBit w = false := by
  rw [rowB10_testBit a b w ha hb] at h
  split at h
  · next hw =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rw [rowR10_testBit a b w ha hb]
    simp [hw, h.1, h.2]
  · cases h

theorem rowR10_nonAdj_for_blue (a b w : Nat) (ha : a < 10) (hb : b < 61)
    (h : (rowR10 a b).testBit w = true) :
    61 * a + b ≠ w ∧ (rowB10 a b).testBit w = false := by
  rw [rowR10_testBit a b w ha hb] at h
  split at h
  · next hw =>
    have hne : 61 * a + b ≠ w := by
      intro heq; rw [heq] at h; rw [adj610Nat_irr w] at h; cases h
    rw [rowB10_testBit a b w ha hb]
    simp [hw, hne, h]
  · cases h

end LeapsInBounds.Proofs.Ramsey715.RowBridge
