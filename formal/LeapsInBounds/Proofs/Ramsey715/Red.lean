import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.Red
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private theorem red_0_ok : checkAuto10 rowR10 rowB10 5 (maskRed 0) = true := by rfl
private theorem red_no_0 : NoCliqueM10 rowR10 5 (maskRed 0) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 0) (maskRed_bd ⟨0, by decide⟩) red_0_ok

private theorem red_1_ok : checkAuto10 rowR10 rowB10 5 (maskRed 1) = true := by rfl
private theorem red_no_1 : NoCliqueM10 rowR10 5 (maskRed 1) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 1) (maskRed_bd ⟨1, by decide⟩) red_1_ok

private theorem red_2_ok : checkAuto10 rowR10 rowB10 5 (maskRed 2) = true := by rfl
private theorem red_no_2 : NoCliqueM10 rowR10 5 (maskRed 2) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 2) (maskRed_bd ⟨2, by decide⟩) red_2_ok

private theorem red_3_ok : checkAuto10 rowR10 rowB10 5 (maskRed 3) = true := by rfl
private theorem red_no_3 : NoCliqueM10 rowR10 5 (maskRed 3) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 3) (maskRed_bd ⟨3, by decide⟩) red_3_ok

private theorem red_4_ok : checkAuto10 rowR10 rowB10 5 (maskRed 4) = true := by rfl
private theorem red_no_4 : NoCliqueM10 rowR10 5 (maskRed 4) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 4) (maskRed_bd ⟨4, by decide⟩) red_4_ok

private theorem red_5_ok : checkAuto10 rowR10 rowB10 5 (maskRed 5) = true := by rfl
private theorem red_no_5 : NoCliqueM10 rowR10 5 (maskRed 5) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 5) (maskRed_bd ⟨5, by decide⟩) red_5_ok

private theorem red_6_ok : checkAuto10 rowR10 rowB10 5 (maskRed 6) = true := by rfl
private theorem red_no_6 : NoCliqueM10 rowR10 5 (maskRed 6) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 6) (maskRed_bd ⟨6, by decide⟩) red_6_ok

private theorem red_7_ok : checkAuto10 rowR10 rowB10 5 (maskRed 7) = true := by rfl
private theorem red_no_7 : NoCliqueM10 rowR10 5 (maskRed 7) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 7) (maskRed_bd ⟨7, by decide⟩) red_7_ok

private theorem red_8_ok : checkAuto10 rowR10 rowB10 5 (maskRed 8) = true := by rfl
private theorem red_no_8 : NoCliqueM10 rowR10 5 (maskRed 8) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 8) (maskRed_bd ⟨8, by decide⟩) red_8_ok

private theorem red_9_ok : checkAuto10 rowR10 rowB10 5 (maskRed 9) = true := by rfl
private theorem red_no_9 : NoCliqueM10 rowR10 5 (maskRed 9) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 9) (maskRed_bd ⟨9, by decide⟩) red_9_ok

private theorem red_10_ok : checkAuto10 rowR10 rowB10 5 (maskRed 10) = true := by rfl
private theorem red_no_10 : NoCliqueM10 rowR10 5 (maskRed 10) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 10) (maskRed_bd ⟨10, by decide⟩) red_10_ok

private theorem red_11_ok : checkAuto10 rowR10 rowB10 5 (maskRed 11) = true := by rfl
private theorem red_no_11 : NoCliqueM10 rowR10 5 (maskRed 11) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 11) (maskRed_bd ⟨11, by decide⟩) red_11_ok

private theorem red_12_ok : checkAuto10 rowR10 rowB10 5 (maskRed 12) = true := by rfl
private theorem red_no_12 : NoCliqueM10 rowR10 5 (maskRed 12) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 12) (maskRed_bd ⟨12, by decide⟩) red_12_ok

private theorem red_13_ok : checkAuto10 rowR10 rowB10 5 (maskRed 13) = true := by rfl
private theorem red_no_13 : NoCliqueM10 rowR10 5 (maskRed 13) :=
  checkAuto10_sound rowR10 rowB10 rowB10_nonAdj_for_red rowR10_symm 5 (maskRed 13) (maskRed_bd ⟨13, by decide⟩) red_13_ok

theorem red_orbit_no_k5 (i : Nat) (hi : i < 14) : NoCliqueM10 rowR10 5 (maskRed i) := by
  match i with
  | 0 => exact red_no_0
  | 1 => exact red_no_1
  | 2 => exact red_no_2
  | 3 => exact red_no_3
  | 4 => exact red_no_4
  | 5 => exact red_no_5
  | 6 => exact red_no_6
  | 7 => exact red_no_7
  | 8 => exact red_no_8
  | 9 => exact red_no_9
  | 10 => exact red_no_10
  | 11 => exact red_no_11
  | 12 => exact red_no_12
  | 13 => exact red_no_13
  | _ + 14 => omega

end LeapsInBounds.Proofs.Ramsey715.Red
