import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueA1
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def a1_1_m1 : M10 := ⟨0x0,0x0,0x0,0x0,0x944446c000850,0x4011b0022294000,0x924000236f5a439,0xb4adb8010412d3,0x16b0244040033208,0x66e00d32202b6d⟩
private def a1_1_m2 : M10 := ⟨0x0,0x0,0x0,0x0,0x944446c000850,0x4011b0022294000,0x924000236f5a439,0x2018010412d3,0x16b0244040033200,0x66e00d32202b6d⟩
private def a1_1_m3 : M10 := ⟨0x0,0x0,0x0,0x0,0x944446c000850,0x1030022010000,0x800000200808000,0x200000000002,0x16b0244040033200,0x66e00d32202b6d⟩
private def a1_1_m4 : M10 := ⟨0x0,0x0,0x0,0x0,0x60000000,0x1030022010000,0x800000200808000,0x200000000002,0x16b0244040033200,0x66e00d32202b6d⟩
private def a1_1_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2400300500,0x0⟩
private def a1_1_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb48da000000000,0x8,0x0⟩
private def a1_1_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x400180000284000,0x124000036752439,0x18010412d1,0x0,0x0⟩
private def a1_1_r3 : M10 := ⟨0x0,0x0,0x0,0x0,0x944440c000850,0x0,0x0,0x0,0x0,0x0⟩
private theorem a1_1_end_eq : ((maskA1 1)).subMask (greedy10 rowR10 11 (maskA1 1)) = a1_1_m4 := by rfl
private theorem a1_1_no_4 : NoCliqueM10 rowB10 12 a1_1_m4 :=
  a1_1_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA1 1) (maskA1_bd ⟨1, by decide⟩)
private theorem a1_1_step_3 : (a1_1_m3).subMask a1_1_r3 = a1_1_m4 := by rfl
private theorem a1_1_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_1_m3 a1_1_r3 = true := by rfl
private theorem a1_1_no_3 : NoCliqueM10 rowB10 12 a1_1_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_1_m3 a1_1_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_1_chk_3
    (a1_1_step_3.symm ▸ a1_1_no_4)
private theorem a1_1_step_2 : (a1_1_m2).subMask a1_1_r2 = a1_1_m3 := by rfl
private theorem a1_1_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_1_m2 a1_1_r2 = true := by rfl
private theorem a1_1_no_2 : NoCliqueM10 rowB10 12 a1_1_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_1_m2 a1_1_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_1_chk_2
    (a1_1_step_2.symm ▸ a1_1_no_3)
private theorem a1_1_step_1 : (a1_1_m1).subMask a1_1_r1 = a1_1_m2 := by rfl
private theorem a1_1_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_1_m1 a1_1_r1 = true := by rfl
private theorem a1_1_no_1 : NoCliqueM10 rowB10 12 a1_1_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_1_m1 a1_1_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_1_chk_1
    (a1_1_step_1.symm ▸ a1_1_no_2)
private theorem a1_1_step_0 : ((maskA1 1)).subMask a1_1_r0 = a1_1_m1 := by rfl
private theorem a1_1_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskA1 1) a1_1_r0 = true := by rfl
private theorem a1_no_1 : NoCliqueM10 rowB10 12 (maskA1 1) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA1 1) a1_1_r0
    (maskA1_bd ⟨1, by decide⟩) (by unfold M10.bounded; decide) (by rfl) a1_1_chk_0
    (a1_1_step_0.symm ▸ a1_1_no_1)

private def a1_2_m1 : M10 := ⟨0x0,0x0,0x0,0x0,0x9000021022010,0x4000000000000,0x120002084440000,0x1000350000000240,0x16d4300880022530,0xcea00204043d2c⟩
private def a1_2_m2 : M10 := ⟨0x0,0x0,0x0,0x0,0x20000010,0x4000000000000,0x120002084440000,0x1000350000000240,0x16d4300880022530,0xcea00204043d2c⟩
private def a1_2_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x440084000090000,0x4040200129b9c24,0x8f380b210141009,0x5088,0x0⟩
private def a1_2_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x9000001022000,0x0,0x0,0x0,0x0,0x0⟩
private theorem a1_2_end_eq : ((maskA1 2)).subMask (greedy10 rowR10 11 (maskA1 2)) = a1_2_m2 := by rfl
private theorem a1_2_no_2 : NoCliqueM10 rowB10 12 a1_2_m2 :=
  a1_2_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA1 2) (maskA1_bd ⟨2, by decide⟩)
private theorem a1_2_step_1 : (a1_2_m1).subMask a1_2_r1 = a1_2_m2 := by rfl
private theorem a1_2_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_2_m1 a1_2_r1 = true := by rfl
private theorem a1_2_no_1 : NoCliqueM10 rowB10 12 a1_2_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_2_m1 a1_2_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_2_chk_1
    (a1_2_step_1.symm ▸ a1_2_no_2)
private theorem a1_2_step_0 : ((maskA1 2)).subMask a1_2_r0 = a1_2_m1 := by rfl
private theorem a1_2_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskA1 2) a1_2_r0 = true := by rfl
private theorem a1_no_2 : NoCliqueM10 rowB10 12 (maskA1 2) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA1 2) a1_2_r0
    (maskA1_bd ⟨2, by decide⟩) (by unfold M10.bounded; decide) (by rfl) a1_2_chk_0
    (a1_2_step_0.symm ▸ a1_2_no_1)

private theorem a1_3_ok : checkAuto10 rowB10 rowR10 12 (maskA1 3) = true := by rfl
private theorem a1_no_3 : NoCliqueM10 rowB10 12 (maskA1 3) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 (maskA1 3) (maskA1_bd ⟨3, by decide⟩) a1_3_ok

private theorem a1_4_ok : checkAuto10 rowB10 rowR10 12 (maskA1 4) = true := by rfl
private theorem a1_no_4 : NoCliqueM10 rowB10 12 (maskA1 4) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 (maskA1 4) (maskA1_bd ⟨4, by decide⟩) a1_4_ok

private theorem a1_5_ok : checkAuto10 rowB10 rowR10 12 (maskA1 5) = true := by rfl
private theorem a1_no_5 : NoCliqueM10 rowB10 12 (maskA1 5) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 (maskA1 5) (maskA1_bd ⟨5, by decide⟩) a1_5_ok

private theorem a1_6_ok : checkAuto10 rowB10 rowR10 12 (maskA1 6) = true := by rfl
private theorem a1_no_6 : NoCliqueM10 rowB10 12 (maskA1 6) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 (maskA1 6) (maskA1_bd ⟨6, by decide⟩) a1_6_ok

private theorem a1_7_ok : checkAuto10 rowB10 rowR10 12 (maskA1 7) = true := by rfl
private theorem a1_no_7 : NoCliqueM10 rowB10 12 (maskA1 7) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 (maskA1 7) (maskA1_bd ⟨7, by decide⟩) a1_7_ok

private theorem a1_8_ok : checkAuto10 rowB10 rowR10 12 (maskA1 8) = true := by rfl
private theorem a1_no_8 : NoCliqueM10 rowB10 12 (maskA1 8) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 (maskA1 8) (maskA1_bd ⟨8, by decide⟩) a1_8_ok

private theorem a1_9_ok : checkAuto10 rowB10 rowR10 12 (maskA1 9) = true := by rfl
private theorem a1_no_9 : NoCliqueM10 rowB10 12 (maskA1 9) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 (maskA1 9) (maskA1_bd ⟨9, by decide⟩) a1_9_ok

theorem a1_orbit_no_k12_part1 (i : Nat) (hlo : 1 ≤ i) (hhi : i < 10) : NoCliqueM10 rowB10 12 (maskA1 i) := by
  match i with
  | 0 => omega
  | 1 => exact a1_no_1
  | 2 => exact a1_no_2
  | 3 => exact a1_no_3
  | 4 => exact a1_no_4
  | 5 => exact a1_no_5
  | 6 => exact a1_no_6
  | 7 => exact a1_no_7
  | 8 => exact a1_no_8
  | 9 => exact a1_no_9
  | _ + 10 => omega

end LeapsInBounds.Proofs.Ramsey715.BlueA1
