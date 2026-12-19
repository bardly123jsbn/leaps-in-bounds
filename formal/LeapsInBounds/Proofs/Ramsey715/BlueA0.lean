import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueA0
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private theorem a2_b4_ok : checkAuto10 rowB10 rowR10 12 maskA2_b4 = true := by rfl
theorem a2_b4_no_k12 : NoCliqueM10 rowB10 12 maskA2_b4 :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 maskA2_b4 (maskA2_b4_bd) a2_b4_ok

private theorem a2_0_ok : checkAuto10 rowB10 rowR10 11 (maskA2 0) = true := by rfl
private theorem a2_no_0 : NoCliqueM10 rowB10 11 (maskA2 0) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA2 0) (maskA2_bd ⟨0, by decide⟩) a2_0_ok

private theorem a2_1_ok : checkAuto10 rowB10 rowR10 11 (maskA2 1) = true := by rfl
private theorem a2_no_1 : NoCliqueM10 rowB10 11 (maskA2 1) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA2 1) (maskA2_bd ⟨1, by decide⟩) a2_1_ok

private theorem a2_2_ok : checkAuto10 rowB10 rowR10 11 (maskA2 2) = true := by rfl
private theorem a2_no_2 : NoCliqueM10 rowB10 11 (maskA2 2) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA2 2) (maskA2_bd ⟨2, by decide⟩) a2_2_ok

private theorem a2_3_ok : checkAuto10 rowB10 rowR10 11 (maskA2 3) = true := by rfl
private theorem a2_no_3 : NoCliqueM10 rowB10 11 (maskA2 3) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA2 3) (maskA2_bd ⟨3, by decide⟩) a2_3_ok

private theorem a2_4_ok : checkAuto10 rowB10 rowR10 11 (maskA2 4) = true := by rfl
private theorem a2_no_4 : NoCliqueM10 rowB10 11 (maskA2 4) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA2 4) (maskA2_bd ⟨4, by decide⟩) a2_4_ok

private theorem a2_5_ok : checkAuto10 rowB10 rowR10 11 (maskA2 5) = true := by rfl
private theorem a2_no_5 : NoCliqueM10 rowB10 11 (maskA2 5) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA2 5) (maskA2_bd ⟨5, by decide⟩) a2_5_ok

private theorem a2_6_ok : checkAuto10 rowB10 rowR10 11 (maskA2 6) = true := by rfl
private theorem a2_no_6 : NoCliqueM10 rowB10 11 (maskA2 6) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA2 6) (maskA2_bd ⟨6, by decide⟩) a2_6_ok

private def a1_0_m1 : M10 := ⟨0x0,0x0,0x0,0x0,0xe7808ff0c3010,0x1861fc205ce40c3,0x8000003a4ff383e,0x10e7393e01000092,0x4e02148803c43b1,0xccf80e24082e49⟩
private def a1_0_m2 : M10 := ⟨0x0,0x0,0x0,0x0,0xe7808ff0c3010,0x1861fc205ce40c3,0x8000003a4ff383e,0x10e7393e01000092,0x4e02148803c42b0,0xccf80e24082e49⟩
private def a1_0_m3 : M10 := ⟨0x0,0x0,0x0,0x0,0xe7808ff0c3010,0x1861fc205ce40c3,0x8000003a4ff383e,0x1003393e01000092,0x4e02148803c42b0,0xccf80e24082e49⟩
private def a1_0_m4 : M10 := ⟨0x0,0x0,0x0,0x0,0xe7808ff0c3010,0x1861fc205ce40c3,0x8000003a4ff383e,0x1000093e01000092,0x4e02148803c42b0,0xccf80e24082e49⟩
private def a1_0_m5 : M10 := ⟨0x0,0x0,0x0,0x0,0xe7808ff0c3010,0x1861fc205ce40c3,0x8000003a4ff383e,0x1000012201000092,0x4e02148803c42b0,0xccf80e24082e49⟩
private def a1_0_m6 : M10 := ⟨0x0,0x0,0x0,0x0,0xe7808ff0c3010,0x1861fc205ce40c3,0x3a4ff383e,0x1000012000000000,0x4e02148803c42b0,0xccf80e24082e49⟩
private def a1_0_m7 : M10 := ⟨0x0,0x0,0x0,0x0,0xe7808ff0c3010,0x1861fc205ce40c3,0x22034003e,0x1000012000000000,0x4e02148803c42b0,0xccf80e24082e49⟩
private def a1_0_m8 : M10 := ⟨0x0,0x0,0x0,0x0,0x58000000,0x8000004000,0x220340000,0x1000012000000000,0x4e02148803c42b0,0xccf80e24082e49⟩
private def a1_0_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x22400,0x0⟩
private def a1_0_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x101,0x0⟩
private def a1_0_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe4000000000000,0x0,0x0⟩
private def a1_0_r3 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3300000000000,0x0,0x0⟩
private def a1_0_r4 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x81c00000000,0x0,0x0⟩
private def a1_0_r5 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x800000000000000,0x201000092,0x0,0x0⟩
private def a1_0_r6 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x184cb3800,0x0,0x0,0x0⟩
private def a1_0_r7 : M10 := ⟨0x0,0x0,0x0,0x0,0xe7808a70c3010,0x1861f4205ce00c3,0x3e,0x0,0x0,0x0⟩
private theorem a1_0_end_eq : ((maskA1 0)).subMask (greedy10 rowR10 11 (maskA1 0)) = a1_0_m8 := by rfl
private theorem a1_0_no_8 : NoCliqueM10 rowB10 12 a1_0_m8 :=
  a1_0_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA1 0) (maskA1_bd ⟨0, by decide⟩)
private theorem a1_0_step_7 : (a1_0_m7).subMask a1_0_r7 = a1_0_m8 := by rfl
private theorem a1_0_chk_7 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_0_m7 a1_0_r7 = true := by rfl
private theorem a1_0_no_7 : NoCliqueM10 rowB10 12 a1_0_m7 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_0_m7 a1_0_r7
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_0_chk_7
    (a1_0_step_7.symm ▸ a1_0_no_8)
private theorem a1_0_step_6 : (a1_0_m6).subMask a1_0_r6 = a1_0_m7 := by rfl
private theorem a1_0_chk_6 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_0_m6 a1_0_r6 = true := by rfl
private theorem a1_0_no_6 : NoCliqueM10 rowB10 12 a1_0_m6 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_0_m6 a1_0_r6
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_0_chk_6
    (a1_0_step_6.symm ▸ a1_0_no_7)
private theorem a1_0_step_5 : (a1_0_m5).subMask a1_0_r5 = a1_0_m6 := by rfl
private theorem a1_0_chk_5 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_0_m5 a1_0_r5 = true := by rfl
private theorem a1_0_no_5 : NoCliqueM10 rowB10 12 a1_0_m5 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_0_m5 a1_0_r5
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_0_chk_5
    (a1_0_step_5.symm ▸ a1_0_no_6)
private theorem a1_0_step_4 : (a1_0_m4).subMask a1_0_r4 = a1_0_m5 := by rfl
private theorem a1_0_chk_4 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_0_m4 a1_0_r4 = true := by rfl
private theorem a1_0_no_4 : NoCliqueM10 rowB10 12 a1_0_m4 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_0_m4 a1_0_r4
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_0_chk_4
    (a1_0_step_4.symm ▸ a1_0_no_5)
private theorem a1_0_step_3 : (a1_0_m3).subMask a1_0_r3 = a1_0_m4 := by rfl
private theorem a1_0_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_0_m3 a1_0_r3 = true := by rfl
private theorem a1_0_no_3 : NoCliqueM10 rowB10 12 a1_0_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_0_m3 a1_0_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_0_chk_3
    (a1_0_step_3.symm ▸ a1_0_no_4)
private theorem a1_0_step_2 : (a1_0_m2).subMask a1_0_r2 = a1_0_m3 := by rfl
private theorem a1_0_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_0_m2 a1_0_r2 = true := by rfl
private theorem a1_0_no_2 : NoCliqueM10 rowB10 12 a1_0_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_0_m2 a1_0_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_0_chk_2
    (a1_0_step_2.symm ▸ a1_0_no_3)
private theorem a1_0_step_1 : (a1_0_m1).subMask a1_0_r1 = a1_0_m2 := by rfl
private theorem a1_0_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 a1_0_m1 a1_0_r1 = true := by rfl
private theorem a1_0_no_1 : NoCliqueM10 rowB10 12 a1_0_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 a1_0_m1 a1_0_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) a1_0_chk_1
    (a1_0_step_1.symm ▸ a1_0_no_2)
private theorem a1_0_step_0 : ((maskA1 0)).subMask a1_0_r0 = a1_0_m1 := by rfl
private theorem a1_0_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskA1 0) a1_0_r0 = true := by rfl
private theorem a1_no_0 : NoCliqueM10 rowB10 12 (maskA1 0) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskA1 0) a1_0_r0
    (maskA1_bd ⟨0, by decide⟩) (by unfold M10.bounded; decide) (by rfl) a1_0_chk_0
    (a1_0_step_0.symm ▸ a1_0_no_1)

theorem a2_orbit_no_k11 (i : Nat) (hi : i < 7) : NoCliqueM10 rowB10 11 (maskA2 i) := by
  match i with
  | 0 => exact a2_no_0
  | 1 => exact a2_no_1
  | 2 => exact a2_no_2
  | 3 => exact a2_no_3
  | 4 => exact a2_no_4
  | 5 => exact a2_no_5
  | 6 => exact a2_no_6
  | _ + 7 => omega

theorem a1_orbit_no_k12_part0 (i : Nat) (hi : i < 1) : NoCliqueM10 rowB10 12 (maskA1 i) := by
  match i with
  | 0 => exact a1_no_0
  | _ + 1 => omega

end LeapsInBounds.Proofs.Ramsey715.BlueA0
