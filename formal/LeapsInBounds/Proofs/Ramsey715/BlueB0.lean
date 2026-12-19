import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueB0
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def b0_m1 : M10 := ⟨0x9000001b5a92000,0x5256d4000009492,0x581010200099804,0x133000880015b4d,0xd20009910100125,0x80024044c001259,0x14059240000004,0x12000001c9200120,0xada8018000004,0x6004052d080⟩
private def b0_m2 : M10 := ⟨0x9000001b5a92000,0x5256d4000009492,0x581010200099804,0x133000880015b4d,0xd20009910100125,0x80024044c001259,0x4009240000000,0x12000001c9200120,0xada8018000004,0x6004052d080⟩
private def b0_m3 : M10 := ⟨0x9000001b5a92000,0x5256d4000009492,0x581010200099804,0x133000880015b4d,0xd20009910100125,0x240400000019,0x4009240000000,0x12000001c9200120,0xada8018000004,0x6004052d080⟩
private def b0_m4 : M10 := ⟨0x9000001b5a92000,0x5256d4000009492,0x581010200099804,0x133000880015b4d,0x800008010100005,0x240400000010,0x4009240000000,0x12000001c9200120,0xada8018000004,0x6004052d080⟩
private def b0_m5 : M10 := ⟨0xa0800000,0x0,0x8000,0x20000000000140,0x800008010100001,0x240400000010,0x4009240000000,0x12000001c9200120,0xada8018000004,0x6004052d080⟩
private def b0_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x1080000000000000,0x40800,0x0,0x0⟩
private def b0_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x10050000000004,0x0,0x0,0x0⟩
private def b0_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x80000004c001240,0x0,0x0,0x0,0x0⟩
private def b0_r3 : M10 := ⟨0x0,0x0,0x0,0x0,0x520001900000120,0x9,0x0,0x0,0x0,0x0⟩
private def b0_r4 : M10 := ⟨0x900000115292000,0x5256d4000009492,0x581010200091804,0x113000880015a0d,0x4,0x0,0x0,0x0,0x0,0x0⟩
private theorem b0_end_eq : ((maskBase 0)).subMask (greedy10 rowR10 11 (maskBase 0)) = b0_m5 := by rfl
private theorem b0_no_5 : NoCliqueM10 rowB10 12 b0_m5 :=
  b0_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 0) (maskBase_bd ⟨0, by decide⟩)
private theorem b0_step_4 : (b0_m4).subMask b0_r4 = b0_m5 := by rfl
private theorem b0_chk_4 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b0_m4 b0_r4 = true := by rfl
private theorem b0_no_4 : NoCliqueM10 rowB10 12 b0_m4 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b0_m4 b0_r4
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b0_chk_4
    (b0_step_4.symm ▸ b0_no_5)
private theorem b0_step_3 : (b0_m3).subMask b0_r3 = b0_m4 := by rfl
private theorem b0_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b0_m3 b0_r3 = true := by rfl
private theorem b0_no_3 : NoCliqueM10 rowB10 12 b0_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b0_m3 b0_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b0_chk_3
    (b0_step_3.symm ▸ b0_no_4)
private theorem b0_step_2 : (b0_m2).subMask b0_r2 = b0_m3 := by rfl
private theorem b0_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b0_m2 b0_r2 = true := by rfl
private theorem b0_no_2 : NoCliqueM10 rowB10 12 b0_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b0_m2 b0_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b0_chk_2
    (b0_step_2.symm ▸ b0_no_3)
private theorem b0_step_1 : (b0_m1).subMask b0_r1 = b0_m2 := by rfl
private theorem b0_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b0_m1 b0_r1 = true := by rfl
private theorem b0_no_1 : NoCliqueM10 rowB10 12 b0_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b0_m1 b0_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b0_chk_1
    (b0_step_1.symm ▸ b0_no_2)
private theorem b0_step_0 : ((maskBase 0)).subMask b0_r0 = b0_m1 := by rfl
private theorem b0_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 0) b0_r0 = true := by rfl
theorem base_no_k12_0 : NoCliqueM10 rowB10 12 (maskBase 0) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 0) b0_r0
    (maskBase_bd ⟨0, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b0_chk_0
    (b0_step_0.symm ▸ b0_no_1)

private def b8_m1 : M10 := ⟨0x20001000000000,0x28000820149a,0x580032201099840,0x226000981000824,0xea4008312100121,0x880142a51,0x290042018000000,0x13020200b0020000,0x85b8017000010,0x3c0408a8010⟩
private def b8_m2 : M10 := ⟨0x0,0x80,0x0,0x206000000000000,0x24000010100000,0x880140841,0x290042018000000,0x13020200b0020000,0x85b8017000010,0x3c0408a8010⟩
private def b8_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x180004004c000000,0x4040000040,0x120,0x0,0x0⟩
private def b8_r1 : M10 := ⟨0x20001000000000,0x28000820141a,0x580032201099840,0x20000981000824,0xe80008302000121,0x2210,0x0,0x0,0x0,0x0⟩
private theorem b8_end_eq : ((maskBase 8)).subMask (greedy10 rowR10 11 (maskBase 8)) = b8_m2 := by rfl
private theorem b8_no_2 : NoCliqueM10 rowB10 12 b8_m2 :=
  b8_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 8) (maskBase_bd ⟨8, by decide⟩)
private theorem b8_step_1 : (b8_m1).subMask b8_r1 = b8_m2 := by rfl
private theorem b8_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b8_m1 b8_r1 = true := by rfl
private theorem b8_no_1 : NoCliqueM10 rowB10 12 b8_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b8_m1 b8_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b8_chk_1
    (b8_step_1.symm ▸ b8_no_2)
private theorem b8_step_0 : ((maskBase 8)).subMask b8_r0 = b8_m1 := by rfl
private theorem b8_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 8) b8_r0 = true := by rfl
theorem base_no_k12_8 : NoCliqueM10 rowB10 12 (maskBase 8) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 8) b8_r0
    (maskBase_bd ⟨8, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b8_chk_0
    (b8_step_0.symm ▸ b8_no_1)

end LeapsInBounds.Proofs.Ramsey715.BlueB0
