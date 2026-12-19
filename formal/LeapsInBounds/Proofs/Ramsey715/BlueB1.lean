import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueB1
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def b1_m1 : M10 := ⟨0x200011b3210000,0x14206cc008200000,0x110003220019b844,0x33700099000132c,0xab4019b10000000,0x1800040ccc142a51,0xa853240001144,0x102000199080000,0x2999111000014,0x44048ca9000⟩
private def b1_m2 : M10 := ⟨0x200011b3210000,0x14206cc008200000,0x110003220019b844,0x33700099000132c,0xab4019b10000000,0x1800040ccc142a51,0xa841040001144,0x102000199080000,0x2999111000014,0x44048ca9000⟩
private def b1_m3 : M10 := ⟨0x200011b3210000,0x14206cc008200000,0x110003220019b844,0x33700099000132c,0xab4019b10000000,0x800040ccc142a51,0xa841000001004,0x102000199080000,0x2999111000014,0x44048ca9000⟩
private def b1_m4 : M10 := ⟨0x200011b3210000,0x14206cc008200000,0x110003220019b844,0x33700099000132c,0xab4019b10000000,0x4cc142a51,0xa841000001004,0x102000199080000,0x2999111000014,0x44048ca9000⟩
private def b1_m5 : M10 := ⟨0x200011b3210000,0x14206cc008200000,0x110003220019b844,0x33700099000132c,0xab4019b10000000,0x440000a51,0xa841000001004,0x102000199080000,0x2999111000014,0x44048ca9000⟩
private def b1_m6 : M10 := ⟨0x200011b3210000,0x14206cc008200000,0x110003220019b844,0x33700099000132c,0x880010b10000000,0x440000241,0xa841000001004,0x102000199080000,0x2999111000014,0x44048ca9000⟩
private def b1_m7 : M10 := ⟨0x200000b3210000,0x20200000200000,0x1000000000000000,0x2000800000000,0x880010200000000,0x440000241,0xa841000001004,0x102000199080000,0x2999111000014,0x44048ca9000⟩
private def b1_m8 : M10 := ⟨0x20000000000000,0x20200000200000,0x1000000000000000,0x2000800000000,0x880010200000000,0x440000241,0xa841000001004,0x102000199080000,0x2999111000014,0x44048ca9000⟩
private def b1_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x228000,0x0,0x0⟩
private def b1_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x12200000000,0x0,0x0,0x0⟩
private def b1_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x1000000000000000,0x40000140,0x0,0x0,0x0⟩
private def b1_r3 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x800040800000000,0x0,0x0,0x0,0x0⟩
private def b1_r4 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x8c142000,0x0,0x0,0x0,0x0⟩
private def b1_r5 : M10 := ⟨0x0,0x0,0x0,0x0,0x234009000000000,0x810,0x0,0x0,0x0,0x0⟩
private def b1_r6 : M10 := ⟨0x1100000000,0x14004cc008000000,0x10003220019b844,0x33500019000132c,0x910000000,0x0,0x0,0x0,0x0,0x0⟩
private def b1_r7 : M10 := ⟨0xb3210000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0⟩
private theorem b1_end_eq : ((maskBase 1)).subMask (greedy10 rowR10 11 (maskBase 1)) = b1_m8 := by rfl
private theorem b1_no_8 : NoCliqueM10 rowB10 12 b1_m8 :=
  b1_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 1) (maskBase_bd ⟨1, by decide⟩)
private theorem b1_step_7 : (b1_m7).subMask b1_r7 = b1_m8 := by rfl
private theorem b1_chk_7 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b1_m7 b1_r7 = true := by rfl
private theorem b1_no_7 : NoCliqueM10 rowB10 12 b1_m7 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b1_m7 b1_r7
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b1_chk_7
    (b1_step_7.symm ▸ b1_no_8)
private theorem b1_step_6 : (b1_m6).subMask b1_r6 = b1_m7 := by rfl
private theorem b1_chk_6 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b1_m6 b1_r6 = true := by rfl
private theorem b1_no_6 : NoCliqueM10 rowB10 12 b1_m6 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b1_m6 b1_r6
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b1_chk_6
    (b1_step_6.symm ▸ b1_no_7)
private theorem b1_step_5 : (b1_m5).subMask b1_r5 = b1_m6 := by rfl
private theorem b1_chk_5 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b1_m5 b1_r5 = true := by rfl
private theorem b1_no_5 : NoCliqueM10 rowB10 12 b1_m5 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b1_m5 b1_r5
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b1_chk_5
    (b1_step_5.symm ▸ b1_no_6)
private theorem b1_step_4 : (b1_m4).subMask b1_r4 = b1_m5 := by rfl
private theorem b1_chk_4 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b1_m4 b1_r4 = true := by rfl
private theorem b1_no_4 : NoCliqueM10 rowB10 12 b1_m4 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b1_m4 b1_r4
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b1_chk_4
    (b1_step_4.symm ▸ b1_no_5)
private theorem b1_step_3 : (b1_m3).subMask b1_r3 = b1_m4 := by rfl
private theorem b1_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b1_m3 b1_r3 = true := by rfl
private theorem b1_no_3 : NoCliqueM10 rowB10 12 b1_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b1_m3 b1_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b1_chk_3
    (b1_step_3.symm ▸ b1_no_4)
private theorem b1_step_2 : (b1_m2).subMask b1_r2 = b1_m3 := by rfl
private theorem b1_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b1_m2 b1_r2 = true := by rfl
private theorem b1_no_2 : NoCliqueM10 rowB10 12 b1_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b1_m2 b1_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b1_chk_2
    (b1_step_2.symm ▸ b1_no_3)
private theorem b1_step_1 : (b1_m1).subMask b1_r1 = b1_m2 := by rfl
private theorem b1_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b1_m1 b1_r1 = true := by rfl
private theorem b1_no_1 : NoCliqueM10 rowB10 12 b1_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b1_m1 b1_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b1_chk_1
    (b1_step_1.symm ▸ b1_no_2)
private theorem b1_step_0 : ((maskBase 1)).subMask b1_r0 = b1_m1 := by rfl
private theorem b1_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 1) b1_r0 = true := by rfl
theorem base_no_k12_1 : NoCliqueM10 rowB10 12 (maskBase 1) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 1) b1_r0
    (maskBase_bd ⟨1, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b1_chk_0
    (b1_step_0.symm ▸ b1_no_1)

end LeapsInBounds.Proofs.Ramsey715.BlueB1
