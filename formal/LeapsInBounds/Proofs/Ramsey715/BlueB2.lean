import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueB2
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def b2_m1 : M10 := ⟨0x8200011b4ad0000,0x15a501c008000000,0x1580002201999044,0x1007006811011321,0x514000a10000021,0x18002088c4002a50,0x128e00f048001144,0x12000701f0208000,0x80a429011000200,0x10048924000⟩
private def b2_m2 : M10 := ⟨0x8200011b4ad0000,0x15a501c008000000,0x1580002201999044,0x1007006811011321,0x514000a10000021,0x8002088c4002a50,0x128e004008000104,0x12000701f0208000,0x80a429011000200,0x10048924000⟩
private def b2_m3 : M10 := ⟨0x8200011b4ad0000,0x15a501c008000000,0x1580002201999044,0x1007006811011321,0x400000810000021,0x200044000050,0x128e004008000104,0x12000701f0208000,0x80a429011000200,0x10048924000⟩
private def b2_m4 : M10 := ⟨0x20000000,0x480004008000000,0x100044,0x1000,0x400000810000000,0x200044000050,0x128e004008000104,0x12000701f0208000,0x80a429011000200,0x10048924000⟩
private def b2_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x10850000000000,0x8040000,0x0,0x0⟩
private def b2_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x1000000000000000,0xb040001040,0x0,0x0,0x0⟩
private def b2_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0x114000200000000,0x800008880002a00,0x0,0x0,0x0,0x0⟩
private def b2_r3 : M10 := ⟨0x820001194ad0000,0x1125018000000000,0x1580002201899000,0x1007006811010321,0x21,0x0,0x0,0x0,0x0,0x0⟩
private theorem b2_end_eq : ((maskBase 2)).subMask (greedy10 rowR10 11 (maskBase 2)) = b2_m4 := by rfl
private theorem b2_no_4 : NoCliqueM10 rowB10 12 b2_m4 :=
  b2_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 2) (maskBase_bd ⟨2, by decide⟩)
private theorem b2_step_3 : (b2_m3).subMask b2_r3 = b2_m4 := by rfl
private theorem b2_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b2_m3 b2_r3 = true := by rfl
private theorem b2_no_3 : NoCliqueM10 rowB10 12 b2_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b2_m3 b2_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b2_chk_3
    (b2_step_3.symm ▸ b2_no_4)
private theorem b2_step_2 : (b2_m2).subMask b2_r2 = b2_m3 := by rfl
private theorem b2_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b2_m2 b2_r2 = true := by rfl
private theorem b2_no_2 : NoCliqueM10 rowB10 12 b2_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b2_m2 b2_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b2_chk_2
    (b2_step_2.symm ▸ b2_no_3)
private theorem b2_step_1 : (b2_m1).subMask b2_r1 = b2_m2 := by rfl
private theorem b2_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b2_m1 b2_r1 = true := by rfl
private theorem b2_no_1 : NoCliqueM10 rowB10 12 b2_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b2_m1 b2_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b2_chk_1
    (b2_step_1.symm ▸ b2_no_2)
private theorem b2_step_0 : ((maskBase 2)).subMask b2_r0 = b2_m1 := by rfl
private theorem b2_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 2) b2_r0 = true := by rfl
theorem base_no_k12_2 : NoCliqueM10 rowB10 12 (maskBase 2) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 2) b2_r0
    (maskBase_bd ⟨2, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b2_chk_0
    (b2_step_0.symm ▸ b2_no_1)

private def b3_m1 : M10 := ⟨0x11a7a80000,0x15a00d000000020a,0x40021200108b844,0x3400218101192d,0xa90001202100104,0x800048488143a09,0x100e058250001104,0x11000701c1208000,0x80a12810e000214,0x4180481a1010⟩
private def b3_m2 : M10 := ⟨0x11a7a80000,0x15a00d000000020a,0x40021200108b844,0x3400218101192d,0xa90001202100104,0x800048488143a09,0x100c040000001104,0x11000701c1208000,0x80a12810e000214,0x4180481a1010⟩
private def b3_m3 : M10 := ⟨0x11a7a80000,0x15a00d000000020a,0x40021200108b844,0x3400218101192d,0xa90001202100104,0x40400001a09,0x100c040000000000,0x11000701c1208000,0x80a12810e000214,0x4180481a1010⟩
private def b3_m4 : M10 := ⟨0x11a7a80000,0x15a00d000000020a,0x212000000844,0x11020,0x2000100,0x40400001a01,0x100c040000000000,0x11000701c1208000,0x80a12810e000214,0x4180481a1010⟩
private def b3_m5 : M10 := ⟨0x1000080000,0x400040000000000,0x212000000000,0x11020,0x2000100,0x40400001a01,0x100c040000000000,0x11000701c1208000,0x80a12810e000214,0x4180481a1010⟩
private def b3_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x90000000000000,0x10040000,0x0,0x0⟩
private def b3_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x2018250000000,0x0,0x0,0x0⟩
private def b3_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x800008088142000,0x1104,0x0,0x0,0x0⟩
private def b3_r3 : M10 := ⟨0x0,0x0,0x40000000108b000,0x3400218100090d,0xa90001200100004,0x8,0x0,0x0,0x0,0x0⟩
private def b3_r4 : M10 := ⟨0x1a7a00000,0x11a009000000020a,0x844,0x0,0x0,0x0,0x0,0x0,0x0,0x0⟩
private theorem b3_end_eq : ((maskBase 3)).subMask (greedy10 rowR10 11 (maskBase 3)) = b3_m5 := by rfl
private theorem b3_no_5 : NoCliqueM10 rowB10 12 b3_m5 :=
  b3_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 3) (maskBase_bd ⟨3, by decide⟩)
private theorem b3_step_4 : (b3_m4).subMask b3_r4 = b3_m5 := by rfl
private theorem b3_chk_4 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b3_m4 b3_r4 = true := by rfl
private theorem b3_no_4 : NoCliqueM10 rowB10 12 b3_m4 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b3_m4 b3_r4
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b3_chk_4
    (b3_step_4.symm ▸ b3_no_5)
private theorem b3_step_3 : (b3_m3).subMask b3_r3 = b3_m4 := by rfl
private theorem b3_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b3_m3 b3_r3 = true := by rfl
private theorem b3_no_3 : NoCliqueM10 rowB10 12 b3_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b3_m3 b3_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b3_chk_3
    (b3_step_3.symm ▸ b3_no_4)
private theorem b3_step_2 : (b3_m2).subMask b3_r2 = b3_m3 := by rfl
private theorem b3_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b3_m2 b3_r2 = true := by rfl
private theorem b3_no_2 : NoCliqueM10 rowB10 12 b3_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b3_m2 b3_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b3_chk_2
    (b3_step_2.symm ▸ b3_no_3)
private theorem b3_step_1 : (b3_m1).subMask b3_r1 = b3_m2 := by rfl
private theorem b3_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b3_m1 b3_r1 = true := by rfl
private theorem b3_no_1 : NoCliqueM10 rowB10 12 b3_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b3_m1 b3_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b3_chk_1
    (b3_step_1.symm ▸ b3_no_2)
private theorem b3_step_0 : ((maskBase 3)).subMask b3_r0 = b3_m1 := by rfl
private theorem b3_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 3) b3_r0 = true := by rfl
theorem base_no_k12_3 : NoCliqueM10 rowB10 12 (maskBase 3) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 3) b3_r0
    (maskBase_bd ⟨3, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b3_chk_0
    (b3_step_0.symm ▸ b3_no_1)

end LeapsInBounds.Proofs.Ramsey715.BlueB2
