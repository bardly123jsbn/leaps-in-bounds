import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueB6
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def b14_m1 : M10 := ⟨0x10215400000,0x100000880000010,0x1000200011184c2,0x360000920002029,0x602ab9200000001,0x1000408550423558,0x500618000000,0xa0000000,0x1009931332008642,0xc488899090a0⟩
private def b14_m2 : M10 := ⟨0x0,0x0,0x402,0x200000000000008,0x602028000000000,0x1000000000422108,0x500000000000,0xa0000000,0x1009931332008642,0xc488899090a0⟩
private def b14_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x1040000000000,0x24000032d0000,0x0,0x0⟩
private def b14_r1 : M10 := ⟨0x10215400000,0x100000880000010,0x1000200011180c0,0x160000920002021,0xa91200000001,0x408550001450,0x618000000,0x0,0x0,0x0⟩
private theorem b14_end_eq : ((maskBase 14)).subMask (greedy10 rowR10 11 (maskBase 14)) = b14_m2 := by rfl
private theorem b14_no_2 : NoCliqueM10 rowB10 12 b14_m2 :=
  b14_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 14) (maskBase_bd ⟨14, by decide⟩)
private theorem b14_step_1 : (b14_m1).subMask b14_r1 = b14_m2 := by rfl
private theorem b14_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b14_m1 b14_r1 = true := by rfl
private theorem b14_no_1 : NoCliqueM10 rowB10 12 b14_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b14_m1 b14_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b14_chk_1
    (b14_step_1.symm ▸ b14_no_2)
private theorem b14_step_0 : ((maskBase 14)).subMask b14_r0 = b14_m1 := by rfl
private theorem b14_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 14) b14_r0 = true := by rfl
theorem base_no_k12_14 : NoCliqueM10 rowB10 12 (maskBase 14) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 14) b14_r0
    (maskBase_bd ⟨14, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b14_chk_0
    (b14_step_0.symm ▸ b14_no_1)

private def b15_m1 : M10 := ⟨0x10014000000,0x1000814080000000,0x1100026601199480,0x664005810000240,0xe40883100204200,0x1200408dd142a555,0x540445000000c,0x1400420140050000,0x9d00314208402,0x10468008b810a0⟩
private def b15_m2 : M10 := ⟨0x10014000000,0x1000814080000000,0x1100026601199480,0x664005810000240,0xe40883100204200,0x1200408dd142a555,0x100001000000c,0x1400420140010000,0x9d00314208402,0x10468008b810a0⟩
private def b15_m3 : M10 := ⟨0x10014000000,0x1000814080000000,0x1100026601199480,0x664005810000240,0x883100204200,0x1200408540408050,0x100000000000c,0x1400420140010000,0x9d00314208402,0x10468008b810a0⟩
private def b15_m4 : M10 := ⟨0x0,0x0,0x2000080000,0x40000800000000,0x100000000,0x1200408540408050,0x100000000000c,0x1400420140010000,0x9d00314208402,0x10468008b810a0⟩
private def b15_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x22000001200000,0x200,0x0⟩
private def b15_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x4404440000000,0x40000,0x0,0x0⟩
private def b15_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0xe40000000000000,0x891022505,0x10000000,0x0,0x0,0x0⟩
private def b15_r3 : M10 := ⟨0x10014000000,0x1000814080000000,0x1100024601119480,0x624005010000240,0x883000204200,0x0,0x0,0x0,0x0,0x0⟩
private theorem b15_end_eq : ((maskBase 15)).subMask (greedy10 rowR10 11 (maskBase 15)) = b15_m4 := by rfl
private theorem b15_no_4 : NoCliqueM10 rowB10 12 b15_m4 :=
  b15_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 15) (maskBase_bd ⟨15, by decide⟩)
private theorem b15_step_3 : (b15_m3).subMask b15_r3 = b15_m4 := by rfl
private theorem b15_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b15_m3 b15_r3 = true := by rfl
private theorem b15_no_3 : NoCliqueM10 rowB10 12 b15_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b15_m3 b15_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b15_chk_3
    (b15_step_3.symm ▸ b15_no_4)
private theorem b15_step_2 : (b15_m2).subMask b15_r2 = b15_m3 := by rfl
private theorem b15_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b15_m2 b15_r2 = true := by rfl
private theorem b15_no_2 : NoCliqueM10 rowB10 12 b15_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b15_m2 b15_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b15_chk_2
    (b15_step_2.symm ▸ b15_no_3)
private theorem b15_step_1 : (b15_m1).subMask b15_r1 = b15_m2 := by rfl
private theorem b15_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b15_m1 b15_r1 = true := by rfl
private theorem b15_no_1 : NoCliqueM10 rowB10 12 b15_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b15_m1 b15_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b15_chk_1
    (b15_step_1.symm ▸ b15_no_2)
private theorem b15_step_0 : ((maskBase 15)).subMask b15_r0 = b15_m1 := by rfl
private theorem b15_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 15) b15_r0 = true := by rfl
theorem base_no_k12_15 : NoCliqueM10 rowB10 12 (maskBase 15) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 15) b15_r0
    (maskBase_bd ⟨15, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b15_chk_0
    (b15_step_0.symm ▸ b15_no_1)

private def b16_m1 : M10 := ⟨0x10200000000,0x1000014080000000,0x200822600133402,0x132001920008069,0xb42218200200001,0x8408d5942b555,0x501420800024c,0x1022020000800000,0x1001c30236200442,0x8388882850a0⟩
private def b16_m2 : M10 := ⟨0x10200000000,0x1000014080000000,0x200822600133402,0x132001920008069,0xb42218200200001,0x40045942b555,0x1014200000200,0x1022020000800000,0x1001c30236200442,0x8388882850a0⟩
private def b16_m3 : M10 := ⟨0x200000000,0x0,0x2000,0x102000000000040,0x42000000000000,0x400419409400,0x1014200000200,0x1022020000800000,0x1001c30236200442,0x8388882850a0⟩
private def b16_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x8000000000000,0x40121040000,0x0,0x0⟩
private def b16_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x8008900000000,0x400000800004c,0x0,0x0,0x0⟩
private def b16_r2 : M10 := ⟨0x10000000000,0x1000014080000000,0x200822600131402,0x30001920008029,0xb00218200200001,0x40022155,0x0,0x0,0x0,0x0⟩
private theorem b16_end_eq : ((maskBase 16)).subMask (greedy10 rowR10 11 (maskBase 16)) = b16_m3 := by rfl
private theorem b16_no_3 : NoCliqueM10 rowB10 12 b16_m3 :=
  b16_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 16) (maskBase_bd ⟨16, by decide⟩)
private theorem b16_step_2 : (b16_m2).subMask b16_r2 = b16_m3 := by rfl
private theorem b16_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b16_m2 b16_r2 = true := by rfl
private theorem b16_no_2 : NoCliqueM10 rowB10 12 b16_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b16_m2 b16_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b16_chk_2
    (b16_step_2.symm ▸ b16_no_3)
private theorem b16_step_1 : (b16_m1).subMask b16_r1 = b16_m2 := by rfl
private theorem b16_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b16_m1 b16_r1 = true := by rfl
private theorem b16_no_1 : NoCliqueM10 rowB10 12 b16_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b16_m1 b16_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b16_chk_1
    (b16_step_1.symm ▸ b16_no_2)
private theorem b16_step_0 : ((maskBase 16)).subMask b16_r0 = b16_m1 := by rfl
private theorem b16_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 16) b16_r0 = true := by rfl
theorem base_no_k12_16 : NoCliqueM10 rowB10 12 (maskBase 16) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 16) b16_r0
    (maskBase_bd ⟨16, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b16_chk_0
    (b16_step_0.symm ▸ b16_no_1)

end LeapsInBounds.Proofs.Ramsey715.BlueB6
