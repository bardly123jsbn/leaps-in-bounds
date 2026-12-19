import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueB7
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def b17_m1 : M10 := ⟨0x10000000000,0x80000010,0x300020400180402,0x24200593000b268,0x400080302000201,0x4000c8022110,0x5000000100c,0x402020000804000,0x100114012e208600,0x10810080b9d020⟩
private def b17_m2 : M10 := ⟨0x10000000000,0x0,0x0,0x0,0x400080100000000,0x4000c8022110,0x5000000100c,0x402020000804000,0x100114012e208600,0x10810080b9d020⟩
private def b17_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x42830000000000,0x1208008811409001,0x8000000000,0x1212d0000,0x0,0x0⟩
private def b17_r1 : M10 := ⟨0x0,0x80000010,0x300020400180402,0x24200593000b268,0x202000201,0x0,0x0,0x0,0x0,0x0⟩
private theorem b17_end_eq : ((maskBase 17)).subMask (greedy10 rowR10 11 (maskBase 17)) = b17_m2 := by rfl
private theorem b17_no_2 : NoCliqueM10 rowB10 12 b17_m2 :=
  b17_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 17) (maskBase_bd ⟨17, by decide⟩)
private theorem b17_step_1 : (b17_m1).subMask b17_r1 = b17_m2 := by rfl
private theorem b17_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b17_m1 b17_r1 = true := by rfl
private theorem b17_no_1 : NoCliqueM10 rowB10 12 b17_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b17_m1 b17_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b17_chk_1
    (b17_step_1.symm ▸ b17_no_2)
private theorem b17_step_0 : ((maskBase 17)).subMask b17_r0 = b17_m1 := by rfl
private theorem b17_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 17) b17_r0 = true := by rfl
theorem base_no_k12_17 : NoCliqueM10 rowB10 12 (maskBase 17) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 17) b17_r0
    (maskBase_bd ⟨17, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b17_chk_0
    (b17_step_0.symm ▸ b17_no_1)

private def b18_m1 : M10 := ⟨0x0,0x1000000000000000,0x13008200001184c8,0x36600400000b269,0x940a39202204201,0x120800055100a109,0xc000600001284,0x14000000b02d0000,0x1009c71332208642,0x1007880039c000⟩
private def b18_m2 : M10 := ⟨0x0,0x1000000000000000,0x13008200001184c8,0x36600400000b269,0x940a39202204201,0x120800055100a109,0x600001284,0x14000000a0000000,0x1009c71332208642,0x1007880039c000⟩
private def b18_m3 : M10 := ⟨0x0,0x1000000000000000,0x13008200001184c8,0x36600400000b269,0x29000204201,0x208000400000100,0x600001084,0x14000000a0000000,0x1009c71332208642,0x1007880039c000⟩
private def b18_m4 : M10 := ⟨0x0,0x0,0x0,0x8000,0x29000000000,0x208000400000100,0x600001084,0x14000000a0000000,0x1009c71332208642,0x1007880039c000⟩
private def b18_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20060140000000,0x0,0x0⟩
private def b18_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0xc000000000000,0x102d0000,0x0,0x0⟩
private def b18_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0x940a10202000000,0x100000015100a009,0x200,0x0,0x0,0x0⟩
private def b18_r3 : M10 := ⟨0x0,0x1000000000000000,0x13008200001184c8,0x366004000003269,0x204201,0x0,0x0,0x0,0x0,0x0⟩
private theorem b18_end_eq : ((maskBase 18)).subMask (greedy10 rowR10 11 (maskBase 18)) = b18_m4 := by rfl
private theorem b18_no_4 : NoCliqueM10 rowB10 12 b18_m4 :=
  b18_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 18) (maskBase_bd ⟨18, by decide⟩)
private theorem b18_step_3 : (b18_m3).subMask b18_r3 = b18_m4 := by rfl
private theorem b18_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b18_m3 b18_r3 = true := by rfl
private theorem b18_no_3 : NoCliqueM10 rowB10 12 b18_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b18_m3 b18_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b18_chk_3
    (b18_step_3.symm ▸ b18_no_4)
private theorem b18_step_2 : (b18_m2).subMask b18_r2 = b18_m3 := by rfl
private theorem b18_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b18_m2 b18_r2 = true := by rfl
private theorem b18_no_2 : NoCliqueM10 rowB10 12 b18_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b18_m2 b18_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b18_chk_2
    (b18_step_2.symm ▸ b18_no_3)
private theorem b18_step_1 : (b18_m1).subMask b18_r1 = b18_m2 := by rfl
private theorem b18_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b18_m1 b18_r1 = true := by rfl
private theorem b18_no_1 : NoCliqueM10 rowB10 12 b18_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b18_m1 b18_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b18_chk_1
    (b18_step_1.symm ▸ b18_no_2)
private theorem b18_step_0 : ((maskBase 18)).subMask b18_r0 = b18_m1 := by rfl
private theorem b18_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 18) b18_r0 = true := by rfl
theorem base_no_k12_18 : NoCliqueM10 rowB10 12 (maskBase 18) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 18) b18_r0
    (maskBase_bd ⟨18, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b18_chk_0
    (b18_step_0.symm ▸ b18_no_1)

private theorem b19_ok : checkAuto10 rowB10 rowR10 12 (maskBase 19) = true := by rfl
theorem base_no_k12_19 : NoCliqueM10 rowB10 12 (maskBase 19) :=
  checkAuto10_sound rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 12 (maskBase 19) (maskBase_bd ⟨19, by decide⟩) b19_ok

end LeapsInBounds.Proofs.Ramsey715.BlueB7
