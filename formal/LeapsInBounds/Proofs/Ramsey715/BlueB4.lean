import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueB4
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def b6_m1 : M10 := ⟨0x8200001b0000000,0x1000244000000288,0x401232200913804,0x1133002901010969,0xb30018200100001,0x48c4c143051,0x100881520c000044,0x1102070121060824,0x2c38016000014,0x3c008485090⟩
private def b6_m2 : M10 := ⟨0x8200001b0000000,0x1000244000000288,0x401232200913804,0x1133002901010969,0xb30018200100001,0x48c4c143051,0x1008010008000000,0x1102070121060824,0x2c38016000014,0x3c008485090⟩
private def b6_m3 : M10 := ⟨0x8200001b0000000,0x1000244000000288,0x401232200913804,0x1133002901010969,0x20018200100001,0x48000001040,0x1008010008000000,0x1102070121060824,0x2c38016000014,0x3c008485090⟩
private def b6_m4 : M10 := ⟨0x80000000,0x0,0x804,0x2800000000,0x20010000100000,0x48000001040,0x1008010008000000,0x1102070121060824,0x2c38016000014,0x3c008485090⟩
private def b6_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x216000000000000,0x8000,0x0,0x0⟩
private def b6_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x805204000044,0x0,0x0,0x0⟩
private def b6_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0xb10000000000000,0xc4c142011,0x0,0x0,0x0,0x0⟩
private def b6_r3 : M10 := ⟨0x820000130000000,0x1000244000000288,0x401232200913000,0x1133000101010969,0x8200000001,0x0,0x0,0x0,0x0,0x0⟩
private theorem b6_end_eq : ((maskBase 6)).subMask (greedy10 rowR10 11 (maskBase 6)) = b6_m4 := by rfl
private theorem b6_no_4 : NoCliqueM10 rowB10 12 b6_m4 :=
  b6_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 6) (maskBase_bd ⟨6, by decide⟩)
private theorem b6_step_3 : (b6_m3).subMask b6_r3 = b6_m4 := by rfl
private theorem b6_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b6_m3 b6_r3 = true := by rfl
private theorem b6_no_3 : NoCliqueM10 rowB10 12 b6_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b6_m3 b6_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b6_chk_3
    (b6_step_3.symm ▸ b6_no_4)
private theorem b6_step_2 : (b6_m2).subMask b6_r2 = b6_m3 := by rfl
private theorem b6_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b6_m2 b6_r2 = true := by rfl
private theorem b6_no_2 : NoCliqueM10 rowB10 12 b6_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b6_m2 b6_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b6_chk_2
    (b6_step_2.symm ▸ b6_no_3)
private theorem b6_step_1 : (b6_m1).subMask b6_r1 = b6_m2 := by rfl
private theorem b6_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b6_m1 b6_r1 = true := by rfl
private theorem b6_no_1 : NoCliqueM10 rowB10 12 b6_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b6_m1 b6_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b6_chk_1
    (b6_step_1.symm ▸ b6_no_2)
private theorem b6_step_0 : ((maskBase 6)).subMask b6_r0 = b6_m1 := by rfl
private theorem b6_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 6) b6_r0 = true := by rfl
theorem base_no_k12_6 : NoCliqueM10 rowB10 12 (maskBase 6) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 6) b6_r0
    (maskBase_bd ⟨6, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b6_chk_0
    (b6_step_0.symm ▸ b6_no_1)

private def b7_m1 : M10 := ⟨0x20001180000000,0x44000820820a,0x48103220191a844,0x1333004091015201,0x724000312000004,0x18002084cc101049,0x90013200000140,0x1302050058280804,0x21b810b000210,0x5c00000d090⟩
private def b7_m2 : M10 := ⟨0x20001180000000,0x44000820820a,0x48103220191a844,0x1333004091015201,0x24000312000004,0x8004100001,0x90013200000100,0x1302050058280804,0x21b810b000210,0x5c00000d090⟩
private def b7_m3 : M10 := ⟨0x0,0x400000000000,0x20201002000,0x81001000,0x4,0x8004100001,0x90013200000100,0x1302050058280804,0x21b810b000210,0x5c00000d090⟩
private def b7_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x20804000c000000,0x20,0x0,0x0⟩
private def b7_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x700000000000000,0x18002004c8001048,0x40,0x0,0x0,0x0⟩
private def b7_r2 : M10 := ⟨0x20001180000000,0x4000820820a,0x481012000918844,0x1333004010014201,0x24000312000000,0x0,0x0,0x0,0x0,0x0⟩
private theorem b7_end_eq : ((maskBase 7)).subMask (greedy10 rowR10 11 (maskBase 7)) = b7_m3 := by rfl
private theorem b7_no_3 : NoCliqueM10 rowB10 12 b7_m3 :=
  b7_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 7) (maskBase_bd ⟨7, by decide⟩)
private theorem b7_step_2 : (b7_m2).subMask b7_r2 = b7_m3 := by rfl
private theorem b7_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b7_m2 b7_r2 = true := by rfl
private theorem b7_no_2 : NoCliqueM10 rowB10 12 b7_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b7_m2 b7_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b7_chk_2
    (b7_step_2.symm ▸ b7_no_3)
private theorem b7_step_1 : (b7_m1).subMask b7_r1 = b7_m2 := by rfl
private theorem b7_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b7_m1 b7_r1 = true := by rfl
private theorem b7_no_1 : NoCliqueM10 rowB10 12 b7_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b7_m1 b7_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b7_chk_1
    (b7_step_1.symm ▸ b7_no_2)
private theorem b7_step_0 : ((maskBase 7)).subMask b7_r0 = b7_m1 := by rfl
private theorem b7_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 7) b7_r0 = true := by rfl
theorem base_no_k12_7 : NoCliqueM10 rowB10 12 (maskBase 7) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 7) b7_r0
    (maskBase_bd ⟨7, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b7_chk_0
    (b7_step_0.symm ▸ b7_no_1)

private def b9_m1 : M10 := ⟨0x900000000000000,0x20861a,0x1501202201803800,0x1212006990001320,0x734001b10000105,0x248008140019,0x100000c000000040,0x1200020169288800,0x808c30111000000,0x438000ca9090⟩
private def b9_m2 : M10 := ⟨0x0,0x8002,0x0,0x202002080000200,0x200000010000100,0x248008140000,0x100000c000000040,0x1200020169288800,0x808c30111000000,0x438000ca9090⟩
private def b9_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x4c0001800,0x14000008000004,0x20124,0x0,0x0⟩
private def b9_r1 : M10 := ⟨0x900000000000000,0x200618,0x1501202201803800,0x1010004910001120,0x534001b00000005,0x19,0x0,0x0,0x0,0x0⟩
private theorem b9_end_eq : ((maskBase 9)).subMask (greedy10 rowR10 11 (maskBase 9)) = b9_m2 := by rfl
private theorem b9_no_2 : NoCliqueM10 rowB10 12 b9_m2 :=
  b9_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 9) (maskBase_bd ⟨9, by decide⟩)
private theorem b9_step_1 : (b9_m1).subMask b9_r1 = b9_m2 := by rfl
private theorem b9_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b9_m1 b9_r1 = true := by rfl
private theorem b9_no_1 : NoCliqueM10 rowB10 12 b9_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b9_m1 b9_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b9_chk_1
    (b9_step_1.symm ▸ b9_no_2)
private theorem b9_step_0 : ((maskBase 9)).subMask b9_r0 = b9_m1 := by rfl
private theorem b9_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 9) b9_r0 = true := by rfl
theorem base_no_k12_9 : NoCliqueM10 rowB10 12 (maskBase 9) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 9) b9_r0
    (maskBase_bd ⟨9, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b9_chk_0
    (b9_step_0.symm ▸ b9_no_1)

end LeapsInBounds.Proofs.Ramsey715.BlueB4
