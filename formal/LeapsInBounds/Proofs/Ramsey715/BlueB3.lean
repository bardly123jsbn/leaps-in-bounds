import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueB3
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def b4_m1 : M10 := ⟨0x20001196800000,0x11802c400000048a,0x108123000198a040,0x1130004091015245,0xb04018910000021,0x800248888143a19,0x804024c000000,0x1102040141068800,0x808c98119000210,0x464048c85010⟩
private def b4_m2 : M10 := ⟨0x20001196800000,0x11802c400000048a,0x108123000198a040,0x1130004091015245,0xb04018910000021,0x208080143a19,0x8040240000000,0x1102040141068800,0x808c98119000210,0x464048c85010⟩
private def b4_m3 : M10 := ⟨0x20001196800000,0x11802c400000048a,0x108123000198a040,0x1130004091015245,0x200008910000021,0x208080100001,0x8040240000000,0x1102040141068800,0x808c98119000210,0x464048c85010⟩
private def b4_m4 : M10 := ⟨0x0,0x0,0x0,0x120000001010000,0x200000010000001,0x208080100001,0x8040240000000,0x1102040141068800,0x808c98119000210,0x464048c85010⟩
private def b4_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x1280800000000000,0x10000000,0x0,0x0⟩
private def b4_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x800040808000000,0xc000000,0x0,0x0,0x0⟩
private def b4_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0x904010000000000,0x43a18,0x0,0x0,0x0,0x0⟩
private def b4_r3 : M10 := ⟨0x20001196800000,0x11802c400000048a,0x108123000198a040,0x1010004090005245,0x8900000020,0x0,0x0,0x0,0x0,0x0⟩
private theorem b4_end_eq : ((maskBase 4)).subMask (greedy10 rowR10 11 (maskBase 4)) = b4_m4 := by rfl
private theorem b4_no_4 : NoCliqueM10 rowB10 12 b4_m4 :=
  b4_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 4) (maskBase_bd ⟨4, by decide⟩)
private theorem b4_step_3 : (b4_m3).subMask b4_r3 = b4_m4 := by rfl
private theorem b4_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b4_m3 b4_r3 = true := by rfl
private theorem b4_no_3 : NoCliqueM10 rowB10 12 b4_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b4_m3 b4_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b4_chk_3
    (b4_step_3.symm ▸ b4_no_4)
private theorem b4_step_2 : (b4_m2).subMask b4_r2 = b4_m3 := by rfl
private theorem b4_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b4_m2 b4_r2 = true := by rfl
private theorem b4_no_2 : NoCliqueM10 rowB10 12 b4_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b4_m2 b4_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b4_chk_2
    (b4_step_2.symm ▸ b4_no_3)
private theorem b4_step_1 : (b4_m1).subMask b4_r1 = b4_m2 := by rfl
private theorem b4_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b4_m1 b4_r1 = true := by rfl
private theorem b4_no_1 : NoCliqueM10 rowB10 12 b4_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b4_m1 b4_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b4_chk_1
    (b4_step_1.symm ▸ b4_no_2)
private theorem b4_step_0 : ((maskBase 4)).subMask b4_r0 = b4_m1 := by rfl
private theorem b4_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 4) b4_r0 = true := by rfl
theorem base_no_k12_4 : NoCliqueM10 rowB10 12 (maskBase 4) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 4) b4_r0
    (maskBase_bd ⟨4, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b4_chk_0
    (b4_step_0.symm ▸ b4_no_1)

private def b5_m1 : M10 := ⟨0x9000010b4000000,0x1001408008209400,0x110021020119b800,0x101100499000022d,0xda0008312100124,0x200c8c141a08,0x120680a004001104,0x1002070010080900,0x80ad1810b000214,0x45c048500010⟩
private def b5_m2 : M10 := ⟨0x9000010b4000000,0x1001408008209400,0x110021020119b800,0x101100499000022d,0xda0008312100124,0x200c8c141a08,0x1200000000001100,0x1002070010080900,0x80ad1810b000214,0x45c048500010⟩
private def b5_m3 : M10 := ⟨0x9000010b4000000,0x1001408008209400,0x110021020119b800,0x101100499000022d,0x120000010100024,0x200004100000,0x1200000000001100,0x1002070010080900,0x80ad1810b000214,0x45c048500010⟩
private def b5_m4 : M10 := ⟨0x0,0x8000000,0x10800,0x1000004100000000,0x120000010100000,0x200004100000,0x1200000000001100,0x1002070010080900,0x80ad1810b000214,0x45c048500010⟩
private def b5_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x18000000000000,0x80020004,0x0,0x0⟩
private def b5_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x680a004000004,0x0,0x0,0x0⟩
private def b5_r2 : M10 := ⟨0x0,0x0,0x0,0x0,0xc80008302000100,0xc88041a08,0x0,0x0,0x0,0x0⟩
private def b5_r3 : M10 := ⟨0x9000010b4000000,0x1001408000209400,0x110021020118b000,0x1100089000022d,0x24,0x0,0x0,0x0,0x0,0x0⟩
private theorem b5_end_eq : ((maskBase 5)).subMask (greedy10 rowR10 11 (maskBase 5)) = b5_m4 := by rfl
private theorem b5_no_4 : NoCliqueM10 rowB10 12 b5_m4 :=
  b5_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 5) (maskBase_bd ⟨5, by decide⟩)
private theorem b5_step_3 : (b5_m3).subMask b5_r3 = b5_m4 := by rfl
private theorem b5_chk_3 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b5_m3 b5_r3 = true := by rfl
private theorem b5_no_3 : NoCliqueM10 rowB10 12 b5_m3 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b5_m3 b5_r3
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b5_chk_3
    (b5_step_3.symm ▸ b5_no_4)
private theorem b5_step_2 : (b5_m2).subMask b5_r2 = b5_m3 := by rfl
private theorem b5_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b5_m2 b5_r2 = true := by rfl
private theorem b5_no_2 : NoCliqueM10 rowB10 12 b5_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b5_m2 b5_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b5_chk_2
    (b5_step_2.symm ▸ b5_no_3)
private theorem b5_step_1 : (b5_m1).subMask b5_r1 = b5_m2 := by rfl
private theorem b5_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b5_m1 b5_r1 = true := by rfl
private theorem b5_no_1 : NoCliqueM10 rowB10 12 b5_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b5_m1 b5_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b5_chk_1
    (b5_step_1.symm ▸ b5_no_2)
private theorem b5_step_0 : ((maskBase 5)).subMask b5_r0 = b5_m1 := by rfl
private theorem b5_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 5) b5_r0 = true := by rfl
theorem base_no_k12_5 : NoCliqueM10 rowB10 12 (maskBase 5) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 5) b5_r0
    (maskBase_bd ⟨5, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b5_chk_0
    (b5_step_0.symm ▸ b5_no_1)

end LeapsInBounds.Proofs.Ramsey715.BlueB3
