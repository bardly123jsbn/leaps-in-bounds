import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge

set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace LeapsInBounds.Proofs.Ramsey715.BlueB5
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

private def b10_m1 : M10 := ⟨0x100000000000000,0x209682,0x481230000002840,0x112500681000502d,0x714018a10000105,0x2488c4143248,0x8000200000100,0x12000201f8208000,0x80a5a9011000214,0x438048924090⟩
private def b10_m2 : M10 := ⟨0x0,0x200400,0x200000000000,0x800000000,0x200000a00000000,0x240804001008,0x8000200000100,0x12000201f8208000,0x80a5a9011000214,0x438048924090⟩
private def b10_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x1800000000000000,0x200c000001000,0xe0120,0x0,0x0⟩
private def b10_r1 : M10 := ⟨0x100000000000000,0x9282,0x481030000002840,0x112500601000502d,0x514018010000105,0x80c0142240,0x0,0x0,0x0,0x0⟩
private theorem b10_end_eq : ((maskBase 10)).subMask (greedy10 rowR10 11 (maskBase 10)) = b10_m2 := by rfl
private theorem b10_no_2 : NoCliqueM10 rowB10 12 b10_m2 :=
  b10_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 10) (maskBase_bd ⟨10, by decide⟩)
private theorem b10_step_1 : (b10_m1).subMask b10_r1 = b10_m2 := by rfl
private theorem b10_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b10_m1 b10_r1 = true := by rfl
private theorem b10_no_1 : NoCliqueM10 rowB10 12 b10_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b10_m1 b10_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b10_chk_1
    (b10_step_1.symm ▸ b10_no_2)
private theorem b10_step_0 : ((maskBase 10)).subMask b10_r0 = b10_m1 := by rfl
private theorem b10_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 10) b10_r0 = true := by rfl
theorem base_no_k12_10 : NoCliqueM10 rowB10 12 (maskBase 10) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 10) b10_r0
    (maskBase_bd ⟨10, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b10_chk_0
    (b10_step_0.symm ▸ b10_no_1)

private def b11_m1 : M10 := ⟨0x800000000000000,0x100000000000860a,0x481220201101804,0x113500691001596c,0x5a0000910100125,0x800240cc8100a11,0x1204321c001140,0x10020601f1000800,0xa18110c000000,0x46c008da1010⟩
private def b11_m2 : M10 := ⟨0x800000000000000,0x100000000000860a,0x481220201101804,0x113500691001596c,0x5a0000910100125,0x40880000210,0x12043204000000,0x10020601f1000800,0xa18110c000000,0x46c008da1010⟩
private def b11_m3 : M10 := ⟨0x0,0x0,0x400000000000800,0x2900000000,0x810000104,0x40880000210,0x12043204000000,0x10020601f1000800,0xa18110c000000,0x46c008da1010⟩
private def b11_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x80804000000000,0x2c0000,0x0,0x0⟩
private def b11_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x800200448100801,0x18001140,0x0,0x0,0x0⟩
private def b11_r2 : M10 := ⟨0x800000000000000,0x100000000000860a,0x81220201101004,0x113500401001596c,0x5a0000100100021,0x0,0x0,0x0,0x0,0x0⟩
private theorem b11_end_eq : ((maskBase 11)).subMask (greedy10 rowR10 11 (maskBase 11)) = b11_m3 := by rfl
private theorem b11_no_3 : NoCliqueM10 rowB10 12 b11_m3 :=
  b11_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 11) (maskBase_bd ⟨11, by decide⟩)
private theorem b11_step_2 : (b11_m2).subMask b11_r2 = b11_m3 := by rfl
private theorem b11_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b11_m2 b11_r2 = true := by rfl
private theorem b11_no_2 : NoCliqueM10 rowB10 12 b11_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b11_m2 b11_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b11_chk_2
    (b11_step_2.symm ▸ b11_no_3)
private theorem b11_step_1 : (b11_m1).subMask b11_r1 = b11_m2 := by rfl
private theorem b11_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b11_m1 b11_r1 = true := by rfl
private theorem b11_no_1 : NoCliqueM10 rowB10 12 b11_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b11_m1 b11_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b11_chk_1
    (b11_step_1.symm ▸ b11_no_2)
private theorem b11_step_0 : ((maskBase 11)).subMask b11_r0 = b11_m1 := by rfl
private theorem b11_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 11) b11_r0 = true := by rfl
theorem base_no_k12_11 : NoCliqueM10 rowB10 12 (maskBase 11) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 11) b11_r0
    (maskBase_bd ⟨11, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b11_chk_0
    (b11_step_0.symm ▸ b11_no_1)

private def b12_m1 : M10 := ⟨0x0,0x1000000000000018,0x1581202201909004,0x1125000990004b41,0xdb4000a02100125,0x1800208ccc143009,0xf05c000000,0x50188208000,0xc39004000214,0x47c048d8d090⟩
private def b12_m2 : M10 := ⟨0x0,0x1000000000000018,0x1581202201909004,0x1125000990004b41,0xdb4000a02100125,0x1800008c40043009,0x4008000000,0x50188208000,0xc39004000214,0x47c048d8d090⟩
private def b12_m3 : M10 := ⟨0x0,0x0,0x1000,0x20000800000200,0x184000a02000000,0x1800008c40001001,0x4008000000,0x50188208000,0xc39004000214,0x47c048d8d090⟩
private def b12_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x284010000000000,0x11000000,0x0,0x0⟩
private def b12_r1 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x20008c100000,0xb054000000,0x0,0x0,0x0⟩
private def b12_r2 : M10 := ⟨0x0,0x1000000000000018,0x1581202201908004,0x1105000190004941,0xc30000000100125,0x42008,0x0,0x0,0x0,0x0⟩
private theorem b12_end_eq : ((maskBase 12)).subMask (greedy10 rowR10 11 (maskBase 12)) = b12_m3 := by rfl
private theorem b12_no_3 : NoCliqueM10 rowB10 12 b12_m3 :=
  b12_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 12) (maskBase_bd ⟨12, by decide⟩)
private theorem b12_step_2 : (b12_m2).subMask b12_r2 = b12_m3 := by rfl
private theorem b12_chk_2 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b12_m2 b12_r2 = true := by rfl
private theorem b12_no_2 : NoCliqueM10 rowB10 12 b12_m2 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b12_m2 b12_r2
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b12_chk_2
    (b12_step_2.symm ▸ b12_no_3)
private theorem b12_step_1 : (b12_m1).subMask b12_r1 = b12_m2 := by rfl
private theorem b12_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b12_m1 b12_r1 = true := by rfl
private theorem b12_no_1 : NoCliqueM10 rowB10 12 b12_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b12_m1 b12_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b12_chk_1
    (b12_step_1.symm ▸ b12_no_2)
private theorem b12_step_0 : ((maskBase 12)).subMask b12_r0 = b12_m1 := by rfl
private theorem b12_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 12) b12_r0 = true := by rfl
theorem base_no_k12_12 : NoCliqueM10 rowB10 12 (maskBase 12) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 12) b12_r0
    (maskBase_bd ⟨12, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b12_chk_0
    (b12_step_0.symm ▸ b12_no_1)

private def b13_m1 : M10 := ⟨0x0,0x1000000000000400,0x1180230001188044,0x1137002101015b25,0x4a4018912100124,0x800048888103041,0x1094000200001140,0x2020701d8000900,0x800c38119000200,0x3c0001ac080⟩
private def b13_m2 : M10 := ⟨0x0,0x400,0x100000000000000,0x1002000100000820,0x480000810000004,0x40000000040,0x1094000200001100,0x2020701d8000900,0x800c38119000200,0x3c0001ac080⟩
private def b13_r0 : M10 := ⟨0x0,0x0,0x0,0x0,0x0,0x0,0x2040050000000,0x200e8000,0x0,0x0⟩
private def b13_r1 : M10 := ⟨0x0,0x1000000000000000,0x1080230001188044,0x135002001015305,0x24018102100120,0x800008888103001,0x40,0x0,0x0,0x0⟩
private theorem b13_end_eq : ((maskBase 13)).subMask (greedy10 rowR10 11 (maskBase 13)) = b13_m2 := by rfl
private theorem b13_no_2 : NoCliqueM10 rowB10 12 b13_m2 :=
  b13_end_eq ▸ noCliqueM10_subMask_greedy rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 13) (maskBase_bd ⟨13, by decide⟩)
private theorem b13_step_1 : (b13_m1).subMask b13_r1 = b13_m2 := by rfl
private theorem b13_chk_1 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 b13_m1 b13_r1 = true := by rfl
private theorem b13_no_1 : NoCliqueM10 rowB10 12 b13_m1 :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 b13_m1 b13_r1
    (by unfold M10.bounded; decide) (by unfold M10.bounded; decide) (by rfl) b13_chk_1
    (b13_step_1.symm ▸ b13_no_2)
private theorem b13_step_0 : ((maskBase 13)).subMask b13_r0 = b13_m1 := by rfl
private theorem b13_chk_0 : branchLoop10 rowB10 (checkAuto10 rowB10 rowR10 11) 610 (maskBase 13) b13_r0 = true := by rfl
theorem base_no_k12_13 : NoCliqueM10 rowB10 12 (maskBase 13) :=
  branchLoop10_chunk rowB10 rowR10 rowR10_nonAdj_for_blue rowB10_symm 11 (maskBase 13) b13_r0
    (maskBase_bd ⟨13, by decide⟩) (by unfold M10.bounded; decide) (by rfl) b13_chk_0
    (b13_step_0.symm ▸ b13_no_1)

end LeapsInBounds.Proofs.Ramsey715.BlueB5
