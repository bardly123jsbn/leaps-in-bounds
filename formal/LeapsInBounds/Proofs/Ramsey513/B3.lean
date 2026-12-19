import LeapsInBounds.Proofs.Ramsey513.Rows

/-!
# Ramsey513.B3 — Blue Orbits 2, 4, 6, 8, 9, 12, 13 (18,084 peels total)
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

namespace LeapsInBounds.Proofs.Ramsey513

private theorem okB_mask (m : M4) (hbd : m.bounded) (h : checkAuto4 rowB4 rowR4 11 m = true) :
    NoCliqueM4 rowB4 11 m :=
  checkAuto4_sound rowB4 rowR4 rowR4_nonAdj rowB4_symm 11 m hbd h

theorem baseB_2 : NoCliqueM4 rowB4 11 maskBaseB_2 := okB_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseB_4 : NoCliqueM4 rowB4 11 maskBaseB_4 := okB_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseB_6 : NoCliqueM4 rowB4 11 maskBaseB_6 := okB_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseB_8 : NoCliqueM4 rowB4 11 maskBaseB_8 := okB_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseB_9 : NoCliqueM4 rowB4 11 maskBaseB_9 := okB_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseB_12 : NoCliqueM4 rowB4 11 maskBaseB_12 := okB_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseB_13 : NoCliqueM4 rowB4 11 maskBaseB_13 := okB_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)

end LeapsInBounds.Proofs.Ramsey513
