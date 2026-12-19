import LeapsInBounds.Proofs.Ramsey513.Rows

/-!
# Ramsey513.Red — Red `K_5`-Freeness Across All 6 Red Orbits (`checkAuto4`, 20 nodes total)
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.Ramsey513

private theorem okR_mask (m : M4) (hbd : m.bounded) (h : checkAuto4 rowR4 rowB4 3 m = true) :
    NoCliqueM4 rowR4 3 m :=
  checkAuto4_sound rowR4 rowB4 rowB4_nonAdj rowR4_symm 3 m hbd h

theorem baseR_0 : NoCliqueM4 rowR4 3 maskBaseR_0 := okR_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseR_3 : NoCliqueM4 rowR4 3 maskBaseR_3 := okR_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseR_5 : NoCliqueM4 rowR4 3 maskBaseR_5 := okR_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseR_7 : NoCliqueM4 rowR4 3 maskBaseR_7 := okR_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseR_10 : NoCliqueM4 rowR4 3 maskBaseR_10 := okR_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)
theorem baseR_11 : NoCliqueM4 rowR4 3 maskBaseR_11 := okR_mask _ ⟨by decide, by decide, by decide, by decide⟩ (by rfl)

end LeapsInBounds.Proofs.Ramsey513
