import LeapsInBounds.Proofs.Ramsey513.Rows

/-!
# Ramsey513.B2 — Blue Orbit 1 Residual Mask (23,115 peels)
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

namespace LeapsInBounds.Proofs.Ramsey513

theorem chk_b1_tail : checkAuto4 rowB4 rowR4 11 (clearList4 vsB1_1 (clearList4 vsB1_0 maskBaseB_1)) = true := by rfl

end LeapsInBounds.Proofs.Ramsey513
