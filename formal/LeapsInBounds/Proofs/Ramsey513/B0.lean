import LeapsInBounds.Proofs.Ramsey513.Rows

/-!
# Ramsey513.B0 — Blue Orbit 1 Peel Chunk 0 (6 vertices, 22,522 peels)
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

namespace LeapsInBounds.Proofs.Ramsey513

theorem chk_b1_chunk0 : checkPeelChunk4 rowB4 rowR4 10 vsB1_0 maskBaseB_1 = true := by rfl

end LeapsInBounds.Proofs.Ramsey513
