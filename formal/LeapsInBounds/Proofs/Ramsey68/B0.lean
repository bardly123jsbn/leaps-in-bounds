import LeapsInBounds.Proofs.Ramsey68.Graph

/-!
# Ramsey68.B0 — Blue `K_8`-Freeness Shard `[0, 9)`
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

namespace LeapsInBounds.Proofs.Ramsey68

private theorem b_0_1 : checkRange checkVertexB 0 1 = true := by rfl
private theorem b_1_1 : checkRange checkVertexB 1 1 = true := by rfl
private theorem b_2_2 : checkRange checkVertexB 2 2 = true := by rfl
private theorem b_4_2 : checkRange checkVertexB 4 2 = true := by rfl
private theorem b_6_2 : checkRange checkVertexB 6 2 = true := by rfl
private theorem b_8_1 : checkRange checkVertexB 8 1 = true := by rfl

theorem blue_s0 (v : Nat) (hlo : 0 ≤ v) (hhi : v < 9) : checkVertexB v = true := by
  if h0 : v < 1 then exact checkRange_sound checkVertexB 0 1 v b_0_1 (by omega) (by omega)
  else if h1 : v < 2 then exact checkRange_sound checkVertexB 1 1 v b_1_1 (by omega) (by omega)
  else if h2 : v < 4 then exact checkRange_sound checkVertexB 2 2 v b_2_2 (by omega) (by omega)
  else if h3 : v < 6 then exact checkRange_sound checkVertexB 4 2 v b_4_2 (by omega) (by omega)
  else if h4 : v < 8 then exact checkRange_sound checkVertexB 6 2 v b_6_2 (by omega) (by omega)
  else exact checkRange_sound checkVertexB 8 1 v b_8_1 (by omega) (by omega)

end LeapsInBounds.Proofs.Ramsey68
