import LeapsInBounds.Proofs.Ramsey68.Graph

/-!
# Ramsey68.B2 — Blue `K_8`-Freeness Shard `[22, 39)`
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

namespace LeapsInBounds.Proofs.Ramsey68

private theorem b_22_3 : checkRange checkVertexB 22 3 = true := by rfl
private theorem b_25_3 : checkRange checkVertexB 25 3 = true := by rfl
private theorem b_28_4 : checkRange checkVertexB 28 4 = true := by rfl
private theorem b_32_5 : checkRange checkVertexB 32 5 = true := by rfl
private theorem b_37_2 : checkRange checkVertexB 37 2 = true := by rfl

theorem blue_s2 (v : Nat) (hlo : 22 ≤ v) (hhi : v < 39) : checkVertexB v = true := by
  if h0 : v < 25 then exact checkRange_sound checkVertexB 22 3 v b_22_3 (by omega) (by omega)
  else if h1 : v < 28 then exact checkRange_sound checkVertexB 25 3 v b_25_3 (by omega) (by omega)
  else if h2 : v < 32 then exact checkRange_sound checkVertexB 28 4 v b_28_4 (by omega) (by omega)
  else if h3 : v < 37 then exact checkRange_sound checkVertexB 32 5 v b_32_5 (by omega) (by omega)
  else exact checkRange_sound checkVertexB 37 2 v b_37_2 (by omega) (by omega)

end LeapsInBounds.Proofs.Ramsey68
