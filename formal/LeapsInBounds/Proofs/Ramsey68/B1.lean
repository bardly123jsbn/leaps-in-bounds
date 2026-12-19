import LeapsInBounds.Proofs.Ramsey68.Graph

/-!
# Ramsey68.B1 — Blue `K_8`-Freeness Shard `[9, 22)`
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

namespace LeapsInBounds.Proofs.Ramsey68

private theorem b_9_2 : checkRange checkVertexB 9 2 = true := by rfl
private theorem b_11_2 : checkRange checkVertexB 11 2 = true := by rfl
private theorem b_13_3 : checkRange checkVertexB 13 3 = true := by rfl
private theorem b_16_3 : checkRange checkVertexB 16 3 = true := by rfl
private theorem b_19_3 : checkRange checkVertexB 19 3 = true := by rfl

theorem blue_s1 (v : Nat) (hlo : 9 ≤ v) (hhi : v < 22) : checkVertexB v = true := by
  if h0 : v < 11 then exact checkRange_sound checkVertexB 9 2 v b_9_2 (by omega) (by omega)
  else if h1 : v < 13 then exact checkRange_sound checkVertexB 11 2 v b_11_2 (by omega) (by omega)
  else if h2 : v < 16 then exact checkRange_sound checkVertexB 13 3 v b_13_3 (by omega) (by omega)
  else if h3 : v < 19 then exact checkRange_sound checkVertexB 16 3 v b_16_3 (by omega) (by omega)
  else exact checkRange_sound checkVertexB 19 3 v b_19_3 (by omega) (by omega)

end LeapsInBounds.Proofs.Ramsey68
