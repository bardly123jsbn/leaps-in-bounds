import LeapsInBounds.Proofs.Ramsey68.Graph

/-!
# Ramsey68.B3 — Blue `K_8`-Freeness Shard `[39, 135)`
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

namespace LeapsInBounds.Proofs.Ramsey68

private theorem b_39_5 : checkRange checkVertexB 39 5 = true := by rfl
private theorem b_44_6 : checkRange checkVertexB 44 6 = true := by rfl
private theorem b_50_8 : checkRange checkVertexB 50 8 = true := by rfl
private theorem b_58_18 : checkRange checkVertexB 58 18 = true := by rfl
private theorem b_76_59 : checkRange checkVertexB 76 59 = true := by rfl

theorem blue_s3 (v : Nat) (hlo : 39 ≤ v) (hhi : v < 135) : checkVertexB v = true := by
  if h0 : v < 44 then exact checkRange_sound checkVertexB 39 5 v b_39_5 (by omega) (by omega)
  else if h1 : v < 50 then exact checkRange_sound checkVertexB 44 6 v b_44_6 (by omega) (by omega)
  else if h2 : v < 58 then exact checkRange_sound checkVertexB 50 8 v b_50_8 (by omega) (by omega)
  else if h3 : v < 76 then exact checkRange_sound checkVertexB 58 18 v b_58_18 (by omega) (by omega)
  else exact checkRange_sound checkVertexB 76 59 v b_76_59 (by omega) (by omega)

end LeapsInBounds.Proofs.Ramsey68
