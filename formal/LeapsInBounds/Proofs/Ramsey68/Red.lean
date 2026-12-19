import LeapsInBounds.Proofs.Ramsey68.Graph

/-!
# Ramsey68.Red — Red `K_6`-Freeness Verification (`checkVertexR` for all 135 vertices)
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000

namespace LeapsInBounds.Proofs.Ramsey68

private theorem r_0_7 : checkRange checkVertexR 0 7 = true := by rfl
private theorem r_7_8 : checkRange checkVertexR 7 8 = true := by rfl
private theorem r_15_12 : checkRange checkVertexR 15 12 = true := by rfl
private theorem r_27_40 : checkRange checkVertexR 27 40 = true := by rfl
private theorem r_67_68 : checkRange checkVertexR 67 68 = true := by rfl

theorem red_all (v : Nat) (hv : v < 135) : checkVertexR v = true := by
  if h0 : v < 7 then exact checkRange_sound checkVertexR 0 7 v r_0_7 (by omega) (by omega)
  else if h1 : v < 15 then exact checkRange_sound checkVertexR 7 8 v r_7_8 (by omega) (by omega)
  else if h2 : v < 27 then exact checkRange_sound checkVertexR 15 12 v r_15_12 (by omega) (by omega)
  else if h3 : v < 67 then exact checkRange_sound checkVertexR 27 40 v r_27_40 (by omega) (by omega)
  else exact checkRange_sound checkVertexR 67 68 v r_67_68 (by omega) (by omega)

end LeapsInBounds.Proofs.Ramsey68
