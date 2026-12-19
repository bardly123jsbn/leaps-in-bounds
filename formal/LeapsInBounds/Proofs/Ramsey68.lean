import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.Ramsey68.Red
import LeapsInBounds.Proofs.Ramsey68.B0
import LeapsInBounds.Proofs.Ramsey68.B1
import LeapsInBounds.Proofs.Ramsey68.B2
import LeapsInBounds.Proofs.Ramsey68.B3

/-!
# LeapsInBounds.Proofs.Ramsey68 — Pure-Kernel Lean 4 Proof of `R(6, 8) >= 136`

Proves `LeapsInBounds.Ramsey.LowerBound 6 8 136` by exhibiting the explicit 135-vertex
`(6, 8)`-Ramsey graph `ramsey-6-8-lower-136.g6`
(SHA-256 `7cbc0afd632985c906e66601d2729ca18a8b1bce6f025f585ece129dbba13f23`) under its
blue-degeneracy vertex relabeling.

Both red `K_6`-freeness and blue `K_8`-freeness are checked directly in the Lean 4 kernel
with zero symmetry assumptions using the zero-certificate Tomita color-class branch-and-bound
checker `checkAuto3` over 3×45-bit unboxed block-aligned masks (`M3`) across 5 parallel shards
(`Red`, `B0`..`B3`), zero `sorry`, and zero `native_decide`.
-/

namespace LeapsInBounds.Proofs.Ramsey68

open LeapsInBounds.Proofs.RamseyTwin

theorem adj135_symm_irr : IsSymmIrr 135 adj135 := by
  constructor
  · intro u
    exact rowR3_irr u.val u.isLt
  · intro u v
    exact rowR3_symm u.val v.val u.isLt v.isLt

theorem no_red_K6_135 : ¬ HasMonoClique 135 6 adj135 true := by
  rintro ⟨f, hinj, hadj⟩
  have hfull : NoCliqueM3 rowR3 6 full3 :=
    noCliqueM3_full rowR3 5 (fun v hv => okR v (red_all v hv))
  refine hfull (fun i => (f i).val) ?_ ?_ ?_
  · intro i
    rw [full3_testBit]; exact decide_eq_true (f i).isLt
  · intro i j hij heq
    exact hinj i j hij (Fin.ext heq)
  · intro i j hij
    exact hadj i j hij

private theorem blue_all (v : Nat) (hv : v < 135) : checkVertexB v = true := by
  if h0 : v < 9 then exact blue_s0 v (by omega) h0
  else if h1 : v < 22 then exact blue_s1 v (by omega) h1
  else if h2 : v < 39 then exact blue_s2 v (by omega) h2
  else exact blue_s3 v (by omega) hv

theorem no_blue_K8_135 : ¬ HasMonoClique 135 8 adj135 false := by
  rintro ⟨f, hinj, hadj⟩
  have hfull : NoCliqueM3 rowB3 8 full3 :=
    noCliqueM3_full rowB3 7 (fun v hv => okB v (blue_all v hv))
  refine hfull (fun i => (f i).val) ?_ ?_ ?_
  · intro i
    rw [full3_testBit]; exact decide_eq_true (f i).isLt
  · intro i j hij heq
    exact hinj i j hij (Fin.ext heq)
  · intro i j hij
    have hi := (f i).isLt
    have hj := (f j).isLt
    have hne : (f i).val ≠ (f j).val := fun heq => hinj i j hij (Fin.ext heq)
    rw [rowB3_testBit ((f i).val / 45) ((f i).val % 45) (f j).val (by omega) (Nat.mod_lt _ (by omega)),
        show 45 * ((f i).val / 45) + (f i).val % 45 = (f i).val by omega]
    have hf : (rowR3 ((f i).val / 45) ((f i).val % 45)).testBit (f j).val = false := hadj i j hij
    simp [hj, hne, hf]

/-- **Main Theorem:** Classical two-color Ramsey lower bound `R(6, 8) >= 136`. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 6 8 136 :=
  lowerBound_of_ramsey adj135 adj135_symm_irr no_red_K6_135 no_blue_K8_135

end LeapsInBounds.Proofs.Ramsey68
