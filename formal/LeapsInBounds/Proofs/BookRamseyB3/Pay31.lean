module

public import LeapsInBounds.Proofs.BookRamseyB3.Scalar31
public import LeapsInBounds.Proofs.BookRamseyB3.NoFace31

@[expose] public section

/-! Two forbidden ordinary triangles leave a nonpositive face score. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Mat} {W : Choice}

theorem clear_side (h : Avoiding 2 12 A) {i j k : V}
    (a : A i j = 1) (b : A j k = 1) (c : A k i = 1)
    (no : ∀ l, A i l = 1 → A j l = 1 → A k l = 1 → False) :
    clearSide (deg A i) (deg A j) (deg A k)
      (common A i j) (common A j k) (common A k i) := by
  intro eq1 eq2 eq3
  rw [Diamond.comm h k i] at eq3
  constructor
  · rintro ⟨di,dj,dk⟩
    exact no_face h (x := i) (i := j) (j := k)
      ⟨a,(h.symm i k).trans c,b,di,dj,dk,eq1,eq3,eq2,no⟩
  rintro ⟨di,dj,dk⟩
  have bound := Diamond.corner h a b c no (by omega) (by omega) eq1 eq3 eq2
  norm_num [di,dj,dk] at bound

theorem directed_sum (hw : check W = true) (hk : 0 ≤ W.K) (h : Avoiding 2 12 A) :
    (∑ i, ∑ j, A i j * Weighted.directed W.L W.W (deg A i) (deg A j) (common A i j)) ≤ 0 := by
  refine Weighted.directed_sum (K := W.K) (W := W.W) ?_ h
  refine ⟨hk,pair_check hw h,?_⟩
  intro i j k a b c hex
  have y := fun l q r p => hex l p q r
  have z := fun l r p q => hex l p q r
  have e1 := Diamond.side h a b c hex
  have e2 := Diamond.side h b c a y
  have e3 := Diamond.side h c a b z
  have hp := triangle_neighborhoods h a ((h.symm i k).trans c) b
  rw [Diamond.comm h i k] at hp
  rw [show common A j k + common A k i + common A i j =
    common A i j + common A j k + common A k i by ring] at e2
  rw [show common A k i + common A i j + common A j k =
    common A i j + common A j k + common A k i by ring] at e3
  exact face_check hw h i j k (by omega) e1 e2 e3
    (clear_side h a b c hex) (clear_side h b c a y) (clear_side h c a b z)

end LeapsInBounds.Proofs.BookRamseyB3.At31
