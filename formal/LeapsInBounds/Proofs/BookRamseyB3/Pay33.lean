module

public import LeapsInBounds.Proofs.BookRamseyB3.Scalar33

@[expose] public section

/-! Apply the common weighted transfer to the order-33 coefficients. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At33
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Mat} {W : Weights}

abbrev directed := Weighted.directed 4

theorem directed_sum (hw : check W = true) (h : Avoiding 2 13 A) :
    (∑ i, ∑ j, A i j * directed W (deg A i) (deg A j) (common A i j)) ≤ 0 := by
  refine Weighted.directed_sum (K := 2) (W := W) ?_ h
  refine ⟨by decide,?_,?_⟩
  · intro i j
    obtain ⟨p,q⟩ := pair_check hw h i j
    refine ⟨p,?_⟩
    unfold pair at q
    norm_num
    omega
  · intro i j k a b c hex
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

end LeapsInBounds.Proofs.BookRamseyB3.At33
