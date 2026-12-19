module

public import LeapsInBounds.Proofs.BookRamseyB3.Faces38
public import LeapsInBounds.Proofs.BookRamseyB3.Slab0
public import LeapsInBounds.Proofs.BookRamseyB3.Slab1
public import LeapsInBounds.Proofs.BookRamseyB3.Slab2

@[expose] public section

/-! An avoiding colouring on 38 vertices has even total degree. Each of
the three covering intervals leads to a contradiction. The matching
lower bound uses the cyclic colouring on 37 vertices. -/
open Finset
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyB3.At38

theorem no_colouring (A : Mat) (h : Avoiding 2 16 A) : False := by
  obtain ⟨z,hz⟩ := even_mass h
  have d := max_degree h
  have hi := sum_le_sum (s:=univ) fun i _ => d i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  have high : mass A ≤ 836 := hi
  have low : 0 ≤ mass A := sum_nonneg (fun i _ => deg_nonneg h i)
  by_cases left : mass A ≤ 492
  · exact exclude sheet0 valid0 h (fun i => ⟨deg_nonneg h i,d i⟩) low left
  by_cases mid : mass A ≤ 496
  · exact exclude sheet1 valid1 h (fun i => ⟨deg_nonneg h i,d i⟩)
      (show (494:ℤ) ≤ mass A by omega) mid
  exact exclude sheet2 valid2 h (fun i => ⟨deg_nonneg h i,d i⟩)
    (show (498:ℤ) ≤ mass A by omega) high

theorem upper17 : UpperBound 3 17 38 :=
  upperBound_of_no_avoiding (r := 2) (b := 16) (by decide) (by decide) no_colouring

end LeapsInBounds.Proofs.BookRamseyB3.At38
