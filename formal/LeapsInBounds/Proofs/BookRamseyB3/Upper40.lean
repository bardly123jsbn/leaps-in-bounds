module

public import LeapsInBounds.Proofs.BookRamseyB3.Faces40
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet0
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet1
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet2
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet3
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet4
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet5
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet6
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet7
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet8
public import LeapsInBounds.Proofs.BookRamseyB3.Sheet9

@[expose] public section

/-! At order 40, either every degree is at most 18 or some degree is at
least 19. In each case split the even total degree among the checked sheets. -/
open Finset
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyB3.At40
set_option maxHeartbeats 2000000

theorem total_range {A : Mat} (h : Avoiding 2 17 A) (d : ℤ) (hd : ∀ i, deg A i ≤ d) :
    0 ≤ mass A ∧ mass A ≤ 40*d := by
  have hi := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  exact ⟨sum_nonneg (fun i _ => deg_nonneg h i),hi⟩

theorem no_colouring (A : Mat) (h : Avoiding 2 17 A) : False := by
  obtain ⟨z,hz⟩ := even_mass h
  by_cases large : ∃ i, 19 ≤ deg A i
  · have d := max_degree h
    have hm := total_range h 23 d
    by_cases h4 : mass A ≤ 552
    · exact exclude sheet4 valid4 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (0:ℤ) ≤ mass A by omega) h4 (Or.inr large)
    by_cases h5 : mass A ≤ 558
    · exact exclude sheet5 valid5 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (554:ℤ) ≤ mass A by omega) h5 (Or.inr large)
    by_cases h6 : mass A ≤ 562
    · exact exclude sheet6 valid6 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (560:ℤ) ≤ mass A by omega) h6 (Or.inr large)
    by_cases h7 : mass A ≤ 570
    · exact exclude sheet7 valid7 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (564:ℤ) ≤ mass A by omega) h7 (Or.inr large)
    by_cases h8 : mass A ≤ 598
    · exact exclude sheet8 valid8 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (572:ℤ) ≤ mass A by omega) h8 (Or.inr large)
    exact exclude sheet9 valid9 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (600:ℤ) ≤ mass A by omega) hm.2 (Or.inr large)
  · push Not at large
    have d (i : V) : deg A i ≤ 18 := by have := large i; omega
    have hm := total_range h 18 d
    by_cases h0 : mass A ≤ 544
    · exact exclude sheet0 valid0 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (0:ℤ) ≤ mass A by omega) h0 (Or.inl rfl)
    by_cases h1 : mass A ≤ 548
    · exact exclude sheet1 valid1 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (546:ℤ) ≤ mass A by omega) h1 (Or.inl rfl)
    by_cases h2 : mass A ≤ 598
    · exact exclude sheet2 valid2 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (550:ℤ) ≤ mass A by omega) h2 (Or.inl rfl)
    exact exclude sheet3 valid3 h (fun i => ⟨deg_nonneg h i,d i⟩)
        (show (600:ℤ) ≤ mass A by omega) hm.2 (Or.inl rfl)

theorem upper18 : UpperBound 3 18 40 :=
  upperBound_of_no_avoiding (r := 2) (b := 17) (by decide) (by decide) no_colouring

end LeapsInBounds.Proofs.BookRamseyB3.At40
