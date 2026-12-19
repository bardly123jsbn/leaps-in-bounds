module

public import LeapsInBounds.Proofs.BookRamseyB3.SeriesFaces
public import LeapsInBounds.Proofs.BookRamseyB3.Table420
public import LeapsInBounds.Proofs.BookRamseyB3.Table421

@[expose] public section

/-! Two integer certificates cover the possible even degree sums at order 42. -/
open Finset
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted

namespace LeapsInBounds.Proofs.BookRamseyB3.Series

theorem no42 (A : Cubic.Mat 42) (h : Avoiding 2 18 A) : False := by
  obtain ⟨z,hz⟩ := even_mass h
  have hd (i : Fin 42) : deg A i ≤ 24 := max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg (fun i _ => deg_nonneg h i)
  by_cases cut : mass A ≤ 600
  · exact exclude sheet420 valid420 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low cut
  · have hi := sum_le_sum (s:=univ) fun i _ => hd i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
    exact exclude sheet421 valid421 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) (show (602:ℤ) ≤ mass A by omega) hi

theorem upper19 : UpperBound 3 19 42 :=
  upperBound_of_no_avoiding (r := 2) (b := 18) (by decide) (by decide) no42

end LeapsInBounds.Proofs.BookRamseyB3.Series
