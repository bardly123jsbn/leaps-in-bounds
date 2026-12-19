module

public import LeapsInBounds.Proofs.BookRamseyB3.SeriesFaces
public import LeapsInBounds.Proofs.BookRamseyB3.Table440
public import LeapsInBounds.Proofs.BookRamseyB3.Table441

@[expose] public section

/-! Two integer certificates cover the possible even degree sums at order 44. -/
open Finset
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted

namespace LeapsInBounds.Proofs.BookRamseyB3.Series

theorem no44 (A : Cubic.Mat 44) (h : Avoiding 2 19 A) : False := by
  obtain ⟨z,hz⟩ := even_mass h
  have hd (i : Fin 44) : deg A i ≤ 25 := max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg (fun i _ => deg_nonneg h i)
  by_cases cut : mass A ≤ 664
  · exact exclude sheet440 valid440 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low cut
  · have hi := sum_le_sum (s:=univ) fun i _ => hd i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
    exact exclude sheet441 valid441 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) (show (666:ℤ) ≤ mass A by omega) hi

theorem upper20 : UpperBound 3 20 44 :=
  upperBound_of_no_avoiding (r := 2) (b := 19) (by decide) (by decide) no44

end LeapsInBounds.Proofs.BookRamseyB3.Series
