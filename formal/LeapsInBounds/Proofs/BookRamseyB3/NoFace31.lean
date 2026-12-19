module

public import LeapsInBounds.Proofs.BookRamseyB3.Short31
public import LeapsInBounds.Proofs.BookRamseyB3.Nine31
public import LeapsInBounds.Proofs.BookRamseyB3.Ten31
public import LeapsInBounds.Proofs.BookRamseyB3.Eleven31

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.Proofs.BookRamseyWeighted

theorem no_face {A : Mat} (h : Avoiding 2 12 A) {x i j : V} (g : Face A x i j) : False := by
  obtain ⟨n,lo,hi,⟨s⟩⟩ := short_tour h g
  interval_cases n
  · exact s.no3
  · exact s.no4
  · exact s.no5
  · exact s.no6
  · exact s.no7
  · exact s.no8
  · exact s.no9
  · exact s.no10
  exact s.no11

end LeapsInBounds.Proofs.BookRamseyB3.At31
