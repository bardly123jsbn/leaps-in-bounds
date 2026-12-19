module

public import LeapsInBounds.Proofs.BookRamseyB3.Eight29
public import LeapsInBounds.Proofs.BookRamseyB3.Ten29
public import LeapsInBounds.Proofs.BookRamseyB3.Bare

@[expose] public section

/-! The vertices lying on ordinary degree-ten faces each have nine
neighbours in the link and one edge with no red page. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyB3.Bare
open Finset
variable {A : Mat} {x i j z : V}

def placed (A : Mat) (x : V) := ∃ i j, Face A x i j

theorem nine (h : Avoiding 2 11 A) (g : placed A x) : Nonempty (Tour A x 9) := by
  obtain ⟨i,j,f⟩ := g
  obtain ⟨n,lo,hi,⟨s⟩⟩ := short_tour h f
  interval_cases n
  · exact False.elim s.no3
  · exact False.elim s.no4
  · exact False.elim s.no5
  · exact False.elim s.no6
  · exact False.elim s.no7
  · exact False.elim s.no8
  · exact ⟨s⟩
  exact False.elim s.no10

theorem deg_ten (g : placed A x) : deg A x = 10 := by
  obtain ⟨i,j,f⟩ := g
  exact f.dx

namespace Tour
variable (s : Tour A x 9)

abbrev rim := (range 9).image s.v

theorem in_rim (k : ℕ) : s.v k ∈ s.rim :=
  mem_image.mpr ⟨k%9,mem_range.mpr (by omega),by simpa using s.periodic (by decide) 0 k⟩

theorem linked (hz : z ∈ s.rim) : placed A z ∧ common A x z = 2 ∧ redCommon A x z ⊆ s.rim := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  refine ⟨⟨_,_,(s.face k).rot s.h⟩,(s.face k).cx,?_⟩
  have c := pair_set s.h (s.start (k+8+1)) (s.start (k+8)) ((s.h.symm _ _).trans (s.next (k+8)))
    (s.start (k+8+2)) (s.next (k+8+1)) (s.apart (k+8))
  rw [s.period] at c
  rw [c]
  exact insert_subset (s.in_rim _) (singleton_subset_iff.mpr (s.in_rim _))

include s in
theorem red_size : (redNeighbors A x).card = 10 := by
  have e := card_redNeighbors s.h x
  rw [(s.face 0).dx] at e
  omega

theorem off : ∃ u ∉ s.rim, redNeighbors A x = insert u s.rim ∧ bare A x = {u} := by
  have e : (redNeighbors A x \ s.rim).card = 1 := by
    rw [card_sdiff_of_subset s.sub_cycle,s.red_size,s.card_cycle]
  obtain ⟨u,hu⟩ := card_eq_one.mp e
  have m : u ∈ redNeighbors A x \ s.rim := by rw [hu];simp
  obtain ⟨red,out⟩ := mem_sdiff.mp m
  have ext : redNeighbors A x = insert u s.rim := by
    rw [← singleton_union,← hu,sdiff_union_of_subset s.sub_cycle]
  have no : common A x u = 0 := by
    have em : redCommon A x u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨a,b⟩ := mem_redCommon.mp hz
      have e := mem_redNeighbors.mpr a
      rw [ext,mem_insert] at e
      have zi := e.resolve_left (red_ne s.h b).symm
      exact out ((s.linked zi).2.2 (mem_redCommon.mpr
        ⟨mem_redNeighbors.mp red,(s.h.symm z u).trans b⟩))
    rw [← card_redCommon s.h,em,card_empty,Nat.cast_zero]
  refine ⟨u,out,ext,?_⟩
  ext y
  rw [Bare.mem,mem_singleton]
  constructor
  · rintro ⟨a,b⟩
    have e := mem_redNeighbors.mpr a
    rw [ext,mem_insert] at e
    exact e.resolve_right fun h => by have := (s.linked h).2.1;omega
  rintro rfl
  exact ⟨mem_redNeighbors.mp red,no⟩

theorem touches (hy : z ∈ pool A x) : 3 ≤ ∑ i ∈ s.rim, A i z := by
  rw [rim,s.cycle_sum (fun i => A i z)]
  simpa only [ones,row,zero_add] using
    s.use_row (by decide) 0 hy (fun r => 3 ≤ ones 9 r) (by rw [tab9];decide +kernel)

end Tour

theorem unique_bare (h : Avoiding 2 11 A) (g : placed A x) :
    ∃ u, bare A x = {u} ∧ (∀ z, A x z = 1 → ¬placed A z → z = u) := by
  obtain ⟨s⟩ := nine h g
  obtain ⟨u,_,e,d⟩ := s.off
  refine ⟨u,d,?_⟩
  intro z red nz
  have a := mem_redNeighbors.mpr red
  rw [e,mem_insert] at a
  exact a.resolve_right fun r => nz (s.linked r).1

end LeapsInBounds.Proofs.BookRamseyB3.At29
