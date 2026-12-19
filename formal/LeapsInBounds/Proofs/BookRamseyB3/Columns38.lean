module

public import LeapsInBounds.Proofs.BookRamseyB3.Words38

@[expose] public section

/-! The 24 outside rows use each column ten times. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

def ones (n : ℕ) (r : Row) : ℤ := ∑ i ∈ range n, r i

namespace Tour
variable {A : Mat} {x : V} {n : ℕ} (s : Tour A x n)

include s in
theorem pool_size : (pool A x).card = 24 := by
  have size := card_redNeighbors s.h x
  have dx := (s.face 0).dx
  have sub : insert x (redNeighbors A x) ∪ pool A x = univ := by
    ext y
    simp only [mem_union,mem_insert,mem_redNeighbors,mem_pool,mem_univ,iff_true]
    rcases s.h.binary x y with t | t <;> by_cases e : x = y <;> tauto
  have dis : Disjoint (insert x (redNeighbors A x)) (pool A x) := by
    rw [disjoint_left]
    intro y a b
    obtain ⟨ne,z⟩ := mem_pool.mp b
    rcases mem_insert.mp a with rfl | hy
    · exact ne rfl
    have := mem_redNeighbors.mp hy
    omega
  have eq := card_union_of_disjoint dis
  rw [sub,card_univ,Fintype.card_fin,card_insert_of_notMem (by simp [s.h.loopless])] at eq
  omega

include s in
theorem outside (i : V) :
    (∑ y ∈ pool A x, A i y) = deg A i - common A x i - A i x := by
  have eq (y : V) : (if y ∈ pool A x then A i y else 0) =
      A i y - A x y * A i y - (if y = x then A i x else 0) := by
    by_cases e : y = x
    · subst y
      simp [s.h.loopless]
    rcases s.h.binary x y with a | a <;> simp [a,e,Ne.symm e]
  rw [← univ_inter (pool A x),← filter_mem_eq_inter,sum_filter]
  simp only [eq,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← Diamond.cross s.h,deg]

theorem column (i : ℕ) : (∑ y ∈ pool A x, A (s.v i) y) = 10 := by
  rw [s.outside,s.val,(s.face i).cx,s.h.symm,s.start]
  decide

theorem total_ones : (∑ y ∈ pool A x, ones n (s.row 0 y)) = (n:ℤ)*10 := by
  unfold ones
  rw [sum_comm]
  simp only [row,zero_add,column,sum_const,card_range,nsmul_eq_mul]

theorem card_cycle : ((range n).image s.v).card = n := by
  rw [card_image_of_injOn,card_range]
  exact fun i hi j hj => s.inj i (mem_range.mp hi) j (mem_range.mp hj)

theorem sub_cycle : (range n).image s.v ⊆ redNeighbors A x := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem_redNeighbors.mpr (s.start i)

theorem cycle_sum (g : V → ℤ) :
    (∑ z ∈ (range n).image s.v, g z) = ∑ i ∈ range n, g (s.v i) := by
  apply sum_image
  exact fun i hi j hj => s.inj i (mem_range.mp hi) j (mem_range.mp hj)

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At38
