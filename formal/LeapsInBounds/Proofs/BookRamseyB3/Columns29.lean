module

public import LeapsInBounds.Proofs.BookRamseyB3.Words29

@[expose] public section

/-! The 18 outside rows use each column seven times and each adjacent
pair once. At distance four, the two columns have at most three outside
rows in common. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

def ones (n : ℕ) (r : Row) : ℤ := ∑ i ∈ range n, r i
def both (n t : ℕ) (r : Row) : ℤ := ∑ i ∈ range n, r i * r (i+t)

namespace Tour
variable {A : Mat} {x : V} {n : ℕ} (s : Tour A x n)

include s in
theorem pool_size : (pool A x).card = 18 := by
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

theorem column (i : ℕ) : (∑ y ∈ pool A x, A (s.v i) y) = 7 := by
  rw [s.outside,s.val,(s.face i).cx,s.h.symm,s.start]
  decide

theorem adjacent (i : ℕ) :
    (∑ y ∈ pool A x, A (s.v i) y * A (s.v (i+1)) y) = 1 := by
  have eq (y : V) (hy : y ∈ pool A x) :
      A (s.v i) y * A (s.v (i+1)) y = if y = s.w i then 1 else 0 := by
    by_cases e : y = s.w i
    · subst y
      simp [(s.ws i).xp,(s.ws i).ip]
    rw [ite_eq_right e]
    rcases s.h.binary (s.v i) y with a | a
    · rw [a,zero_mul]
    rw [(s.h.binary (s.v (i+1)) y).resolve_right (fun b => e (s.single i hy a b)),mul_zero]
  rw [sum_congr rfl eq,sum_ite_eq',ite_eq_left (s.wp i)]

theorem four_apart (i : ℕ) :
    (∑ y ∈ pool A x, A (s.v i) y * A (s.v (i+4)) y) ≤ 3 := by
  let f := fun y => A (s.v i) y * A (s.v (i+4)) y
  have pos (y : V) : 0 ≤ f y := by
    unfold f
    rcases s.h.binary (s.v i) y with a | a <;>
      rcases s.h.binary (s.v (i+4)) y with b | b <;> simp [a,b]
  have e := sum_le_sum_of_subset_of_nonneg (f := f)
    (subset_univ (insert x (pool A x))) (fun y _ _ => pos y)
  rw [sum_insert (show x ∉ pool A x by simp)] at e
  have upper := cap s.h (s.val i) (s.val (i+4)) (s.distinct4 i)
  rw [Diamond.cross s.h] at upper
  have eq : f x = 1 := by unfold f; rw [s.h.symm _ x,s.h.symm _ x,s.start,s.start,one_mul]
  rw [eq] at e
  have comb : 1 + (∑ y ∈ pool A x, f y) ≤ 4 := le_trans e upper
  change (∑ y ∈ pool A x, f y) ≤ 3
  omega

theorem total_ones : (∑ y ∈ pool A x, ones n (s.row 0 y)) = (n:ℤ)*7 := by
  unfold ones
  rw [sum_comm]
  simp only [row,zero_add,column,sum_const,card_range,nsmul_eq_mul]

theorem total_both : (∑ y ∈ pool A x, both n 1 (s.row 0 y)) = n := by
  unfold both
  rw [sum_comm]
  simp only [row,zero_add,adjacent,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem total_four : (∑ y ∈ pool A x, both n 4 (s.row 0 y)) ≤ (n:ℤ)*3 := by
  unfold both
  rw [sum_comm]
  simpa only [row,zero_add,sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s := range n) fun i _ => s.four_apart i)

theorem across_three (i : ℕ) :
    (∑ y ∈ pool A x, A (s.v i) y * A (s.v (i+3)) y) = 3 := by
  let f := fun y => A (s.v i) y * A (s.v (i+3)) y
  have d := (s.face (i+1)).pair s.h (s.across i) (s.after (i+1))
  have point (y : V) : (if y ∈ pool A x then f y else 0) =
      f y - (if y = x then 1 else 0) := by
    by_cases e : y = x
    · subst y
      have a := (s.h.symm (s.v i) x).trans (s.start i)
      have b := (s.h.symm (s.v (i+3)) x).trans (s.start (i+3))
      simp [f,a,b]
    rw [ite_eq_right e,sub_zero]
    by_cases m : y ∈ pool A x
    · rw [ite_eq_left m]
    rw [ite_eq_right m]
    unfold f
    rcases s.h.binary (s.v i) y with a | a
    · simp [a]
    rcases s.h.binary (s.v (i+3)) y with b | b
    · simp [b]
    exact False.elim (m (mem_pool.mpr ⟨(Ne.symm e),(d.seen y (Ne.symm e) a b).1⟩))
  change (∑ y ∈ pool A x, f y) = 3
  rw [← univ_inter (pool A x),← filter_mem_eq_inter,sum_filter]
  simp only [point,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have v := d.size
  rw [Diamond.cross s.h] at v
  change (∑ y, f y) = 4 at v
  rw [v]
  decide

theorem total_three : (∑ y ∈ pool A x, both n 3 (s.row 0 y)) = (n:ℤ)*3 := by
  unfold both
  rw [sum_comm]
  simp only [row,zero_add,across_three,sum_const,card_range,nsmul_eq_mul]

theorem no5 (t : Tour A x 5) : False := by
  have d := (t.face 1).pair t.h (t.across 0) (t.after 1)
  have a := t.next 4
  rw [show 4+1=0+5 by decide,t.period,t.h.symm] at a
  have b := d.seen (t.v 4) (red_ne t.h (t.start 4)) a (t.next 3)
  have := t.start 4
  omega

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
end LeapsInBounds.Proofs.BookRamseyB3.At29
