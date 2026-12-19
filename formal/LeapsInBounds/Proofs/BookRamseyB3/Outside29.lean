module

public import LeapsInBounds.Proofs.BookRamseyB3.Nine29
public import LeapsInBounds.Proofs.BookRamseyGen.States

@[expose] public section

/-! A vertex off the link on the sole remaining red edge has
degree at least ten. All vertices consequently have degree at least
ten, and at most four vertices are on no face. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (even_double_sum)
open LeapsInBounds.Proofs.BookRamseyB3.Bare
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {A : Mat} {x y z : V}

noncomputable def extras (A : Mat) := univ.filter fun z => ¬placed A z
@[simp] theorem extra : z ∈ extras A ↔ ¬placed A z := by simp [extras]

theorem edge_extra (h : Avoiding 2 11 A) (g : placed A x) (ny : y ∈ extras A)
    (e : A x y = 1) : y ∈ bare A x := by
  obtain ⟨u,d,a⟩ := unique_bare h g
  rw [d,mem_singleton]
  exact a _ e (extra.mp ny)

theorem at_most_one (h : Avoiding 2 11 A) (g : placed A x)
    {B : Finset V} (le : B ⊆ extras A) : (∑ z ∈ B, A x z) ≤ 1 := by
  obtain ⟨u,d,a⟩ := unique_bare h g
  have e := sum_le_sum (s := B) (f := fun z => A x z) (g := fun z => if z = u then (1:ℤ) else 0)
    fun z hz => by
      rcases h.binary x z with b | b
      · rw [b]
        split <;> decide
      rw [b,ite_eq_left (a z b (extra.mp (le hz)))]
  rw [sum_ite_eq'] at e
  exact e.trans (by split <;> decide)

namespace Tour
variable (s : Tour A x 9)

include s in
theorem extra_lower (e : y ∈ bare A x) : 10 ≤ deg A y := by
  have xy := (Bare.mem.mp e).1
  have dis := Bare.disjoint s.h e
  have bound (i : V) (hi : i ∈ s.rim) :
      (∑ z ∈ redNeighbors A y, A i z) ≤ deg A y - 6 := by
    have dm := (s.linked hi).1
    have ne : i ≠ y := by
      intro eq
      have a := (s.linked hi).2.1
      rw [eq,(Bare.mem.mp e).2] at a
      exact (by decide : (0:ℤ) ≠ 2) a
    have blue := (s.h.binary y i).resolve_right fun t =>
      disjoint_left.mp dis (s.sub_cycle hi) (mem_redNeighbors.mpr t)
    have b := blue_pair_red_common 2 11 y i ne.symm blue
    have nn := deficit_nonnegative s.h y i
    rw [deg_ten dm,Diamond.cross s.h] at b
    have point (z : V) : A y z * A i z = if z ∈ redNeighbors A y then A i z else 0 := by
      rcases s.h.binary y z with a | a <;> simp [a]
    simp only [point] at b
    rw [← sum_filter,filter_mem_eq_inter,univ_inter] at b
    norm_num [V] at b
    omega
  have low (z : V) (hz : z ∈ redNeighbors A y) :
      3 + (if z = x then 6 else 0) ≤ ∑ i ∈ s.rim, A i z := by
    by_cases en : z = x
    · subst z
      have a (i : V) (hi : i ∈ s.rim) : A i x = 1 :=
        (s.h.symm i x).trans (mem_redNeighbors.mp (s.sub_cycle hi))
      rw [sum_congr rfl a,sum_const,ite_eq_left rfl,s.card_cycle]
      decide
    rw [ite_eq_right en,add_zero]
    exact s.touches (mem_pool.mpr ⟨Ne.symm en,(s.h.binary x z).resolve_right fun a =>
      disjoint_left.mp dis (mem_redNeighbors.mpr a) hz⟩)
  have t := sum_le_sum low
  rw [sum_comm (s := redNeighbors A y) (t := s.rim)] at t
  have v := t.trans (sum_le_sum bound)
  have mx := mem_redNeighbors.mpr ((s.h.symm y x).trans xy)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left mx,sum_const,sum_const,
    s.card_cycle,nsmul_eq_mul,nsmul_eq_mul,card_redNeighbors s.h] at v
  norm_num at v
  omega

include s in
theorem all_lower (y : V) : 10 ≤ deg A y := by
  by_cases gy : placed A y
  · exact le_of_eq (deg_ten gy).symm
  have gx : placed A x := ⟨_,_,s.face 0⟩
  rcases s.h.binary x y with b | b
  · have hy : y ∈ pool A x := mem_pool.mpr ⟨fun e => gy (e ▸ gx),b⟩
    have hit : ∃ i ∈ s.rim, A i y = 1 := by
      by_contra! bad
      have a := s.touches hy
      rw [sum_eq_zero (fun i hi => (s.h.binary i y).resolve_right (bad i hi))] at a
      norm_num at a
    obtain ⟨i,hi,iy⟩ := hit
    have gi := (s.linked hi).1
    obtain ⟨t⟩ := nine s.h gi
    exact t.extra_lower (edge_extra s.h gi (extra.mpr gy) iy)
  exact s.extra_lower (edge_extra s.h gx (extra.mpr gy) b)

include s in
theorem few : (extras A).card ≤ 4 := by
  obtain ⟨u,_,eq,_⟩ := s.off
  have sub : (extras A).erase u ⊆ pool A x := by
    intro z hz
    obtain ⟨ne,m⟩ := mem_erase.mp hz
    have n := extra.mp m
    apply mem_pool.mpr
    refine ⟨fun a => n (a ▸ (show placed A x from ⟨_,_,s.face 0⟩)),?_⟩
    apply (s.h.binary x z).resolve_right
    intro a
    have az := mem_redNeighbors.mpr a
    rw [eq,mem_insert] at az
    exact n (s.linked (az.resolve_left ne)).1
  have low := sum_le_sum (s := (extras A).erase u) fun z hz => s.touches (sub hz)
  rw [sum_comm] at low
  have t := low.trans (sum_le_sum fun i hi =>
    at_most_one s.h (s.linked hi).1 (erase_subset u (extras A)))
  rw [sum_const,sum_const,s.card_cycle,nsmul_eq_mul] at t
  have := card_le_card (show extras A ⊆ insert u ((extras A).erase u) by
    intro z hz
    by_cases e : z = u
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨e,hz⟩)))
  rw [card_insert_of_notMem (notMem_erase _ _)] at this
  norm_num at t
  omega

end Tour

theorem some_extra (h : Avoiding 2 11 A) : (extras A).Nonempty := by
  by_contra empty
  have all (x : V) : placed A x := by
    by_contra b
    exact empty ⟨x,extra.mpr b⟩
  let f : V → V → ℤ := fun i j => if j ∈ bare A i then 1 else 0
  have sym (i j : V) : f i j = f j i := by
    have iff : j ∈ bare A i ↔ i ∈ bare A j := ⟨Bare.flip h,Bare.flip h⟩
    simp only [f,iff]
  have diag (i : V) : f i i = 0 := by simp [f,h.loopless]
  have eq (i : V) : (∑ j, f i j) = 1 := by
    obtain ⟨u,a,_⟩ := unique_bare h (all i)
    simp only [f,a,mem_singleton]
    simp
  obtain ⟨v,hv⟩ := even_double_sum f sym diag
  simp [eq,V] at hv
  omega

end LeapsInBounds.Proofs.BookRamseyB3.At29
