module

public import LeapsInBounds.Proofs.BookRamseyB3.Spines29

@[expose] public section

/-! At length ten the cycle comprises the whole red neighbourhood of x.
The row for a page and a row for either of its two extensions have
weight four. They have only the corresponding endpoint in common. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

def turn (r : Row) (j : ℕ) : Row := fun i => r (j+i)
def joint (r t : Row) : ℤ := ∑ j ∈ range 10, r j * t j
def condition (r t : Row) : Prop :=
  (t 0 = 1 ∨ t 1 = 1) →
    (t 0*t 1 = 0 ∧ t 2 = 0 ∧ t 9 = 0 ∧ ones 10 t = 4 ∧ joint r t = 1)
instance (r t : Row) : Decidable (condition r t) := by unfold condition; infer_instance

namespace Tour
variable {A : Mat} {x y : V} (s : Tour A x 10)

theorem inj_shift (k i j : ℕ) (hi : i < 10) (hj : j < 10)
    (e : s.v (k+i) = s.v (k+j)) : i = j := by
  have per (m : ℕ) : s.v (m%10) = s.v m := by simpa using s.periodic (by decide) 0 m
  have a := s.inj ((k+i)%10) (by omega) ((k+j)%10) (by omega)
    (by rw [per,per];exact e)
  omega

theorem full (k : ℕ) : (range 10).image (fun i => s.v (k+i)) = redNeighbors A x := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_redNeighbors.mpr (s.start _)
  rw [card_image_of_injOn (fun i hi j hj => s.inj_shift k i j (mem_range.mp hi)
    (mem_range.mp hj)),card_range]
  have t := card_redNeighbors s.h x
  rw [(s.face 0).dx] at t
  omega

theorem weight (k : ℕ) (z : V) : ones 10 (s.row k z) = common A x z := by
  rw [Diamond.cross s.h]
  have point (y : V) : A x y * A z y = if y ∈ redNeighbors A x then A y z else 0 := by
    rcases s.h.binary x y with a | a <;> simp [a,s.h.symm y z]
  simp only [point]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← s.full k,
    sum_image (fun i hi j hj => s.inj_shift k i j (mem_range.mp hi) (mem_range.mp hj))]
  rfl

theorem row_turn (k j : ℕ) (u : V) : turn (s.row k u) j = s.row (k+j) u := by
  funext i
  simp only [turn,row,add_assoc]

theorem connected (k : ℕ) (hy : y ∈ pool A x) (red : A (s.w k) y = 1) :
    condition (s.row k (s.w k)) (s.row k y) := by
  intro hit
  have data : ∃ i < 2, A (s.v (k+i)) (s.w k) = 1 ∧ A (s.v (k+i)) y = 1 ∧
      common A x y = 4 ∧
      (∀ z, A x z = 1 → A (s.w k) z = 1 → A y z = 1 → z = s.v (k+i)) := by
    rcases hit with a | b
    · exact ⟨0,by decide,(s.ws k).xp,a,(s.face k).extension s.h (s.ws k) hy red a⟩
    exact ⟨1,by decide,(s.ws k).ip,b,((s.face k).swap s.h).extension s.h
      ⟨(s.ws k).ip,(s.ws k).xp,(s.ws k).ne⟩ hy red b⟩
  obtain ⟨i,hi,ai,bi,c,f⟩ := data
  have point (j : ℕ) (hj : j ∈ range 10) :
      s.row k (s.w k) j * s.row k y j = if j = i then 1 else 0 := by
    by_cases eq : j = i
    · subst j
      simp [row,ai,bi]
    rw [ite_eq_right eq]
    unfold row
    rcases s.h.binary (s.v (k+j)) (s.w k) with a | a
    · simp [a]
    rcases s.h.binary (s.v (k+j)) y with b | b
    · simp [b]
    have e := f _ (s.start (k+j)) ((s.h.symm _ _).trans a) ((s.h.symm _ _).trans b)
    exact False.elim (eq (s.inj_shift k j i (mem_range.mp hj) (by omega) e))
  have hit' : A (s.v k) y = 1 ∨ A (s.v (k+1)) y = 1 := hit
  refine ⟨?_,?_,?_,by rw [s.weight,c],?_⟩
  · rcases s.h.binary (s.v k) y with a | a
    · exact mul_eq_zero_of_left a _
    have b := (s.h.binary (s.v (k+1)) y).resolve_right
      (fun b => red_ne s.h red (s.single k hy a b).symm)
    exact mul_eq_zero_of_right _ b
  · apply (s.h.binary (s.v (k+2)) y).resolve_right
    intro h
    obtain ⟨t,u⟩ := s.block_right k hy red h
    omega
  · apply (s.h.binary (s.v (k+9)) y).resolve_right
    intro h
    have u := s.block_left (k+9) hy (by rw [s.wpers];exact red) h
    rw [show k+9+1=k+10 by omega,show k+9+2=k+1+10 by omega,s.period,s.period] at u
    omega
  unfold joint
  rw [sum_congr rfl point,sum_ite_eq',ite_eq_left (mem_range.mpr (by omega : i < 10))]

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At29
