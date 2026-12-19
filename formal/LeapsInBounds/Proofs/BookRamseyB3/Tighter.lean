module

public import LeapsInBounds.Proofs.BookRamseyB3.FaceBounds

@[expose] public section

/-! The degree test for the upper bound at order 37. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.Tighter
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open Bare Faces

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def check (N : ℕ) (b : ℤ) (u : ℤ → ℤ) (result : ℤ) : Bool :=
  (List.range (N+1)).all fun d => (List.range (d+1)).all fun a =>
    decide (0 ≤ spare N b u d a ∧ (spare N b u d a = 0 → (d:ℤ) = result))

theorem degree {N : ℕ} {b result : ℤ} {A : Fin N → Fin N → ℤ} {u : ℤ → ℤ}
    (cert : Certificate N b u) (hn : 2*b + 4 < (N:ℤ)) (h : Avoiding 2 b A)
    (test : check N b u result = true) (i : Fin N) : deg A i = result := by
  have pt (d a : ℕ) (hd : d ≤ N) (ha : a ≤ d) :
      0 ≤ spare N b u d a ∧ (spare N b u d a = 0 → (d:ℤ) = result) := by
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp test d (List.mem_range.mpr (Nat.lt_succ_of_le hd))) a
      (List.mem_range.mpr (Nat.lt_succ_of_le ha)))
  have eq := rigid u cert hn h (fun d a hd ha => (pt d a hd ha).1) i
  have hs := Finset.card_le_univ (redNeighbors A i)
  rw [Fintype.card_fin] at hs
  rw [← card_redNeighbors h] at eq ⊢
  exact (pt _ (bare A i).card hs (Finset.card_le_card (Finset.filter_subset _ _))).2 eq

def u16 (d : ℤ) := min 103 (min (50*d-619) (100*d-1249))

theorem cert16 : Certificate 37 15 u16 := by
  have bound (d : ℤ) :
      u16 d ≤ 103 ∧ u16 d ≤ 50*d-619 ∧ u16 d ≤ 100*d-1249 := by unfold u16; omega
  constructor
  · intro x y z a t c ha ht hc hs _ _ _
    have hx := bound x
    have hy := bound y
    have hz := bound z
    unfold part
    rcases ha with rfl | ⟨rfl,ha⟩ <;> rcases ht with rfl | ⟨rfl,ht⟩ <;>
      rcases hc with rfl | ⟨rfl,hc⟩ <;> norm_num at * <;> omega
  · intro x y z t hs
    have hx := bound x
    have hy := bound y
    have hz := bound z
    have ht := bound t
    norm_num at hs
    omega

theorem upper16 : UpperBound 3 16 37 := by
  refine upperBound_of_no_avoiding (r := 2) (b := 15) (by decide) (by decide) ?_
  intro A h
  have test : check 37 15 u16 (-1) = true := by decide +kernel
  have reg := degree cert16 (by decide) h test
  have hp := deg_nonneg h 0
  have hz := reg 0
  omega

end LeapsInBounds.Proofs.BookRamseyB3.Tighter
