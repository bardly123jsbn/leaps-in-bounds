module

public import LeapsInBounds.Proofs.BookRamseyB3.FaceBounds

@[expose] public section

/-! Two saturated sides in an ordinary red triangle force all five vertices
blue to that triangle onto both opposite pages. The central vertex is a
sixth common red neighbour. This rules out the only critical triangle type. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At35
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyB3.Bare LeapsInBounds.Proofs.BookRamseyB3.Faces

set_option maxHeartbeats 3000000

def u (d : ℤ) := min 100 (min (60*d-710) (90*d-1070))

theorem cert : Certificate 35 14 u := by
  have bound (d : ℤ) :
      u d ≤ 100 ∧ u d ≤ 60*d-710 ∧ u d ≤ 90*d-1070 := by unfold u; omega
  constructor
  · intro x y z a t c ha ht hc hs sx _ _
    have hx := bound x
    have hy := bound y
    have hz := bound z
    have bad : ¬ (x=12 ∧ y=12 ∧ z=12 ∧ a=2 ∧ t=2 ∧ c=2) := by
      rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact (by unfold safe; decide : ¬ safe 35 14 12 12 12 2 2 2) sx
    clear sx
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

theorem upper15 : UpperBound 3 15 35 := by
  refine upperBound_of_no_avoiding (r := 2) (b := 14) (by decide) (by decide) ?_
  intro A h
  have test : (List.range 36).all (fun d =>
      decide (50*beta 35 2 14 d < (d:ℤ)*u d)) = true := by decide +kernel
  have strict (i : Fin 35) :
      50*beta 35 2 14 (deg A i) < (deg A i - count A i)*u (deg A i) + 100*count A i := by
    obtain ⟨d,hd,ed⟩ := Edge.degree_mem h i
    have ls := of_decide_eq_true (List.all_eq_true.mp test d hd)
    have pos : 0 ≤ count A i := by unfold count; positivity
    have le : 0 ≤ 100-u d := by unfold u; omega
    rw [ed]
    linarith only [mul_nonneg pos le,ls]
  have low := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 35))
    (fun i _ => strict i)
  rw [← Finset.mul_sum, ← global_deficit_sum 2 14 h.symm] at low
  have hp := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => edge u h i j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hp
  rw [total u h] at hp
  have hl := sum_nonpos u cert h
  unfold tripleSum at hl
  unfold rowDeficit at low
  linarith only [hp,hl,low]

end LeapsInBounds.Proofs.BookRamseyB3.At35
