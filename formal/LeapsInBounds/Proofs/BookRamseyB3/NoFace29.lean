module

public import LeapsInBounds.Proofs.BookRamseyB3.Outside29

@[expose] public section

/-! On the vertices not in a face, the many bare edges use more
deficit than the degrees can supply. This eliminates even a single face. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyB3.Bare
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {A : Mat} {x y : V}

noncomputable def extraCount (A : Mat) : ℤ := (extras A).card
noncomputable def surplus (A : Mat) : ℤ := ∑ y ∈ extras A, (deg A y - 10)

theorem mass (A : Mat) : (∑ y, deg A y) = 290 + surplus A := by
  have eq : (∑ y, (deg A y - 10)) = surplus A := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have g : placed A i := by simpa using hi
    rw [deg_ten g,sub_self]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin] at eq
  norm_num at eq
  omega

theorem other_end (h : Avoiding 2 11 A) (e : y ∈ extras A) :
    deg A y - 10 + (11 - extraCount A) ≤ ∑ i ∈ (extras A)ᶜ, A i y := by
  have part := sum_add_sum_compl (extras A) (fun i => A i y)
  have eq : (∑ i, A i y) = deg A y := sum_congr rfl fun i _ => h.symm i y
  rw [eq] at part
  have small := sum_le_sum (s := extras A) (f := fun i => A i y)
    (g := fun i => 1 - if i = y then 1 else 0) fun i _ => by
      by_cases a : i = y
      · subst i
        simp [h.loopless]
      rw [ite_eq_right a]
      have := h.binary i y
      omega
  rw [sum_sub_distrib,sum_const,sum_ite_eq',ite_eq_left e,nsmul_eq_mul,mul_one] at small
  unfold extraCount
  omega

theorem capacity (h : Avoiding 2 11 A) :
    surplus A + extraCount A * (11 - extraCount A) ≤ 29 - extraCount A := by
  have low := sum_le_sum (s := extras A) fun _ e => other_end h e
  rw [sum_comm,sum_add_distrib,sum_const,nsmul_eq_mul] at low
  have high := sum_le_sum (s := (extras A)ᶜ) fun i hi =>
    at_most_one h (show placed A i by simpa using hi) (Subset.refl (extras A))
  have t := low.trans high
  rw [sum_const,nsmul_eq_mul,mul_one,card_compl,Fintype.card_fin] at t
  have le : (extras A).card ≤ 29 := card_le_univ _
  rw [Nat.cast_sub le] at t
  exact t

theorem extra_row (h : Avoiding 2 11 A) (e : y ∈ extras A) :
    2*(deg A y - 10 + (11 - extraCount A)) ≤ rowDeficit 2 11 A y := by
  have term (i : V) (hi : i ∈ (extras A)ᶜ) : 2*A i y ≤ deficit 2 11 A y i := by
    rcases h.binary i y with a | a
    · rw [a,mul_zero]
      exact deficit_nonnegative h _ _
    have g : placed A i := by simpa using hi
    have z := Bare.mem.mp (Bare.flip h (edge_extra h g e a))
    have := red_common h y i z.1
    omega
  have le := mul_le_mul_of_nonneg_left (other_end h e) (by decide : (0:ℤ) ≤ 2)
  rw [mul_sum] at le
  exact (le.trans (sum_le_sum term)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => deficit_nonnegative h y i))

theorem shortage (s : Tour A x 9) (e : y ∈ extras A) :
    16 - 2*extraCount A + (deg A y - 12)^2 ≤ surplus A := by
  have low := extra_row s.h e
  rw [deficit_row_sum,mass] at low
  have d : (∑ i, A y i * 10) = deg A y * 10 := (sum_mul _ _ _).symm
  have high : deg A y * 10 ≤ ∑ i, A y i * deg A i := by
    rw [← d]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (s.all_lower i)
      (by have := s.h.binary y i;omega)
  norm_num at low
  linarith only [low,high]

theorem no_nine (s : Tour A x 9) : False := by
  obtain ⟨y,e⟩ := some_extra s.h
  have lo := shortage s e
  have hi := capacity s.h
  have one : 1 ≤ extraCount A := by
    have := card_pos.mpr (show (extras A).Nonempty from ⟨y,e⟩)
    unfold extraCount
    omega
  have few : extraCount A ≤ 4 := by have := s.few;unfold extraCount;omega
  by_cases single : extraCount A = 1
  · have sz : (extras A).card = 1 := by unfold extraCount at single;omega
    obtain ⟨u,hu⟩ := card_eq_one.mp sz
    rw [hu,mem_singleton] at e
    subst u
    rw [single,surplus,hu,sum_singleton] at lo
    linarith only [lo,sq_nonneg (deg A y-13),sq_nonneg (deg A y-12)]
  have two : 2 ≤ extraCount A := by omega
  linarith only [hi,lo,sq_nonneg (deg A y-12),two,
    mul_nonneg (sub_nonneg.mpr two) (sub_nonneg.mpr few)]

theorem no_face (h : Avoiding 2 11 A) {i j : V} (f : Face A x i j) : False := by
  obtain ⟨s⟩ := nine h (show placed A x from ⟨i,j,f⟩)
  exact no_nine s

end LeapsInBounds.Proofs.BookRamseyB3.At29
