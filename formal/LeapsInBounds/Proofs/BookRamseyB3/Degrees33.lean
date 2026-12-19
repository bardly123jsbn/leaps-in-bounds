module

public import LeapsInBounds.Proofs.BookRamseyB3.Budget33
public import LeapsInBounds.Proofs.BookRamseyB3.Certificates33

@[expose] public section

/-! Three weight choices restrict all 33 degrees to 11 and 12. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At33
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

variable {A : Mat}

theorem outer_gap (h : Avoiding 2 13 A) {a : ℤ}
    (i : V) (ne : deg A i ≠ 11) : 0 ≤ gap (outer a) (mass A) (deg A i) ∧
    (gap (outer a) (mass A) (deg A i) = 0 → deg A i = 12) := by
  have test : (List.range 34).all (fun d => decide ((d:ℤ) ≠ 11 →
      0 ≤ gap (outer 2) 0 d ∧ (gap (outer 2) 0 d = 0 → (d:ℤ) = 12))) = true := by decide +kernel
  obtain ⟨x,hx,ex⟩ := dm h i
  rw [ex] at ne ⊢
  have b := of_decide_eq_true (List.all_eq_true.mp test x hx)
  have eq : gap (outer a) (mass A) x = gap (outer 2) 0 x := by
    simp [gap,outer,ne]
  rw [eq]
  exact b ne

theorem caseOuter (h : Avoiding 2 13 A) {a : ℤ}
    (hw : check (outer a) = true) (hh : 0 ≤ gap (outer a) (mass A) 11) :
    ∀ i, deg A i = 11 ∨ deg A i = 12 := by
  have ss := gap_sum hw h
  have nonneg (j : V) : 0 ≤ gap (outer a) (mass A) (deg A j) := by
    by_cases he : deg A j = 11
    · rwa [he]
    exact (outer_gap (a := a) h j he).1
  have hz := le_antisymm ss (sum_nonneg fun j _ => nonneg j)
  intro i
  by_cases he : deg A i = 11
  · exact Or.inl he
  exact Or.inr ((outer_gap (a := a) h i he).2
    ((sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp hz i (mem_univ i)))

def extra (d : ℤ) := gap middle 380 d - 2*(d-12)

theorem caseMiddle (h : Avoiding 2 13 A) (hm : mass A = 380) :
    ∀ i, deg A i = 11 ∨ deg A i = 12 := by
  have ss := gap_sum checkMiddle h
  rw [hm] at ss
  have test : (List.range 34).all (fun d => decide (0 ≤ extra d ∧
      (extra d ≤ 32 → (d:ℤ) = 11 ∨ (d:ℤ) = 12))) = true := by decide +kernel
  have pt (i : V) : 0 ≤ extra (deg A i) ∧ (extra (deg A i) ≤ 32 →
      deg A i = 11 ∨ deg A i = 12) := by
    obtain ⟨x,hx,ex⟩ := dm h i
    rw [ex]
    exact of_decide_eq_true (List.all_eq_true.mp test x hx)
  have tot : (∑ i, extra (deg A i)) ≤ 32 := by
    unfold extra
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
    unfold mass at hm
    rw [hm]
    norm_num
    linarith! only [ss]
  intro i
  exact (pt i).2 ((single_le_sum (f := fun j => extra (deg A j))
    (fun j _ => (pt j).1) (mem_univ i)).trans tot)

theorem degree (h : Avoiding 2 13 A) (i : V) : deg A i = 11 ∨ deg A i = 12 := by
  obtain ⟨z,hz⟩ := mass_even h
  rcases le_or_gt (mass A) 378 with lo | hi
  · refine caseOuter h checkPlus ?_ i
    norm_num [gap,outer,beta]
    omega
  by_cases mid : mass A = 380
  · exact caseMiddle h mid i
  refine caseOuter h checkMinus ?_ i
  norm_num [gap,outer,beta]
  omega

end LeapsInBounds.Proofs.BookRamseyB3.At33
