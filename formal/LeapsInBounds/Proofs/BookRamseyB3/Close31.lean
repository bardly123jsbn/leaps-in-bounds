module

public import LeapsInBounds.Proofs.BookRamseyB3.Budget31
public import LeapsInBounds.Proofs.BookRamseyB3.Certificates31

@[expose] public section

/-! Three affine lower estimates for the total score.
The middle estimate sums to 21(M-338)^2 + 2(M-338) + 22. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
variable {A : Mat}

def line (M d : ℤ) := 530 + (21*(M-340)-544)*(d-10)

theorem ends (h : Avoiding 2 12 A) (i : V) :
    line 326 (deg A i) ≤ gap small 326 (deg A i) ∧
    line 340 (deg A i) ≤ gap small 340 (deg A i) ∧
    30*(deg A i - 11) ≤ gap large 342 (deg A i) := by
  have test : (List.range 32).all (fun d => decide
      (line 326 d ≤ gap small 326 d ∧ line 340 d ≤ gap small 340 d ∧
      30*((d:ℤ)-11) ≤ gap large 342 d)) = true := by decide +kernel
  obtain ⟨d,hd,ed⟩ := dm h i
  rw [ed]
  exact of_decide_eq_true (List.all_eq_true.mp test d hd)

theorem left (h : Avoiding 2 12 A) (hm : mass A ≤ 326) : False := by
  have pt (i : V) : line 326 (deg A i) + 21*(mass A-326) ≤ gap small (mass A) (deg A i) := by
    have a := (ends h i).1
    have b : -21 ≤ small.W.D (deg A i) := by simp [small];split <;> decide
    unfold gap at a ⊢
    linarith only [a,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr hm)]
  have t := (sum_le_sum (s := univ) fun i _ => pt i).trans
    (gap_sum checkSmall (by decide) h)
  unfold line at t
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at t
  unfold mass at *
  norm_num at t
  linarith! only [t,hm]

theorem between (h : Avoiding 2 12 A) (lo : 326 ≤ mass A) (hi : mass A ≤ 340) : False := by
  have pt (i : V) : line (mass A) (deg A i) ≤ gap small (mass A) (deg A i) := by
    obtain ⟨a,b,_⟩ := ends h i
    unfold gap line at a b ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hi),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr lo)]
  have t := (sum_le_sum (s := univ) fun i _ => pt i).trans
    (gap_sum checkSmall (by decide) h)
  unfold line at t
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,
    card_univ,Fintype.card_fin] at t
  change (31:ℕ) • (530:ℤ) + (21*(mass A-340)-544) * (mass A - (31:ℕ) • (10:ℤ)) ≤ 0 at t
  norm_num at t
  linarith only [t,sq_nonneg (mass A-338),sq_nonneg (mass A-338+1)]

theorem right (h : Avoiding 2 12 A) (hm : 342 ≤ mass A) : False := by
  have pt (i : V) : 30*(deg A i-11) ≤ gap large (mass A) (deg A i) := by
    have a := (ends h i).2.2
    have b : large.W.D (deg A i) ≤ 0 := by simp [large];split <;> decide
    unfold gap at a ⊢
    linarith only [a,mul_nonpos_of_nonpos_of_nonneg b (sub_nonneg.mpr hm)]
  have t := (sum_le_sum (s := univ) fun i _ => pt i).trans
    (gap_sum checkLarge (by decide) h)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin] at t
  unfold mass at hm
  norm_num at t
  linarith! only [t,hm]

theorem upper13 : UpperBound 3 13 31 := by
  refine upperBound_of_no_avoiding (r := 2) (b := 12) (by decide) (by decide) ?_
  intro A h
  obtain ⟨z,hz⟩ := mass_even h
  rcases le_or_gt (mass A) 326 with small | beyond
  · exact left h small
  rcases le_or_gt (mass A) 340 with mid | big
  · exact between h (by omega) mid
  exact right h (by omega)

end LeapsInBounds.Proofs.BookRamseyB3.At31
