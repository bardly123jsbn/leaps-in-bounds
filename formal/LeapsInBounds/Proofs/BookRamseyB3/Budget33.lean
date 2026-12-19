module

public import LeapsInBounds.Proofs.BookRamseyB3.Pay33
public import LeapsInBounds.Proofs.BookRamseyGen.States

@[expose] public section

/-! The row inequality for a weighted blue deficit, including its parity. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At33
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (even_double_sum)
open Finset
variable {A : Mat} {W : Weights}

def mass (A : Mat) : ℤ := ∑ i, deg A i

def loss (A : Mat) (i : V) := ∑ j, A i j * (2 - common A i j)

def slack (A : Mat) (i : V) := rowDeficit 2 13 A i - loss A i - deg A i % 2

theorem mass_even (h : Avoiding 2 13 A) : ∃ z, mass A = 2*z :=
  even_double_sum A h.symm h.loopless

theorem loss_even (h : Avoiding 2 13 A) (i : V) : ∃ z, loss A i = 2*z := by
  obtain ⟨z,hz⟩ := even_double_sum (tri A i) (tri_last h i) (fun v => by simp [tri,h.loopless])
  refine ⟨deg A i - z, ?_⟩
  simp_rw [tri_row h] at hz
  unfold loss
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hz,deg]
  ring

theorem row (i : V) : rowDeficit 2 13 A i = 52*deg A i + mass A - 576 -
    deg A i ^ 2 - 2*(∑ j, A i j * deg A j) := by
  rw [deficit_row_sum]
  unfold mass
  norm_num

theorem slack_nonneg (h : Avoiding 2 13 A) (i : V) : 0 ≤ slack A i := by
  have hr : loss A i ≤ rowDeficit 2 13 A i := by
    apply sum_le_sum
    intro j _
    rcases h.binary i j with e | e
    · rw [e,zero_mul]
      exact deficit_nonnegative h i j
    · rw [e,one_mul,red_common h i j e]
      omega
  obtain ⟨m,hm⟩ := mass_even h
  obtain ⟨l,hl⟩ := loss_even h i
  have even : ∃ z, deg A i ^ 2 = 2*z + deg A i % 2 := by
    have t : ∀ d ∈ List.range 34, (d:ℤ)^2 % 2 = (d:ℤ)%2 := by
      have check : (List.range 34).all (fun d => decide ((d:ℤ)^2%2=(d:ℤ)%2)) = true := by decide
      exact fun d hd => of_decide_eq_true (List.all_eq_true.mp check d hd)
    obtain ⟨d,hd,ed⟩ := dm h i
    rw [ed]
    exact ⟨(d:ℤ)^2 / 2,by have := t d hd; omega⟩
  obtain ⟨z,hz⟩ := even
  unfold slack
  rw [row] at hr ⊢
  omega

def gap (W : Weights) (M d : ℤ) : ℤ :=
  d * W.u d - 4*(beta 33 2 13 d - d%2) -
    W.D d * (beta 33 2 13 d + M - 33*d - d%2)

theorem bookkeep (A : Mat) (W : Weights) (i : V) :
    (∑ j, A i j * directed W (deg A i) (deg A j) (common A i j)) =
      gap W (mass A) (deg A i) + (4 + W.D (deg A i))*slack A i -
        4*(rowDeficit 2 13 A i - beta 33 2 13 (deg A i)) := by
  have split (j : V) :
      A i j * directed W (deg A i) (deg A j) (common A i j) =
        A i j * W.u (deg A i) +
        2*W.D (deg A i) * (A i j * deg A i - A i j * deg A j) -
        (4+W.D (deg A i)) * (A i j * (2-common A i j)) := by
    unfold directed Weighted.directed
    ring
  have sd : (∑ j, A i j) = deg A i := rfl
  simp only [split,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,sd]
  unfold gap slack loss beta
  rw [row]
  norm_num
  ring

theorem gap_sum (hw : check W = true) (h : Avoiding 2 13 A) :
    (∑ i, gap W (mass A) (deg A i)) ≤ 0 := by
  have ss := directed_sum hw h
  have t : (∑ i, (4 + W.D (deg A i))*slack A i) ≥ 0 :=
    sum_nonneg fun i _ => mul_nonneg (by have := d_check hw h i; omega) (slack_nonneg h i)
  simp_rw [bookkeep] at ss
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,
      global_deficit_sum 2 13 h.symm] at ss
  linarith! only [ss,t]

end LeapsInBounds.Proofs.BookRamseyB3.At33
