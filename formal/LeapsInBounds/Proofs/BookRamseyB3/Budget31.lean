module

public import LeapsInBounds.Proofs.BookRamseyB3.Pay31
public import LeapsInBounds.Proofs.BookRamseyGen.States

@[expose] public section

/-! At order 31 the weighted edge argument only needs nonnegative blue slack. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (even_double_sum)
open Finset
variable {A : Mat} {W : Choice}

def mass (A : Mat) : ℤ := ∑ i, deg A i

def loss (A : Mat) (i : V) := ∑ j, A i j * (2 - common A i j)

def slack (A : Mat) (i : V) := rowDeficit 2 12 A i - loss A i

theorem mass_even (h : Avoiding 2 12 A) : ∃ z, mass A = 2*z :=
  even_double_sum A h.symm h.loopless

theorem row (i : V) : rowDeficit 2 12 A i = 49*deg A i + mass A - 510 -
    deg A i ^ 2 - 2*(∑ j, A i j * deg A j) := by
  rw [deficit_row_sum]
  unfold mass
  norm_num

theorem slack_nonneg (h : Avoiding 2 12 A) (i : V) : 0 ≤ slack A i := by
  have hr : loss A i ≤ rowDeficit 2 12 A i := by
    apply sum_le_sum
    intro j _
    rcases h.binary i j with e | e
    · rw [e,zero_mul]
      exact deficit_nonnegative h i j
    · rw [e,one_mul,red_common h i j e]
      omega
  exact sub_nonneg.mpr hr

def gap (W : Choice) (M d : ℤ) : ℤ :=
  d * W.W.u d - W.L * beta 31 2 12 d - W.W.D d * (beta 31 2 12 d + M - 31*d)

theorem bookkeep (A : Mat) (W : Choice) (i : V) :
    (∑ j, A i j * Weighted.directed W.L W.W (deg A i) (deg A j) (common A i j)) =
      gap W (mass A) (deg A i) + (W.L + W.W.D (deg A i))*slack A i -
        W.L*(rowDeficit 2 12 A i - beta 31 2 12 (deg A i)) := by
  have split (j : V) :
      A i j * Weighted.directed W.L W.W (deg A i) (deg A j) (common A i j) =
        A i j * W.W.u (deg A i) +
        2*W.W.D (deg A i) * (A i j * deg A i - A i j * deg A j) -
        (W.L+W.W.D (deg A i)) * (A i j * (2-common A i j)) := by
    unfold Weighted.directed
    ring
  have sd : (∑ j, A i j) = deg A i := rfl
  simp only [split,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,sd]
  unfold gap slack loss beta
  rw [row]
  norm_num
  ring

theorem gap_sum (hw : check W = true) (hk : 0 ≤ W.K) (h : Avoiding 2 12 A) :
    (∑ i, gap W (mass A) (deg A i)) ≤ 0 := by
  have ss := directed_sum hw hk h
  have t : (∑ i, (W.L + W.W.D (deg A i))*slack A i) ≥ 0 :=
    sum_nonneg fun i _ => mul_nonneg (by have := d_check hw h i; omega) (slack_nonneg h i)
  simp_rw [bookkeep] at ss
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,
      global_deficit_sum 2 12 h.symm] at ss
  linarith! only [ss,t]

end LeapsInBounds.Proofs.BookRamseyB3.At31
