module

public import LeapsInBounds.Proofs.BookRamseyB3.NoFace29
public import LeapsInBounds.Proofs.BookRamseyB3.Weighted

@[expose] public section

/-! At 29 vertices parity pays for the small deficit at odd degrees.
The triangle inequalities leave only two ordinary exceptions, ruled
out by the corner lemma and by the link argument. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (even_double_sum)
open Finset
set_option maxHeartbeats 8000000
variable {A : Mat}

def u (d : ℤ) := min 90 (min (50*d-489) (100*d-989))
def weights : Weighted.Weights where
  D := fun _ => 0
  u := u

theorem bound (d : ℤ) : u d ≤ 90 ∧ u d ≤ 50*d-489 ∧ u d ≤ 100*d-989 := by
  unfold u
  omega

theorem plain_cases (x y z a t c : ℤ)
    (ha : a = 1 ∨ a = 2 ∧ x+y ≤ 11+4+(a+t+c)) (ht : t = 1 ∨ t = 2 ∧ y+z ≤ 11+4+(a+t+c))
    (hc : c = 1 ∨ c = 2 ∧ z+x ≤ 11+4+(a+t+c))
    (hs : x+y+z ≤ 29+a+t+c)
    (sx : Faces.safe 29 11 x y z a t c) (sy : Faces.safe 29 11 y z x t c a)
    (sz : Faces.safe 29 11 z x y c a t)
    (ex : ¬ (x=10 ∧ y=10 ∧ z=10 ∧ a=2 ∧ t=2 ∧ c=2)) :
    Weighted.face 50 weights x y z a t c ≤ 0 := by
  have bad (p q r i j k : ℤ) (h : Faces.safe 29 11 p q r i j k) :
      ¬ (p=11 ∧ q=10 ∧ r=10 ∧ i=2 ∧ j=2 ∧ k=2) := by
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact (by unfold Faces.safe;decide : ¬ Faces.safe 29 11 11 10 10 2 2 2) h
  have px := bad _ _ _ _ _ _ sx
  have py := bad _ _ _ _ _ _ sy
  have pz := bad _ _ _ _ _ _ sz
  clear bad sx sy sz
  have ax := bound x
  have ay := bound y
  have az := bound z
  unfold Weighted.face Weighted.part Weighted.pair weights
  rcases ha with rfl | ⟨rfl,ha⟩ <;> rcases ht with rfl | ⟨rfl,ht⟩ <;>
    rcases hc with rfl | ⟨rfl,hc⟩ <;> norm_num at * <;> omega

theorem test (h : Avoiding 2 11 A) : Weighted.Test 50 25 weights A := by
  refine ⟨by decide,?_,?_⟩
  · intro i j
    have a := bound (deg A i)
    have b := bound (deg A j)
    unfold Weighted.pair weights
    norm_num
    omega
  intro i j k a b c hex
  have y := fun l q r p => hex l p q r
  have z := fun l r p q => hex l p q r
  have e1 := Diamond.side h a b c hex
  have e2 := Diamond.side h b c a y
  have e3 := Diamond.side h c a b z
  have hp := triangle_neighborhoods h a ((h.symm i k).trans c) b
  rw [Diamond.comm h i k] at hp
  rw [show common A j k + common A k i + common A i j =
    common A i j + common A j k + common A k i by ring] at e2
  rw [show common A k i + common A i j + common A j k =
    common A i j + common A j k + common A k i by ring] at e3
  refine plain_cases _ _ _ _ _ _ e1 e2 e3 (by omega) (Faces.safe_side h a b c hex)
    (Faces.safe_side h b c a y) (Faces.safe_side h c a b z) ?_
  rintro ⟨di,dj,dk,ci,cj,ck⟩
  exact no_face h (show Face A i j k from ⟨a,(h.symm _ _).trans c,b,di,dj,dk,ci,
    (Diamond.comm h _ _).trans ck,cj,hex⟩)

def degreeSum (A : Mat) : ℤ := ∑ i, deg A i

def loss (A : Mat) (i : V) := ∑ j, A i j * (2 - common A i j)

def slack (A : Mat) (i : V) := rowDeficit 2 11 A i - loss A i - deg A i % 2

theorem degreeSum_even (h : Avoiding 2 11 A) : ∃ z, degreeSum A = 2*z :=
  even_double_sum A h.symm h.loopless

theorem loss_even (h : Avoiding 2 11 A) (i : V) : ∃ z, loss A i = 2*z := by
  obtain ⟨z,hz⟩ := even_double_sum (tri A i) (tri_last h i) (fun v => by simp [tri,h.loopless])
  refine ⟨deg A i - z, ?_⟩
  simp_rw [tri_row h] at hz
  unfold loss
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hz,deg]
  ring

theorem row (i : V) : rowDeficit 2 11 A i = 46*deg A i + degreeSum A - 448 -
    deg A i ^ 2 - 2*(∑ j, A i j * deg A j) := by
  rw [deficit_row_sum]
  unfold degreeSum
  norm_num

theorem slack_nonneg (h : Avoiding 2 11 A) (i : V) : 0 ≤ slack A i := by
  have hr : loss A i ≤ rowDeficit 2 11 A i := by
    apply sum_le_sum
    intro j _
    rcases h.binary i j with e | e
    · rw [e,zero_mul]
      exact deficit_nonnegative h i j
    · rw [e,one_mul,red_common h i j e]
      omega
  obtain ⟨m,hm⟩ := degreeSum_even h
  obtain ⟨l,hl⟩ := loss_even h i
  have even : ∃ z, deg A i ^ 2 = 2*z + deg A i % 2 := by
    have t : ∀ d ∈ List.range 30, (d:ℤ)^2 % 2 = (d:ℤ)%2 := by
      have check : (List.range 30).all (fun d => decide ((d:ℤ)^2%2=(d:ℤ)%2)) = true := by decide
      exact fun d hd => of_decide_eq_true (List.all_eq_true.mp check d hd)
    obtain ⟨d,hd,ed⟩ := Edge.degree_mem h i
    rw [ed]
    exact ⟨(d:ℤ)^2 / 2,by have := t d hd; omega⟩
  obtain ⟨z,hz⟩ := even
  unfold slack
  rw [row] at hr ⊢
  omega

theorem upper12 : UpperBound 3 12 29 := by
  refine upperBound_of_no_avoiding (r := 2) (b := 11) (by decide) (by decide) ?_
  intro A h
  have tbl : (List.range 30).all (fun d =>
      decide (50*(beta 29 2 11 d - (d:ℤ)%2) < (d:ℤ)*u d)) = true := by decide +kernel
  have strict (i : V) :
      50*(beta 29 2 11 (deg A i) - rowDeficit 2 11 A i) <
      ∑ j, A i j * Weighted.directed 50 weights (deg A i) (deg A j) (common A i j) := by
    have good : 50*(beta 29 2 11 (deg A i) - deg A i%2) < deg A i * u (deg A i) := by
      obtain ⟨d,hd,ed⟩ := Edge.degree_mem h i
      rw [ed]
      exact of_decide_eq_true (List.all_eq_true.mp tbl d hd)
    have non := slack_nonneg h i
    unfold slack loss at non
    have sd : (∑ j, A i j) = deg A i := rfl
    simp only [Weighted.directed,weights,mul_zero,zero_mul,add_zero,mul_sub,sum_sub_distrib,
      ← sum_mul,sd,mul_left_comm (A i _) (50:ℤ),← mul_sum]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sd] at non
    linarith! only [good,non]
  have total := (sum_lt_sum_of_nonempty (univ_nonempty (α := V)) (fun i _ => strict i)).trans_le
    (Weighted.directed_sum (test h) h)
  rw [← mul_sum,sum_sub_distrib,global_deficit_sum 2 11 h.symm,sub_self] at total
  norm_num at total

end LeapsInBounds.Proofs.BookRamseyB3.At29
