module

public import LeapsInBounds.Proofs.BookRamseyB3.Walks38
public import LeapsInBounds.Proofs.BookRamseyGen.States

@[expose] public section

/-! Sum all the charges. The ordered-pair expression is the cubic kernel
minus the endpoint fees. The common-neighbour term cancels row by row. -/
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (even_double_sum)
namespace LeapsInBounds.Proofs.BookRamseyB3.At38

variable (w : Sheet) {A : Mat}

def mass (A : Mat) : ℤ := ∑ i, deg A i

theorem even_mass (h : Avoiding 2 16 A) : ∃ z, mass A = 2*z :=
  even_double_sum A h.symm h.loopless

def term (w : Sheet) (A : Mat) (i j : V) : ℤ :=
  if i=j then 0 else cost w (deg A i) (deg A j) (common A i j) (A i j)

def basic (w : Sheet) (A : Mat) (i j : V) : ℤ :=
  if i=j then 0 else baseFee w (deg A i) (deg A j) (common A i j) (A i j)

theorem basic_sum (h : Avoiding 2 16 A) (i : V) :
    (∑ j, basic w A i j) + Cubic.diag form 38 (deg A i) = vertex w (deg A i) (mass A) +
    mult w (deg A i) * (21*deg A i*(deg A i-1)) := by
  let t := w.rows[(deg A i).toNat]?.getD default
  have loop := self h i
  have pt (j : V) : basic w A i j =
      t.blue + A i j * (t.red - t.blue) + t.mass * deg A j +
      t.pages * (common A i j - (A i j * deg A j - A i j)) -
      (if j = i then t.blue + t.mass * deg A i + t.pages * deg A i else 0) := by
    by_cases e : i=j
    · subst j
      simp [basic,h.loopless,loop]
    unfold basic baseFee
    rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    dsimp only
    rcases h.binary i j with a|a <;> simp [a,t]
  have d : (∑ j, A i j) = deg A i := rfl
  have m : (∑ j, deg A j) = mass A := rfl
  simp only [pt,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    common_row_sum,d,m]
  simp only [vertex,t]
  norm_num
  ring

def pay (w : Sheet) (A : Mat) (i j : V) : ℤ :=
  basic w A i j + mult w (deg A i) * four A i j

def bonus (w : Sheet) (A : Mat) (i j k : V) :=
  mult w (deg A i) * correction A i j k

theorem pay_sum (v : Valid w) (h : Avoiding 2 16 A) (i : V) (di : stop w (deg A i)) :
    (∑ j, pay w A i j) + Cubic.diag form 38 (deg A i) ≤
    vertex w (deg A i) (mass A) + ∑ j, ∑ k, bonus w A i j k := by
  have wb := mul_le_mul_of_nonneg_left (walk_bound h i) (v.nn _ di)
  simp only [pay,bonus,sum_add_distrib,← mul_sum]
  linarith only [wb,basic_sum w h i]

theorem ledger (v : Valid w) (h : Avoiding 2 16 A) (d : ∀ i, stop w (deg A i)) :
    0 ≤ (∑ i, ∑ j, term w A i j) + 2 * (∑ i, vertex w (deg A i) (mass A)) +
      2 * tripleSum (bonus w A) := by
  let G := fun i j => if i=j then Cubic.diag form 38 (deg A i)
    else Cubic.entry form 38 (deg A i) (deg A j) (common A i j) (A i j)
  have pos : 0 ≤ ∑ i, ∑ j, G i j := Cubic.nonneg form h
  have pt (i j : V) : term w A i j =
      2 * G i j - pay w A i j - pay w A j i -
      (if j=i then 2 * Cubic.diag form 38 (deg A i) else 0) := by
    by_cases e : i=j
    · subst j; simp [term,pay,basic,four,G]
    simp only [term,pay,basic,four,fee,G,cost,ite_eq_right e,ite_eq_right (Ne.symm e),
      Diamond.comm h j i,h.symm j i,sub_zero]
  have total := sum_le_sum (s:=univ) fun i _ => pay_sum w v h i (d i)
  simp only [sum_add_distrib] at total
  have backwards : (∑ i, ∑ j, pay w A j i) = ∑ i, ∑ j, pay w A i j := sum_comm
  simp only [pt,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,tripleSum]
  rw [backwards]
  linarith only [pos,total]

theorem negative (v : Valid w) (degrees : ∀ i, stop w (deg A i))
    (low : w.low ≤ mass A) (high : mass A ≤ w.high) :
    (∑ i, vertex w (deg A i) (mass A)) < 0 := by
  have hh := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty
    (f:=fun i => vertex w (deg A i) (mass A)) (g:=fun _ => (0:ℤ))
    (fun i _ => v.bound _ _ (degrees i) low high)
  simpa only [sum_const_zero] using hh

end LeapsInBounds.Proofs.BookRamseyB3.At38
