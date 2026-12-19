module

public import LeapsInBounds.Proofs.BookRamseyB3.SeriesCharges
public import LeapsInBounds.Proofs.BookRamseyGen.States

@[expose] public section

/-! Sum all the charges. The ordered-pair expression is the cubic kernel
minus the endpoint fees. The common-neighbour term cancels row by row. -/
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (even_double_sum)
namespace LeapsInBounds.Proofs.BookRamseyB3.Series

variable (w : Sheet) {A : Cubic.Mat w.order}

def mass {N : ℕ} (A : Cubic.Mat N) : ℤ := ∑ i, deg A i

theorem even_mass {N : ℕ} {b : ℤ} {A : Cubic.Mat N} (h : Avoiding 2 b A) : ∃ z, mass A = 2*z :=
  even_double_sum A h.symm h.loopless

def term (w : Sheet) (A : Cubic.Mat w.order) (i j : Fin w.order) : ℤ :=
  if i=j then 0 else cost w (deg A i) (deg A j) (common A i j) (A i j)

def pay (w : Sheet) (A : Cubic.Mat w.order) (i j : Fin w.order) : ℤ :=
  if i=j then 0 else fee w (deg A i) (deg A j) (common A i j) (A i j)

theorem pay_sum (h : Avoiding 2 w.cap A) (i : Fin w.order) :
    (∑ j, pay w A i j) + Cubic.diag (form w) w.order (deg A i) = vertex w (deg A i) (mass A) := by
  let t := w.rows[(deg A i).toNat]?.getD default
  have loop : common A i i = deg A i := by
    rw [Diamond.cross h]
    exact sum_congr rfl fun k _ => by rcases h.binary i k with e|e <;> simp [e]
  have pt (j : Fin w.order) : pay w A i j =
      t.blue + A i j * (t.red - t.blue) + t.mass * deg A j +
      t.pages * (common A i j - (A i j * deg A j - A i j)) -
      (if j = i then t.blue + t.mass * deg A i + t.pages * deg A i else 0) := by
    by_cases e : i=j
    · subst j
      simp [pay,h.loopless,loop]
    unfold pay fee
    rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    dsimp only
    rcases h.binary i j with a|a <;> simp [a,t]
  have d : (∑ j, A i j) = deg A i := rfl
  have m : (∑ j, deg A j) = mass A := rfl
  simp only [pt,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    common_row_sum,d,m]
  change _ = Cubic.diag (form w) w.order (deg A i) + deg A i * t.red + ((w.order:ℤ) - 1 - deg A i) * t.blue +
    (mass A - deg A i) * t.mass
  norm_num
  ring

theorem ledger (h : Avoiding 2 w.cap A) :
    0 ≤ (∑ i, ∑ j, term w A i j) + 2 * (∑ i, vertex w (deg A i) (mass A)) := by
  let G := fun i j => if i=j then Cubic.diag (form w) w.order (deg A i)
    else Cubic.entry (form w) w.order (deg A i) (deg A j) (common A i j) (A i j)
  have pos : 0 ≤ ∑ i, ∑ j, G i j := Cubic.nonneg (form w) h
  have pt (i j : Fin w.order) : term w A i j =
      2 * G i j - pay w A i j - pay w A j i -
      (if j=i then 2 * Cubic.diag (form w) w.order (deg A i) else 0) := by
    by_cases e : i=j
    · subst j; simp [term,pay,G]
    simp only [term,pay,G,cost,ite_eq_right e,ite_eq_right (Ne.symm e),
      Diamond.comm h j i,h.symm j i,sub_zero]
  have row (i : Fin w.order) : (∑ j, pay w A i j) =
      vertex w (deg A i) (mass A) - Cubic.diag (form w) w.order (deg A i) :=
    eq_sub_of_add_eq (pay_sum w h i)
  have backwards : (∑ i, ∑ j, pay w A j i) = ∑ i, ∑ j, pay w A i j := sum_comm
  simp only [pt,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum]
  rw [backwards]
  simp only [row,sum_sub_distrib]
  linarith only [pos]

theorem negative (v : Valid w) (degrees : ∀ i, stop w (deg A i))
    (low : w.low ≤ mass A) (high : mass A ≤ w.high)
    (hp : 0 < w.order) :
    (∑ i, vertex w (deg A i) (mass A)) < 0 := by
  have : NeZero w.order := ⟨by omega⟩
  exact sum_neg (fun i _ => v.bound _ _ (degrees i) low high) univ_nonempty

end LeapsInBounds.Proofs.BookRamseyB3.Series
