module

public import LeapsInBounds.Proofs.BookRamseyB3.Charges40
public import LeapsInBounds.Proofs.BookRamseyGen.States

@[expose] public section

/-! Sum all the charges. The ordered-pair expression is the cubic kernel
minus the endpoint fees. The common-neighbour term cancels row by row. -/
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (even_double_sum)
namespace LeapsInBounds.Proofs.BookRamseyB3.At40

variable (w : Sheet) {A : Mat}

def mass (A : Mat) : ℤ := ∑ i, deg A i

theorem even_mass (h : Avoiding 2 17 A) : ∃ z, mass A = 2*z :=
  even_double_sum A h.symm h.loopless

def term (w : Sheet) (A : Mat) (i j : V) : ℤ :=
  if i=j then 0 else cost w (deg A i) (deg A j) (common A i j) (A i j)

def pay (w : Sheet) (A : Mat) (i j : V) : ℤ :=
  if i=j then 0 else fee w (deg A i) (deg A j) (common A i j) (A i j)

theorem pay_sum (h : Avoiding 2 17 A) (i : V) :
    (∑ j, pay w A i j) + Cubic.diag form 40 (deg A i) = vertex w (deg A i) (mass A) := by
  let t := w.rows[(deg A i).toNat]?.getD default
  have loop : common A i i = deg A i := by
    rw [Diamond.cross h]
    exact sum_congr rfl fun k _ => by rcases h.binary i k with e|e <;> simp [e]
  have pt (j : V) : pay w A i j =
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
  change _ = Cubic.diag form 40 (deg A i) + deg A i * t.red + (39 - deg A i) * t.blue +
    (mass A - deg A i) * t.mass
  norm_num
  ring

theorem ledger (h : Avoiding 2 17 A) :
    0 ≤ (∑ i, ∑ j, term w A i j) + 2 * (∑ i, vertex w (deg A i) (mass A)) := by
  let G := fun i j => if i=j then Cubic.diag form 40 (deg A i)
    else Cubic.entry form 40 (deg A i) (deg A j) (common A i j) (A i j)
  have pos : 0 ≤ ∑ i, ∑ j, G i j := Cubic.nonneg form h
  have pt (i j : V) : term w A i j =
      2 * G i j - pay w A i j - pay w A j i -
      (if j=i then 2 * Cubic.diag form 40 (deg A i) else 0) := by
    by_cases e : i=j
    · subst j; simp [term,pay,G]
    simp only [term,pay,G,cost,ite_eq_right e,ite_eq_right (Ne.symm e),
      Diamond.comm h j i,h.symm j i,sub_zero]
  have row (i : V) : (∑ j, pay w A i j) =
      vertex w (deg A i) (mass A) - Cubic.diag form 40 (deg A i) :=
    eq_sub_of_add_eq (pay_sum w h i)
  have backwards : (∑ i, ∑ j, pay w A j i) = ∑ i, ∑ j, pay w A i j := sum_comm
  simp only [pt,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum]
  rw [backwards]
  simp only [row,sum_sub_distrib]
  linarith only [pos]

theorem negative (v : Valid w) (degrees : ∀ i, stop w (deg A i))
    (low : w.low ≤ mass A) (high : mass A ≤ w.high)
    (large : w.large = 0 ∨ ∃ i, 19 ≤ deg A i) :
    (∑ i, vertex w (deg A i) (mass A)) < 0 := by
  have pt (i : V) : 40 * vertex w (deg A i) (mass A) + w.large * (40 * extra (deg A i) - 1) < 0 :=
    v.bound _ _ (degrees i) low high
  have hh := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => pt i)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hh
  norm_num at hh
  rcases large with he|⟨i,hi⟩
  · rw [he] at hh
    linarith only [hh]
  · have enough : 1 ≤ ∑ i, extra (deg A i) := by
      have nn (j : V) (_ : j ∈ univ) : 0 ≤ extra (deg A j) := by unfold extra; split <;> decide
      have := single_le_sum nn (mem_univ i)
      simpa only [extra,ite_eq_left hi] using this
    have nn := mul_nonneg v.large (show 0 ≤ 40 * (∑ j, extra (deg A j)) - 40 by omega)
    linarith only [nn,hh]

end LeapsInBounds.Proofs.BookRamseyB3.At40
