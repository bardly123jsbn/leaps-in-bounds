module

public import LeapsInBounds.Proofs.BookRamseyB3.Charges38

@[expose] public section

/-! Count four-step closed walks based at a vertex by their midpoint
and by their two neighbours of the base. For different neighbours, use
the blue codegree bound, corrected by the exact count on a triangle. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat}

theorem self (h : Avoiding 2 16 A) (i : V) : common A i i = deg A i := by
  rw [Diamond.cross h]
  exact sum_congr rfl fun k _ => by rcases h.binary i k with e|e <;> simp [e]

theorem paths (h : Avoiding 2 16 A) (i : V) :
    (∑ j, ∑ k, A i j * A i k * common A j k) = ∑ z, common A i z * common A i z := by
  have eq (j k : V) : A i j * A i k * common A j k =
      ∑ z, (A i j * A j z) * (A i k * A k z) := by
    rw [Diamond.cross h,mul_sum]
    exact sum_congr rfl (fun z _ => by ring)
  simp only [eq]
  calc
    _ = ∑ j, ∑ z, ∑ k, (A i j * A j z) * (A i k * A k z) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum,← sum_mul,common]

def correction (A : Mat) (i j k : V) :=
  tri A i j k * (20 + common A j k - deg A j - deg A k)

theorem pair_bound (h : Avoiding 2 16 A) (i j k : V) :
    A i j * A i k * common A j k ≤
      (A i j * deg A j - 10 * A i j) * A i k +
      (A i k * deg A k - 10 * A i k) * A i j +
      (if k = j then 20 * A i j - A i j * deg A j else 0) + correction A i j k := by
  unfold correction tri
  rw [h.symm k i]
  by_cases e : k = j
  · subst k
    rcases h.binary i j with a|a <;> simp [a,h.loopless,self h]; omega
  rw [ite_eq_right e]
  rcases h.binary i j with a|a
  · simp [a]
  rcases h.binary i k with b|b
  · simp [b]
  rcases h.binary j k with c|c
  · have := blue_pair_red_common 2 16 j k (Ne.symm e) c
    have := deficit_nonnegative h j k
    simp only [a,b,c,one_mul,zero_mul,mul_one,add_zero]
    omega
  simp only [a,b,c,one_mul,mul_one]
  omega

def four (A : Mat) (i j : V) :=
  if i = j then 0 else quad (deg A i) (deg A j) (common A i j) (A i j)

theorem walk_bound (h : Avoiding 2 16 A) (i : V) :
    (∑ j, four A i j) + 21 * deg A i * (deg A i - 1) ≤ ∑ j, ∑ k, correction A i j k := by
  have t := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ => pair_bound h i j k
  have d : (∑ j, A i j) = deg A i := rfl
  rw [paths h] at t
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,← sum_mul,
    sum_sub_distrib,d] at t
  have pt (j : V) : four A i j =
      common A i j * common A i j - common A i j -
      (2 * (deg A i - 1)) * (A i j * deg A j) -
      (if j=i then deg A i * (deg A i - 1) else 0) := by
    by_cases e : i=j
    · subst j
      simp [four,self h,h.loopless]
      ring
    rw [four,ite_eq_right e,ite_eq_right (Ne.symm e),quad]
    ring
  simp only [pt,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,common_row_sum]
  linarith only [t]

end LeapsInBounds.Proofs.BookRamseyB3.At38
