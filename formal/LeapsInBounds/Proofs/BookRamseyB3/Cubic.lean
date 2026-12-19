module

public import LeapsInBounds.Proofs.BookRamseyB3.FaceBounds

@[expose] public section

/-!
The third elementary symmetric sum of coordinatewise products gives a
positive semidefinite kernel, even after an arbitrary signed weighting.
Everything here uses integers. The diagonal and off-diagonal entries are
calculated from the degrees, edge colour and common-neighbour count.
-/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyB3.Cubic

variable {N : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ

def third (p q r : ℤ) := p^3 - 3*p*q + 2*r

def distinct (a b c : Fin N) : ℤ := if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0

theorem third_sum (f : Fin N → ℤ) :
    third (∑ a, f a) (∑ a, (f a)^2) (∑ a, (f a)^3) =
      ∑ a, ∑ b, ∑ c, distinct a b c * (f a * f b * f c) := by
  have pt (a b c : Fin N) :
      distinct a b c * (f a * f b * f c) =
      f a * f b * f c - (if b = a then f a ^ 2 else 0) * f c -
        (if c = a then f a ^ 2 * f b else 0) -
        (if c = b then f a * f b ^ 2 else 0) +
        (if c = a then if b = a then 2 * f a ^ 3 else 0 else 0) := by
    by_cases h : a = b
    · subst b
      by_cases q : a = c
      · subst c; simp [distinct]; ring
      · simp [distinct,Ne.symm q]; ring
    by_cases t : b = c
    · subst c; simp [distinct,Ne.symm h]; ring
    by_cases q : a = c
    · subst c; simp [distinct,h,Ne.symm h]; ring
    simp [distinct,h,t,q,Ne.symm h,Ne.symm q,Ne.symm t]
  simp only [pt,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
      ← mul_sum, ← sum_mul]
  unfold third
  ring

theorem commute (g : Fin N → Fin N → Fin N → Fin N → ℤ) :
    (∑ i, ∑ a, ∑ b, ∑ c, g i a b c) = ∑ a, ∑ b, ∑ c, ∑ i, g i a b c := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

def inner (U : Mat N) (i j : Fin N) (p : ℕ) : ℤ := ∑ a, (U i a * U j a)^p

theorem squares (U : Mat N) (W : Fin N → ℤ) :
    0 ≤ ∑ i, ∑ j, W i * W j * third (inner U i j 1) (inner U i j 2) (inner U i j 3) := by
  let f := fun (a b c i : Fin N) => W i * U i a * U i b * U i c
  have one (i j : Fin N) :
      W i * W j * third (inner U i j 1) (inner U i j 2) (inner U i j 3) =
      ∑ a, ∑ b, ∑ c, distinct a b c * (f a b c i * f a b c j) := by
    simp only [inner,pow_one]
    rw [third_sum (fun a => U i a * U j a)]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    unfold f
    ring
  have row (i : Fin N) :
      (∑ j, ∑ a, ∑ b, ∑ c, distinct a b c * (f a b c i * f a b c j)) =
      ∑ a, ∑ b, ∑ c, ∑ j, distinct a b c * (f a b c i * f a b c j) :=
    commute (fun j a b c => distinct a b c * (f a b c i * f a b c j))
  simp only [one,row]
  rw [commute (fun i a b c => ∑ j, distinct a b c * (f a b c i * f a b c j))]
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
  simp only [← mul_sum, ← sum_mul]
  exact mul_nonneg (by unfold distinct; split <;> decide) (mul_self_nonneg _)

def tag (A : Mat N) (i k : Fin N) : ℤ := if i = k then -1 else A i k

theorem counts (x y z c : ℤ) (f : ℤ → ℤ → ℤ) (N : ℕ) :
    c * f 1 1 + (x-c-z) * f 1 0 + (y-c-z) * f 0 1 +
      ((N:ℤ)-2-x-y+c+2*z) * f 0 0 + f (-1) z + f z (-1) =
    (N:ℤ) * f 0 0 + x * (f 1 0 - f 0 0) + y * (f 0 1 - f 0 0) +
      c * (f 1 1 - f 1 0 - f 0 1 + f 0 0) +
      (f (-1) z - (f 0 0 + z * (f 0 1 - f 0 0))) +
      (f z (-1) - (f 0 0 + z * (f 1 0 - f 0 0))) := by ring

def count (n : ℕ) (f : ℤ → ℤ → ℤ) (x y c z : ℤ) : ℤ :=
    c * f 1 1 + (x-c-z) * f 1 0 + (y-c-z) * f 0 1 +
      ((n:ℤ)-2-x-y+c+2*z) * f 0 0 + f (-1) z + f z (-1)

def self (n : ℕ) (f : ℤ → ℤ → ℤ) (x : ℤ) : ℤ :=
    x * f 1 1 + ((n:ℤ)-1-x) * f 0 0 + f (-1) (-1)

variable {b : ℤ} {A : Mat N}
theorem pair (h : Avoiding 2 b A) {i j : Fin N} (ne : i ≠ j) (f : ℤ → ℤ → ℤ) :
    (∑ k, f (tag A i k) (tag A j k)) =
      count N f (deg A i) (deg A j) (common A i j) (A i j) := by
  have pt (k : Fin N) : f (tag A i k) (tag A j k) =
      f 0 0 + A i k * (f 1 0 - f 0 0) + A j k * (f 0 1 - f 0 0) +
      A i k * A j k * (f 1 1 - f 1 0 - f 0 1 + f 0 0) +
      (if k = i then f (-1) (A i j) - (f 0 0 + A i j * (f 0 1 - f 0 0)) else 0) +
      (if k = j then f (A i j) (-1) - (f 0 0 + A i j * (f 1 0 - f 0 0)) else 0) := by
    by_cases ki : k=i
    · subst k; simp [tag,ne,Ne.symm ne,h.symm j i,h.loopless]
    by_cases kj : k=j
    · subst k; simp [tag,ne,Ne.symm ne,h.loopless]
    rcases h.binary i k with e|e <;> rcases h.binary j k with t|t <;>
      simp [tag,ki,kj,Ne.symm ki,Ne.symm kj,e,t]
    ring
  unfold count
  rw [counts, Diamond.cross h i j]
  simp only [pt,sum_add_distrib,← sum_mul,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,deg]

theorem diagonal (h : Avoiding 2 b A) (i : Fin N) (f : ℤ → ℤ → ℤ) :
    (∑ k, f (tag A i k) (tag A i k)) = self N f (deg A i) := by
  have pt (k : Fin N) : f (tag A i k) (tag A i k) =
      f 0 0 + A i k * (f 1 1 - f 0 0) +
        (if k=i then f (-1) (-1) - f 0 0 else 0) := by
    by_cases ki : k=i
    · subst k; simp [tag,h.loopless]
    rcases h.binary i k with e|e <;> simp [tag,ki,Ne.symm ki,e]
  simp only [pt,sum_add_distrib,← sum_mul,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,deg,self]
  ring

/-- A coordinate can depend on the red degree, and on whether the coordinate
is a red neighbour, a blue neighbour or the vertex itself (tag -1). -/
structure Form where
  coord : ℤ → ℤ → ℤ
  wt : ℤ → ℤ

variable (g : Form)

def product (x y : ℤ) (p : ℕ) (a b : ℤ) : ℤ := (g.coord x a * g.coord y b)^p

def entry (n : ℕ) (x y c r : ℤ) : ℤ :=
  g.wt x * g.wt y * third
    (count n (product g x y 1) x y c r)
    (count n (product g x y 2) x y c r)
    (count n (product g x y 3) x y c r)

def diag (n : ℕ) (x : ℤ) : ℤ :=
  g.wt x * g.wt x * third
    (self n (product g x x 1) x)
    (self n (product g x x 2) x)
    (self n (product g x x 3) x)

theorem swap (n : ℕ) (x y c z : ℤ) : entry g n x y c z = entry g n y x c z := by
  have eq (p : ℕ) : count n (product g x y p) x y c z = count n (product g y x p) y x c z := by
    have pt (a b : ℤ) : product g x y p a b = product g y x p b a := by
      simp only [product, mul_comm]
    unfold count
    simp only [pt]
    ring
  unfold entry
  rw [eq 1, eq 2, eq 3, mul_comm (g.wt x)]

theorem nonneg (h : Avoiding 2 b A) :
    0 ≤ ∑ i, ∑ j, if i=j then diag g N (deg A i)
      else entry g N (deg A i) (deg A j) (common A i j) (A i j) := by
  let U := fun i k => g.coord (deg A i) (tag A i k)
  let W := fun i => g.wt (deg A i)
  refine (squares U W).trans_eq ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  next he =>
    subst j
    have d (p : ℕ) : inner U i i p = self N (product g (deg A i) (deg A i) p) (deg A i) :=
      diagonal h i (product g (deg A i) (deg A i) p)
    rw [d,d,d]
    rfl
  next ne =>
    have eq (p : ℕ) : inner U i j p =
        count N (product g (deg A i) (deg A j) p) (deg A i) (deg A j) (common A i j) (A i j) :=
      pair h ne (product g (deg A i) (deg A j) p)
    rw [eq,eq,eq]
    rfl

end LeapsInBounds.Proofs.BookRamseyB3.Cubic
