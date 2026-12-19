module

public import LeapsInBounds.Proofs.BookRamseyB3.EdgeBounds

@[expose] public section

/-!
Edges in no red triangle form a graph with no four-cycle if N > 2s+2.
Consequently the number of oriented two-step paths from a non-isolated vertex
in this graph is at most N-1, and is zero at an isolated vertex.
-/

open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
namespace LeapsInBounds.Proofs.BookRamseyB3.Bare

variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

def bare (A : Fin N → Fin N → ℤ) (i : Fin N) : Finset (Fin N) :=
  (redNeighbors A i).filter fun j => common A i j = 0

def count (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ := (bare A i).card

@[simp] theorem mem {i j : Fin N} :
    j ∈ bare A i ↔ A i j = 1 ∧ common A i j = 0 := by simp [bare]

theorem flip (h : Avoiding 2 b A) {i j : Fin N} (e : j ∈ bare A i) : i ∈ bare A j := by
  rw [mem] at e ⊢
  rw [h.symm j i, ← card_redCommon h, redCommon, inter_comm]
  exact ⟨e.1, (card_redCommon h i j).trans e.2⟩

theorem disjoint (h : Avoiding 2 b A) {i j : Fin N} (e : j ∈ bare A i) :
    Disjoint (redNeighbors A i) (redNeighbors A j) := by
  exact disjoint_left.mpr fun k hi hj => by
    have hz := (mem.mp e).2
    rw [← card_redCommon h] at hz
    have hp := card_pos.mpr (show (redCommon A i j).Nonempty from ⟨k,mem_inter.mpr ⟨hi,hj⟩⟩)
    omega

theorem large (h : Avoiding 2 b A) {i j k : Fin N} (x : j ∈ bare A i)
    (y : k ∈ bare A i) (ne : j ≠ k) :
    (N:ℤ) - 2 - b ≤ ((redNeighbors A j ∪ redNeighbors A k).card : ℤ) := by
  have z : A j k = 0 := (h.binary j k).resolve_right fun e =>
    disjoint_left.mp (disjoint h x) (mem_redNeighbors.mpr (mem.mp y).1) (mem_redNeighbors.mpr e)
  have hh := blue_pair_red_common 2 b j k ne z
  have hd := deficit_nonnegative h j k
  have ha := card_union_add_card_inter (redNeighbors A j) (redNeighbors A k)
  rw [← card_redCommon h, ← card_redNeighbors h, ← card_redNeighbors h] at hh
  unfold redCommon at hh
  omega

theorem unique (h : Avoiding 2 b A) (hn : 2*b + 4 < (N:ℤ))
    {i j k l : Fin N} (x : j ∈ bare A i) (y : k ∈ bare A i)
    (p : l ∈ bare A j) (q : l ∈ bare A k) (ne : i ≠ l) : j = k := by
  by_contra jk
  have h1 := large h x y jk
  have h2 := large h (flip h x) p ne
  have hd : Disjoint (redNeighbors A i ∪ redNeighbors A l)
      (redNeighbors A j ∪ redNeighbors A k) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨disjoint h x, disjoint h y⟩, ⟨disjoint h (flip h p), disjoint h (flip h q)⟩⟩
  have tot := card_le_univ ((redNeighbors A i ∪ redNeighbors A l) ∪
      (redNeighbors A j ∪ redNeighbors A k))
  rw [card_union_of_disjoint hd, Fintype.card_fin] at tot
  omega

def allowance (N : ℕ) (a : ℤ) : ℤ := if a = 0 then 0 else (N:ℤ) - 1

theorem paths (h : Avoiding 2 b A) (hn : 2*b + 4 < (N:ℤ)) (i : Fin N) :
    (∑ j ∈ bare A i, (count A j - 1)) ≤ allowance N (count A i) := by
  by_cases he : bare A i = ∅
  · simp [allowance, count, he]
  let T (j : Fin N) := (bare A j).erase i
  have hdis : (bare A i : Set (Fin N)).PairwiseDisjoint T := by
    intro j hj k hk jk
    refine disjoint_left.mpr ?_
    intro l hl kl
    exact jk (unique h hn hj hk (mem_erase.mp hl).2 (mem_erase.mp kl).2
      (Ne.symm (mem_erase.mp hl).1))
  have hsub : (bare A i).biUnion T ⊆ univ.erase i := by
    intro l hl
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hl
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ _⟩
  have hd := card_le_card hsub
  rw [card_biUnion hdis, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hd
  have eq : (∑ j ∈ bare A i, (count A j - 1)) = ((∑ j ∈ bare A i, (T j).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have hh := flip h hj
    have hh' := card_pos.mpr (show (bare A j).Nonempty from ⟨i,hh⟩)
    unfold count T
    rw [card_erase_of_mem hh]
    omega
  have hi : count A i ≠ 0 := by simp [count,he]
  rw [eq, allowance, ite_eq_right hi]
  have := i.isLt
  omega

theorem symmetry (h : Avoiding 2 b A) (i j : Fin N) :
    ind (bare A i) j = ind (bare A j) i := by
  have e : j ∈ bare A i ↔ i ∈ bare A j := ⟨flip h,flip h⟩
  unfold ind
  simp only [e]

theorem total_paths (h : Avoiding 2 b A) (hn : 2*b + 4 < (N:ℤ)) :
    (∑ i, count A i * (count A i - 1)) ≤ ∑ i, allowance N (count A i) := by
  have double : (∑ i, ∑ j ∈ bare A i, (count A j - 1)) =
      ∑ i, ∑ j, ind (bare A i) j * (count A j - 1) := by
    simp only [ind, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have ht := sum_le_sum (s := univ) fun i _ => paths h hn i
  rw [double, sum_comm] at ht
  refine le_trans (le_of_eq ?_) ht
  apply sum_congr rfl
  intro i _
  simp_rw [fun j => symmetry h j i]
  rw [← sum_mul, sum_ind]
  rfl

end LeapsInBounds.Proofs.BookRamseyB3.Bare
