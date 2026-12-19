module

public import LeapsInBounds.Proofs.BookRamseyB3.Ring29

@[expose] public section

/-! Encode a periodic adjacency row as an integer and check the
three local restrictions at every position by kernel reduction. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

abbrev Row := ℕ → ℤ
def digit (k i : ℕ) : ℤ := if k.testBit i then 1 else 0
def bit (n k i : ℕ) := digit k (i%n)

theorem encode (n : ℕ) (r : Row) (br : ∀ i, r i = 0 ∨ r i = 1) :
    ∃ k < 2^n, ∀ i < n, r i = digit k i := by
  induction n generalizing r with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨k,sk,hk⟩ := ih (fun i => r (i+1)) (fun i => br (i+1))
    rw [pow_succ]
    rcases br 0 with z | o
    · refine ⟨2*k,by omega,?_⟩
      intro i hi
      cases i with
      | zero => simp [digit,z]
      | succ i =>
        simp only [digit,Nat.testBit_succ,show 2*k/2=k by omega]
        exact hk i (by omega)
    refine ⟨2*k+1,by omega,?_⟩
    intro i hi
    cases i with
    | zero => simp [digit,o]
    | succ i =>
      simp only [digit,Nat.testBit_succ,show (2*k+1)/2=k by omega]
      exact hk i (by omega)

def rule (r : Row) (i : ℕ) : Bool :=
  decide (((r i = 1 ∧ r (i+3) = 1) → (r (i+1) = 0 ∧ r (i+2) = 0)) ∧
    (r i = 1 → r (i+1) = 1 → r (i+2) = 0) ∧
    (r i = 0 → r (i+1) = 0 → r (i+2) = 0 → r (i+3) = 1))

def legal (n : ℕ) := (List.range (2^n)).filter fun k =>
  (List.range n).all (rule (bit n k))

namespace Tour
variable {A : Mat} {x y : V} {n : ℕ} (s : Tour A x n)

def row (j : ℕ) (y : V) : Row := fun i => A (s.v (j+i)) y

theorem periodic (hn : 0 < n) (j i : ℕ) : s.v (j+(i%n)) = s.v (j+i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases l : i < n
    · rw [Nat.mod_eq_of_lt l]
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ i),ih (i-n) (by omega),
      ← s.period (j+(i-n)),show j+(i-n)+n=j+i by omega]

theorem row_valid (hn : 0 < n) (j : ℕ) (hy : y ∈ pool A x) :
    ∃ k ∈ legal n, s.row j y = bit n k := by
  obtain ⟨k,hk,ek⟩ := encode n (s.row j y) (fun i => s.h.binary _ _)
  have eq : s.row j y = bit n k := by
    funext i
    rw [bit,← ek (i%n) (Nat.mod_lt i hn)]
    unfold row
    rw [s.periodic hn]
  refine ⟨k,?_,eq⟩
  rw [legal,List.mem_filter,← eq]
  refine ⟨List.mem_range.mpr hk,List.all_eq_true.mpr ?_⟩
  intro i _
  unfold rule
  apply decide_eq_true
  simp only [row,← Nat.add_assoc]
  exact ⟨fun e => s.flank (j+i) hy e.1 e.2,s.triple (j+i) hy,
    fun a b c => (s.trail (j+i) hy a b c).2.2⟩

theorem use_row (hn : 0 < n) (j : ℕ) (hy : y ∈ pool A x) (P : Row → Prop)
    (test : ∀ k ∈ legal n, P (bit n k)) : P (s.row j y) := by
  obtain ⟨k,hk,eq⟩ := s.row_valid hn j hy
  rw [eq]
  exact test k hk

theorem use_w (hn : 0 < n) (j : ℕ) (P : Row → Prop)
    (test : ∀ k ∈ legal n, bit n k 0 = 1 → bit n k 1 = 1 → P (bit n k)) :
    P (s.row j (s.w j)) := by
  have a : s.row j (s.w j) 0 = 1 := (s.ws j).xp
  have b : s.row j (s.w j) 1 = 1 := (s.ws j).ip
  obtain ⟨k,hk,eq⟩ := s.row_valid hn j (s.wp j)
  rw [eq] at a b ⊢
  exact test k hk a b

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At29
