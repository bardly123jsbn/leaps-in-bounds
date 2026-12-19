module

public import LeapsInBounds.Proofs.BookRamseyB3.Spines29
public import LeapsInBounds.Proofs.BookRamseyB3.Tables29

@[expose] public section

/-! Exclude cycles of length 3 through 8. At length 8 a page cannot
serve two opposite sides, since this would require eight distinct red
neighbours in the pool where it has only six. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {A : Mat} {x y : V}
namespace Tour

theorem no3 (s : Tour A x 3) : False :=
  s.use_w (by decide) 0 (fun _ => False) (by rw [tab3];decide +kernel)

theorem no4 (s : Tour A x 4) : False := s.distinct4 0 (s.period 0).symm

theorem no6 (s : Tour A x 6) : False :=
  s.use_w (by decide) 0 (fun _ => False) (by rw [tab6];decide +kernel)

theorem no7 (s : Tour A x 7) : False := by
  have eq := sum_congr (s₁ := pool A x) rfl fun y hy =>
    s.use_row (by decide) 0 hy (fun r => both 7 3 r = 1 + both 7 1 r)
      (by rw [tab7];decide +kernel)
  rw [s.total_three,sum_add_distrib,sum_const,s.pool_size,s.total_both] at eq
  norm_num at eq

variable (s : Tour A x 8)

def margin (r : Row) : ℤ := 4 + both 8 3 r + both 8 4 r - 2*ones 8 r - both 8 1 r

theorem heavy (hy : y ∈ pool A x) : 3 ≤ ones 8 (s.row 0 y) := by
  have ok (z : V) (hz : z ∈ pool A x) : 0 ≤ margin (s.row 0 z) ∧
      (margin (s.row 0 z) = 0 → 3 ≤ ones 8 (s.row 0 z)) :=
    s.use_row (by decide) 0 hz (fun r => 0 ≤ margin r ∧ (margin r = 0 → 3 ≤ ones 8 r))
      (by rw [tab8];decide +kernel)
  have up : (∑ z ∈ pool A x, margin (s.row 0 z)) ≤ 0 := by
    unfold margin
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
      s.total_both,s.total_ones,s.total_three,sum_const,s.pool_size]
    have := s.total_four
    norm_num at *
    omega
  exact (ok y hy).2 (le_antisymm ((single_le_sum (f := fun z => margin (s.row 0 z))
    (fun z hz => (ok z hz).1) hy).trans up) (ok y hy).1)

def contact (r : Row) (b : ℤ) (k : ℕ) : Prop :=
  (b = 0 → gap3 r k = 0 ∧ gap3 r (k+1) = 0) ∧
  (b = 1 → ¬ (r (k+1) = 1 ∧ r (k+2) = 1)) ∧
  (b = 1 → r k = 1 → r (k+1) = 0 ∧ r (k+2) = 0) ∧
  (b = 1 → r (k+3) = 1 → r (k+1) = 0 ∧ r (k+2) = 0)

instance (r : Row) (b : ℤ) (k : ℕ) : Decidable (contact r b k) := by
  unfold contact
  infer_instance

theorem contact_ok (k : ℕ) (hy : y ∈ pool A x) :
    contact (s.row 0 y) (A (s.w (k+1)) y) k := by
  simp only [contact,gap3,row,zero_add]
  refine ⟨?_,?_,fun a b => s.block_left k hy a b,fun a b => s.block_right (k+1) hy a b⟩
  · intro a
    constructor
    · apply ite_eq_right
      rintro ⟨b,c,d⟩
      have := (s.trail k hy b c d).2.1
      omega
    apply ite_eq_right
    rintro ⟨b,c,d⟩
    have := (s.trail (k+1) hy b c d).1
    omega
  rintro a ⟨b,c⟩
  have e := s.single (k+1) hy b c
  exact red_ne s.h a e.symm

def charge (r : Row) (b : ℤ) (k : ℕ) :=
  gap3 r k + gap3 r (k+1) + b*r (k+1) + b*r (k+2)

theorem charged (k : ℕ) : (∑ z ∈ pool A x, charge (s.row 0 z) (A (s.w (k+1)) z) k) = 4 := by
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,s.per_gap,s.per_gap]
  simp only [row,zero_add]
  rw [s.left_one (k+1),s.right_one (k+1)]
  decide

theorem different : s.w 1 ≠ s.w 5 := by
  intro e
  have check : ∀ m ∈ legal 8, ∀ b ∈ ([0,1] : List ℤ),
      3 ≤ ones 8 (bit 8 m) → contact (bit 8 m) b 0 → contact (bit 8 m) b 4 →
      charge (bit 8 m) b 0 + charge (bit 8 m) b 4 ≤ b := by
    rw [tab8]
    decide +kernel
  have point (y : V) (hy : y ∈ pool A x) :
      charge (s.row 0 y) (A (s.w 1) y) 0 + charge (s.row 0 y) (A (s.w 5) y) 4 ≤
      A (s.w 1) y := by
    have l := s.contact_ok 0 hy
    have r := s.contact_ok 4 hy
    have b : A (s.w 1) y ∈ ([0,1] : List ℤ) := by simpa using s.h.binary (s.w 1) y
    change contact (s.row 0 y) (A (s.w 5) y) 4 at r
    rw [← e] at r ⊢
    obtain ⟨k,hk,ek⟩ := s.row_valid (by decide) 0 hy
    have h := check k hk _ b
    rw [← ek] at h
    exact h (s.heavy hy) l r
  have t := sum_le_sum point
  rw [sum_add_distrib,s.charged 0,s.charged 4,s.six] at t
  norm_num at t

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At29
