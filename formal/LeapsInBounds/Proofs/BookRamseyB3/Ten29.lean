module

public import LeapsInBounds.Proofs.BookRamseyB3.Transfer29

@[expose] public section

/-! Summing the integer certificate forces at least four units of
positive weight although all payments can total at most zero. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29.Tour
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyB3.At29.Ten
open Finset
set_option maxHeartbeats 3000000

variable {A : Mat} {x y : V} (s : Tour A x 10)

theorem forced_fee (k : ℕ) (hy : y ∈ pool A x) (a : 0 < fee (s.row k y)) : A (s.w k) y = 1 := by
  have e := s.use_row (by decide) k hy
    (fun r => 0 < fee r → gap3 r 9 = 1 ∨ gap3 r 0 = 1)
    (fun _ hk => (checked_rows _ hk).2) a
  have test (j : ℕ) : gap3 (s.row k y) j = 1 ↔
      A (s.v (k+j)) y = 0 ∧ A (s.v (k+j+1)) y = 0 ∧ A (s.v (k+j+2)) y = 0 := by
    unfold gap3
    split <;> simp_all only [row,← add_assoc] <;> tauto
  rw [test,test] at e
  rcases e with ⟨u,v,w⟩ | ⟨u,v,w⟩
  · have r := (s.trail (k+9) hy u v w).2.1
    rw [s.wpers] at r
    exact r
  exact (s.trail k hy u v w).1

theorem fee_bound (k : ℕ) (hy : y ∈ pool A x) :
    fee (s.row k y) + A (s.w k) y * move (s.atPage k) (s.row k y) ≤
      A (s.w k) y * line (s.atPage k) (s.row k y) := by
  rcases s.h.binary (s.w k) y with a | a
  · have le : fee (s.row k y) ≤ 0 := le_of_not_gt fun pos => by
      have := s.forced_fee k hy pos
      omega
    simpa [a] using le
  rw [a,one_mul,one_mul]
  have d : condition (s.atPage k) (s.row k y) := s.connected k hy a
  have r := s.use_w (by decide) k (fun u => ∀ l ∈ legal 10,
    condition u (bit 10 l) → fee (bit 10 l) + move u (bit 10 l) ≤ line u (bit 10 l))
    (fun _ h => checked_pairs _ h)
  obtain ⟨l,hl,e⟩ := s.row_valid (by decide) k hy
  rw [e] at d ⊢
  exact r _ hl d

theorem line_bound (k : ℕ) :
    (∑ y ∈ pool A x, A (s.w k) y * line (s.atPage k) (s.row k y)) ≤ credit (s.atPage k) := by
  let r := s.atPage k
  have tab : (6 * flat r + ∑ j ∈ range 10, cf r j * limit r j = credit r) ∧
      (∀ j ∈ List.range 10, 0 ≤ cf r j ∨ (j=0 ∨ j=1 ∨ j=2 ∨ j=9)) :=
    s.use_w (by decide) k (fun r => (6*flat r + ∑ j ∈ range 10, cf r j * limit r j =
      credit r) ∧ (∀ j ∈ List.range 10, 0 ≤ cf r j ∨ (j=0 ∨ j=1 ∨ j=2 ∨ j=9)))
      (fun _ h => checked_columns _ h)
  have le (j : ℕ) (hj : j ∈ range 10) :
      (∑ y ∈ pool A x, A (s.w k) y * (cf r j * s.row k y j)) ≤ cf r j * limit r j := by
    simp only [mul_left_comm (A (s.w k) _) (cf r j),← mul_sum]
    have t := s.col_bound k j (mem_range.mp hj)
    rcases tab.2 j (List.mem_range.mpr (mem_range.mp hj)) with h | h
    · exact mul_le_mul_of_nonneg_left t.1 h
    rw [t.2 h]
    exact le_rfl
  change (∑ y ∈ pool A x, A (s.w k) y * line r (s.row k y)) ≤ credit r
  simp only [line,mul_add,mul_sum,sum_add_distrib]
  rw [← sum_mul,s.six,sum_comm,← tab.1]
  exact add_le_add le_rfl (sum_le_sum le)

theorem credit_term (k : ℕ) :
    (∑ y ∈ pool A x, s.row 0 y k * s.row 0 y (k+1) * credit (turn (s.row 0 y) k)) =
      credit (s.atPage k) := by
  simp only [s.row_turn,zero_add]
  simpa only [row,zero_add,atPage] using s.extract k (fun y => credit (s.row k y))

include s in
theorem no10 : False := by
  have lo := sum_le_sum (s := pool A x) fun y hy => s.use_row (by decide) 0 hy
    (fun r => -2 + 7*both 10 1 r - both 10 3 r ≤ total r) (fun _ h => (checked_rows _ h).1)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,s.total_both,s.total_three,
    sum_const,s.pool_size] at lo
  unfold total at lo
  rw [sum_comm] at lo
  have same (k : ℕ) : (∑ y ∈ pool A x, (fee (turn (s.row 0 y) k) -
      s.row 0 y k * s.row 0 y (k+1) * credit (turn (s.row 0 y) k))) =
      (∑ y ∈ pool A x, fee (s.row k y)) - credit (s.atPage k) := by
    rw [sum_sub_distrib,s.credit_term]
    simp only [s.row_turn,zero_add]
  simp only [same] at lo
  rw [sum_sub_distrib] at lo
  have up := sum_le_sum (s := range 10) fun k _ =>
    (sum_le_sum fun _ hy => s.fee_bound k hy).trans (s.line_bound k)
  simp only [sum_add_distrib] at up
  rw [s.move_sum] at up
  norm_num at lo up
  exact (by decide : ¬ (4:ℤ) ≤ 0) (le_trans lo (sub_nonpos.mpr up))

end LeapsInBounds.Proofs.BookRamseyB3.At29.Tour
