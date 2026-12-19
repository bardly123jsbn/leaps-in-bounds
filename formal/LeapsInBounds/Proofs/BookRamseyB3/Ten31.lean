module

public import LeapsInBounds.Proofs.BookRamseyB3.Columns31
public import LeapsInBounds.Proofs.BookRamseyB3.Tables31

@[expose] public section

/-! In length ten, the word with isolated ones separated by gaps
1,2,1,2 would put three pages on a red edge. All other rows give a
lower bound on the number of pairs at distance four. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

def bad10 (r : Row) (i : ℕ) : Prop :=
  r i = 0 ∧ r (i+1) = 0 ∧ r (i+5) = 0 ∧ r (i+6) = 0 ∧ r (i+4) = 1 ∧ r (i+7) = 1

instance (r : Row) (i : ℕ) : Decidable (bad10 r i) := by unfold bad10;infer_instance

namespace Tour
variable {A : Mat} {x y : V} (s : Tour A x 10)

theorem avoid10 (hy : y ∈ pool A x) (i : ℕ) : ¬ bad10 (s.row 0 y) i := by
  simp only [bad10,row,zero_add]
  rintro ⟨a,b,c,d,e,f⟩
  have wi := s.forced i hy a b
  have wj := s.forced (i+5) hy c d
  have t := s.use_w (by decide) i (fun r =>
    r 4 = 1 ∧ r 7 = 1 ∧ r 5 = 0 ∧ r 6 = 0) (by rw [tab10];decide +kernel)
  obtain ⟨p,q,r,t⟩ := t
  have ij := s.forced (i+5) (s.wp i) r t
  have ne := (s.links (i+4)).2
  have either := two_only s.h wi ((s.h.symm _ _).trans p) ((s.h.symm _ _).trans e)
    ((s.h.symm _ _).trans q) ((s.h.symm _ _).trans f) ne
    ((s.h.symm _ _).trans ij) ((s.h.symm _ _).trans wj)
  exact either.elim (s.wp_ne _ _) (s.wp_ne _ _)

include s in
theorem no10 : False := by
  have le (y : V) (hy : y ∈ pool A x) :
      4 * ones 10 (s.row 0 y) - 15 + both 10 1 (s.row 0 y) ≤ both 10 4 (s.row 0 y) := by
    exact s.use_row (by decide) 0 hy (fun r =>
      (∀ i ∈ List.range 10, ¬ bad10 r i) →
        4 * ones 10 r - 15 + both 10 1 r ≤ both 10 4 r)
      (by rw [tab10];decide +kernel) (fun i _ => s.avoid10 hy i)
  have t := (sum_le_sum le).trans s.total_four
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,s.total_ones,s.total_both,
    sum_const,s.pool_size] at t
  norm_num at t

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At31
