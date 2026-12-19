module

public import LeapsInBounds.Proofs.BookRamseyB3.Columns31
public import LeapsInBounds.Proofs.BookRamseyB3.Tables31

@[expose] public section

/-! A length-eleven walk. First rule out a page serving two different
sides. Each remaining row then has at most four ones plus its number
of adjacent pairs of ones. This accounts for only 87 of the 88 ones. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

def bad11 (r : Row) (i : ℕ) : Prop :=
  r i = 0 ∧ r (i+1) = 0 ∧ r (i+4) = 1 ∧ r (i+6) = 1 ∧ r (i+8) = 1

instance (r : Row) (i : ℕ) : Decidable (bad11 r i) := by unfold bad11;infer_instance

namespace Tour
variable {A : Mat} {x y : V} (s : Tour A x 11)

theorem separate (k : ℕ) : ¬ (A (s.v (k+4)) (s.w k) = 1 ∧ A (s.v (k+5)) (s.w k) = 1) := by
  rintro ⟨a,b⟩
  have samePage := s.single (k+4) (s.wp k) a b
  have t := s.use_w (by decide) k (fun r => r 4 = 1 → r 5 = 1 →
    r 6 = 0 ∧ r 7 = 0 ∧ r 9 = 0 ∧ r 10 = 0) (by rw [tab11];decide +kernel) a b
  obtain ⟨h6,h7,h9,h10⟩ := t
  have w6 := (s.h.symm _ _).trans (s.forced (k+6) (s.wp k) h6 h7)
  have w9 := (s.h.symm _ _).trans (s.forced (k+9) (s.wp k) h9 h10)
  have e : s.w (k+10+1) = s.w k := by
    have e1 := (s.ws (k+11)).xp
    have e2 := (s.ws (k+11)).ip
    rw [s.period] at e1
    rw [show k+11+1=k+1+11 by omega,s.period] at e2
    exact s.single k (s.wp (k+11)) e1 e2
  have left : A (s.v (k+10)) (s.w (k+6)) = 1 →
      A (s.v k) (s.w (k+6)) = 0 ∧ A (s.v (k+1)) (s.w (k+6)) = 0 := by
    intro r
    have z := s.block_left (k+10) (s.wp (k+6)) (by rw [e];exact w6) r
    rw [show k+10+1=k+11 by omega,show k+10+2=k+1+11 by omega,s.period,s.period] at z
    exact z
  have right : A (s.v (k+6)) (s.w (k+9)) = 1 →
      A (s.v (k+4)) (s.w (k+9)) = 0 ∧ A (s.v (k+5)) (s.w (k+9)) = 0 :=
    s.block_right (k+4) (s.wp (k+9)) (by rw [← samePage];exact w9)
  have q := s.use_row (by decide) k (s.wp (k+6)) (fun r =>
    r 6 = 1 → r 7 = 1 → (r 10 = 1 → r 0 = 0 ∧ r 1 = 0) →
      r 2 = 1 ∧ r 3 = 1 ∧ r 9 = 0) (by rw [tab11];decide +kernel)
      (s.ws (k+6)).xp (s.ws (k+6)).ip left
  have r := s.use_row (by decide) k (s.wp (k+9)) (fun r =>
    r 9 = 1 → r 10 = 1 → (r 6 = 1 → r 4 = 0 ∧ r 5 = 0) →
      r 2 = 1 ∧ r 3 = 1) (by rw [tab11];decide +kernel)
      (s.ws (k+9)).xp (s.ws (k+9)).ip right
  have eq : s.w (k+6) = s.w (k+9) :=
    (s.single (k+2) (s.wp (k+6)) q.1 q.2.1).trans
      (s.single (k+2) (s.wp (k+9)) r.1 r.2).symm
  have endbit : A (s.v (k+9)) (s.w (k+6)) = 0 := q.2.2
  rw [eq,(s.ws (k+9)).xp] at endbit
  contradiction

theorem pattern (k : ℕ) :
    A (s.v (k+4)) (s.w k) = 1 ∧ A (s.v (k+6)) (s.w k) = 1 ∧
      A (s.v (k+8)) (s.w k) = 1 := by
  have sep : ¬ (A (s.v (k+7)) (s.w k) = 1 ∧ A (s.v (k+8)) (s.w k) = 1) := by
    rintro ⟨a,b⟩
    have e := s.single (k+7) (s.wp k) a b
    apply s.separate (k+7)
    rw [← e,show k+7+4=k+11 by omega,show k+7+5=k+1+11 by omega,s.period,s.period]
    exact ⟨(s.ws k).xp,(s.ws k).ip⟩
  exact s.use_w (by decide) k (fun r =>
    ¬ (r 4 = 1 ∧ r 5 = 1) → ¬ (r 7 = 1 ∧ r 8 = 1) →
      r 4 = 1 ∧ r 6 = 1 ∧ r 8 = 1) (by rw [tab11];decide +kernel) (s.separate k) sep

theorem avoid11 (hy : y ∈ pool A x) (i : ℕ) : ¬ bad11 (s.row 0 y) i := by
  simp only [bad11,row,zero_add]
  rintro ⟨a,b,c,d,e⟩
  have wi := s.forced i hy a b
  obtain ⟨p,q,r⟩ := s.pattern i
  have either := two_only s.h wi ((s.h.symm _ _).trans p) ((s.h.symm _ _).trans c)
    ((s.h.symm _ _).trans q) ((s.h.symm _ _).trans d) (s.apart (i+4))
    ((s.h.symm _ _).trans r) ((s.h.symm _ _).trans e)
  exact either.elim (s.distinct4 (i+4)).symm (s.apart (i+6)).symm

include s in
theorem no11 : False := by
  have le (y : V) (hy : y ∈ pool A x) :
      ones 11 (s.row 0 y) ≤ 4 + both 11 1 (s.row 0 y) := by
    exact s.use_row (by decide) 0 hy (fun r =>
      (∀ i ∈ List.range 11, ¬ bad11 r i) → ones 11 r ≤ 4 + both 11 1 r)
      (by rw [tab11];decide +kernel) (fun i _ => s.avoid11 hy i)
  have t := sum_le_sum le
  rw [s.total_ones,sum_add_distrib,s.total_both,sum_const,s.pool_size] at t
  norm_num at t

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At31
