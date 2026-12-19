module

public import LeapsInBounds.Proofs.BookRamseyB3.Columns31
public import LeapsInBounds.Proofs.BookRamseyB3.Tables31

@[expose] public section

/-! On a nine-cycle count the outside rows having a 00 with ones
at offsets 4 and 6. A single occurrence forces the next position.
The column sums instead require exactly six occurrences in total. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

def spot (r : Row) (i : ℕ) : ℤ :=
  if r i = 0 ∧ r (i+1) = 0 ∧ r (i+4) = 1 ∧ r (i+6) = 1 then 1 else 0

namespace Tour
variable {A : Mat} {x y : V} (s : Tour A x 9)

theorem fourth (k : ℕ) :
    ∃ z ∈ pool A x, A (s.v k) z = 1 ∧ A (s.w k) z = 1 := by
  have f := s.wface k
  obtain ⟨z,o⟩ := (f.swap s.h).other s.h
  have v : Other A (s.v k) (s.v (k+1)) (s.w k) x :=
    ⟨(s.h.symm _ _).trans (s.start k),(s.h.symm _ _).trans (s.start (k+1)),(s.ws k).ne.symm⟩
  have ne : x ≠ z := by
    intro e
    have a := o.ip
    rw [← e,s.h.symm,(mem_pool.mp (s.wp k)).2] at a
    contradiction
  exact ⟨z,mem_pool.mpr ⟨ne,(f.pair s.h v o).2.2.1⟩,o.xp,o.ip⟩

theorem step9 (k : ℕ) (hy : y ∈ pool A x) (m : spot (s.row k y) 0 = 1) :
    ∃ z ∈ pool A x, spot (s.row (k+1) z) 0 = 1 := by
  obtain ⟨z,hz,a,b⟩ := s.fourth k
  refine ⟨z,hz,?_⟩
  simp [spot,row] at m
  obtain ⟨m0,m1,m4,m6⟩ := m
  have wy := s.forced k hy m0 m1
  have u := s.use_w (by decide) k (fun r => r 4 = 1 ∧ r 6 = 1) (by rw [tab9];decide +kernel)
  have rule (i : ℕ) (e : A (s.v (k+i)) (s.w k) = 1) (y' : A (s.v (k+i)) y = 1)
      {p : V} (hp : p ∈ pool A x) (p0 : A (s.v k) p = 0) (p1 : A (s.v (k+1)) p = 0)
      (pi : A (s.v (k+i)) p = 1) (ne : y ≠ p) : A (s.v (k+i)) z = 0 := by
    refine (s.h.binary _ z).resolve_right fun iz => ?_
    have t := two_only s.h e y' wy pi (s.forced k hp p0 p1) ne iz b
    rcases t with rfl | rfl <;> omega
  have a4 : A (s.v (k+4)) z = 0 := by
    have t := s.use_row (by decide) k (s.wp (k+7)) (fun r =>
      r 7 = 1 → r 8 = 1 → r 0 = 0 ∧ r 1 = 0 ∧ r 4 = 1 ∧ r 6 = 0)
      (by rw [tab9];decide +kernel) (s.ws (k+7)).xp (s.ws (k+7)).ip
    refine rule 4 u.1 m4 (s.wp (k+7)) t.1 t.2.1 t.2.2.1 ?_
    have d : A (s.v (k+6)) (s.w (k+7)) = 0 := t.2.2.2
    intro eq
    rw [← eq,m6] at d
    contradiction
  have a6 : A (s.v (k+6)) z = 0 := by
    have t := s.use_row (by decide) k (s.wp (k+2)) (fun r =>
      r 2 = 1 → r 3 = 1 → r 0 = 0 ∧ r 1 = 0 ∧ r 6 = 1 ∧ r 4 = 0)
      (by rw [tab9];decide +kernel) (s.ws (k+2)).xp (s.ws (k+2)).ip
    refine rule 6 u.2 m6 (s.wp (k+2)) t.1 t.2.1 t.2.2.1 ?_
    have d : A (s.v (k+4)) (s.w (k+2)) = 0 := t.2.2.2
    intro eq
    rw [← eq,m4] at d
    contradiction
  have a2 : A (s.v (k+2)) z = 0 := (s.h.binary _ _).resolve_right fun e => by
    have := (s.block_right k hz b e).1
    omega
  have a8 : A (s.v (k+8)) z = 0 := by
    have eq : s.w (k+8+1) = s.w k := by
      have e1 := (s.ws (k+9)).xp
      have e2 := (s.ws (k+9)).ip
      rw [s.period] at e1
      rw [show k+9+1=k+1+9 by omega,s.period] at e2
      exact s.single k (s.wp (k+9)) e1 e2
    refine (s.h.binary _ _).resolve_right fun t => ?_
    have z1 := (s.block_left (k+8) hz (by rw [eq];exact b) t).1
    rw [show k+8+1=k+9 by omega,s.period] at z1
    omega
  have t := s.use_row (by decide) k hz (fun r =>
    r 0 = 1 → r 2 = 0 → r 4 = 0 → r 6 = 0 → r 8 = 0 → spot r 1 = 1)
    (by rw [tab9];decide +kernel) a a2 a4 a6 a8
  exact t

include s in
theorem no9 : False := by
  have eq := sum_congr (s₁ := pool A x) rfl fun y hy =>
    s.use_row (by decide) 0 hy (fun r =>
      (∑ i ∈ range 9, spot r i) = ones 9 r - 3 - both 9 1 r)
      (by rw [tab9];decide +kernel)
  rw [sum_comm,sum_sub_distrib,sum_sub_distrib,s.total_ones,s.total_both,sum_const,s.pool_size] at eq
  norm_num at eq
  let H (j : ℕ) := ∃ z ∈ pool A x, spot (s.row j z) 0 = 1
  have eqs (j : ℕ) (z : V) : spot (s.row 0 z) j = spot (s.row j z) 0 := by
    simp [spot,row]
  have init : ∃ j, j < 9 ∧ H j := by
    by_contra! none
    have zer (j : ℕ) (hj : j ∈ range 9) : (∑ y ∈ pool A x, spot (s.row 0 y) j) = 0 := by
      apply sum_eq_zero
      intro z hz
      have nh : spot (s.row j z) 0 ≠ 1 := fun e => none j (mem_range.mp hj) ⟨z,hz,e⟩
      rw [eqs]
      unfold spot at *
      split <;> omega
    have := sum_eq_zero zer
    omega
  obtain ⟨j,hj,init⟩ := init
  have prop (k : ℕ) (hk : j ≤ k) : H k := by
    induction k, hk using Nat.le_induction with
    | base => exact init
    | succ k _ ih =>
      obtain ⟨y,hy,mm⟩ := ih
      exact s.step9 k hy mm
  have low (k : ℕ) : 1 ≤ ∑ y ∈ pool A x, spot (s.row 0 y) k := by
    obtain ⟨z,hz,t⟩ := prop (k+9) (by omega)
    have re : s.row (k+9) z = s.row k z := by
      funext i
      unfold row
      rw [show k+9+i=k+i+9 by omega,s.period]
    rw [re,← eqs] at t
    rw [← t]
    exact single_le_sum (f := fun y => spot (s.row 0 y) k)
      (fun y _ => by unfold spot;split <;> decide) hz
  have count := sum_le_sum (s := range 9) fun k _ => low k
  rw [eq,sum_const,card_range] at count
  norm_num at count

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At31
