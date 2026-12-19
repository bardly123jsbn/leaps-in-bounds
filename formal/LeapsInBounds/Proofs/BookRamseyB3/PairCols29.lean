module

public import LeapsInBounds.Proofs.BookRamseyB3.Rim29

@[expose] public section

/-! Common-neighbour counts between cycle vertices and an opposite page. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

def limit (r : Row) (j : ℕ) : ℤ := (4 - 2*r j) - r (j+9) - r (j+1)

namespace Tour
variable {A : Mat} {x : V} (s : Tour A x 10)

theorem split_common (k i : ℕ) :
    common A (s.v (i+1)) (s.w k) =
      (∑ y ∈ pool A x, A (s.w k) y * A (s.v (i+1)) y) +
        A (s.v i) (s.w k) + A (s.v (i+2)) (s.w k) := by
  let p := fun z => A (s.w k) z * A (s.v (i+1)) z
  have pair := pair_set s.h (s.start (i+1)) (s.start i) ((s.h.symm _ _).trans (s.next i))
    (s.start (i+2)) (s.next (i+1)) (s.apart i)
  have point (z : V) : p z = (if z ∈ pool A x then p z else 0) +
      (if z ∈ redCommon A x (s.v (i+1)) then A z (s.w k) else 0) := by
    by_cases e : z = x
    · subst z
      have u := (s.h.symm (s.w k) x).trans (mem_pool.mp (s.wp k)).2
      simp [p,u,s.h.loopless]
    rcases s.h.binary x z with a | a <;>
      rcases s.h.binary (s.v (i+1)) z with b | b <;>
      simp [p,a,b,Ne.symm e,s.h.symm z (s.w k)]
  rw [Diamond.comm s.h,Diamond.cross s.h]
  change (∑ z, p z) = _
  rw [sum_congr rfl (fun z _ => point z),sum_add_distrib,← sum_filter,
    ← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,pair,
    sum_pair (s.apart i),← add_assoc]

theorem known (k j : ℕ) (hj : j < 10) :
    let c := common A (s.v (k+j)) (s.w k)
    let m : ℤ := 4-2*s.row k (s.w k) j
    c ≤ m ∧ (j=0 ∨ j=1 ∨ j=2 ∨ j=9 → c = m) := by
  dsimp only [row]
  have ne := (s.wp_ne k (k+j)).symm
  constructor
  · rcases s.h.binary (s.v (k+j)) (s.w k) with e | e
    · have := cap s.h (s.val _) (s.wdeg _) ne
      omega
    have := s.h.red_cap _ _ e
    omega
  have f := (s.face k).rot s.h
  rintro (rfl|rfl|rfl|rfl)
  · rw [Nat.add_zero,(s.ws k).xp,(s.wface k).cy]
    decide
  · rw [(s.ws k).ip,(s.wface k).cz]
    decide
  · have g := f.rot s.h
    have u : Other A (s.v (k+1)) x (s.v k) (s.v (k+2)) :=
      ⟨s.next (k+1),s.start (k+2),s.apart k⟩
    have v : Other A (s.v (k+1)) (s.v k) x (s.w k) :=
      ⟨(s.ws k).ip,(s.ws k).xp,(s.ws k).ne⟩
    have r := g.pair s.h u v
    rw [r.size,r.blue]
    decide
  have v : Other A (s.v k) x (s.v (k+1)) (s.v (k+9)) := by
    have z := s.across (k+9)
    rw [show k+9+1=k+10 by omega,show k+9+2=k+1+10 by omega,s.period,s.period] at z
    exact ⟨z.ip,z.xp,z.ne⟩
  have r := (f.swap s.h).pair s.h v (s.ws k)
  rw [r.size,r.blue]
  decide

theorem col_bound (k j : ℕ) (hj : j < 10) :
    let c := ∑ y ∈ pool A x, A (s.w k) y * s.row k y j
    let m := limit (s.row k (s.w k)) j
    c ≤ m ∧ (j=0 ∨ j=1 ∨ j=2 ∨ j=9 → c = m) := by
  have a := s.split_common k (k+j+9)
  rw [show k+j+9+1=k+j+10 by omega,show k+j+9+2=k+j+1+10 by omega,s.period,s.period] at a
  have t := s.known k j hj
  dsimp only [row,limit] at t ⊢
  rw [← Nat.add_assoc,← Nat.add_assoc]
  rw [a] at t
  constructor
  · omega
  intro e
  have := t.2 e
  omega

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At29
