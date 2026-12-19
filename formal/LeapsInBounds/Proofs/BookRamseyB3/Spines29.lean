module

public import LeapsInBounds.Proofs.BookRamseyB3.Columns29

@[expose] public section

/-! Pages for a red edge of the cycle and the two extensions at its ends.
There is one 000 word at any given position since each opposite page
misses exactly one vertex that is blue to the entire face. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

variable {A : Mat} {x i j p y : V}

theorem Face.extension (f : Face A x i j) (h : Avoiding 2 11 A)
    (o : Other A i j x p) (hy : y ∈ pool A x) (py : A p y = 1) (iy : A i y = 1) :
    common A x y = 4 ∧ (∀ z, A x z = 1 → A p z = 1 → A y z = 1 → z = i) := by
  have g := (f.rot h).rotate_other h o
  have left : Other A i j p x :=
    ⟨(h.symm i x).trans f.xi,(h.symm j x).trans f.xj,o.ne.symm⟩
  have right : Other A i p j y := ⟨iy,py,fun e => by
    have a := (mem_pool.mp hy).2
    rw [← e,f.xj] at a
    contradiction⟩
  have d := g.pair h left right
  refine ⟨d.size,?_⟩
  intro z a b c
  by_contra ne
  have := (d.seen z (Ne.symm ne) a c).2.2
  omega

theorem Face.single_out (f : Face A x i j) (h : Avoiding 2 11 A) (o : Other A i j x p) :
    (∑ y ∈ pool A x, A p y * A i y) = 1 := by
  have g := (f.rot h).rotate_other h o
  obtain ⟨z,a⟩ := (g.swap h).other h
  have left : Other A i j p x :=
    ⟨(h.symm i x).trans f.xi,(h.symm j x).trans f.xj,o.ne.symm⟩
  have b := (g.pair h left a).blue
  have mz : z ∈ pool A x := mem_pool.mpr ⟨fun e => by
    have v := a.xp
    rw [← e,h.symm,f.xi] at v
    have t := a.ip
    rw [← e,h.symm] at t
    exact f.plain p t o.xp o.ip,b⟩
  have point (y : V) (hy : y ∈ pool A x) :
      A p y * A i y = if y = z then 1 else 0 := by
    by_cases e : y = z
    · subst y
      simp [a.xp,a.ip]
    rw [ite_eq_right e]
    rcases h.binary p y with u | u
    · simp [u]
    rcases h.binary i y with v | v
    · simp [v]
    have jy := (two_only h o.xp f.ij ((h.symm p j).trans o.ip) a.xp a.ip a.ne v u).resolve_right e
    have t := (mem_pool.mp hy).2
    rw [jy,f.xj] at t
    contradiction
  rw [sum_congr rfl point,sum_ite_eq',ite_eq_left mz]

def gap3 (r : Row) (k : ℕ) : ℤ := if r k = 0 ∧ r (k+1) = 0 ∧ r (k+2) = 0 then 1 else 0

namespace Tour
variable {n : ℕ} (s : Tour A x n)

theorem left_one (k : ℕ) :
    (∑ y ∈ pool A x, A (s.w k) y * A (s.v k) y) = 1 :=
  (s.face k).single_out s.h (s.ws k)

theorem right_one (k : ℕ) :
    (∑ y ∈ pool A x, A (s.w k) y * A (s.v (k+1)) y) = 1 :=
  ((s.face k).swap s.h).single_out s.h ⟨(s.ws k).ip,(s.ws k).xp,(s.ws k).ne⟩

theorem per_gap (k : ℕ) :
    (∑ y ∈ pool A x, gap3 (s.row 0 y) k) = 1 := by
  have f := s.face (k+1)
  have d := f.pair s.h (s.across k) (s.after (k+1))
  let T := Face.misses A x (s.v (k+1)) (s.v (k+2)) (s.v k)
  have cut : (pool A x).filter (fun y =>
      s.row 0 y k = 0 ∧ s.row 0 y (k+1) = 0 ∧ s.row 0 y (k+2) = 0) = T := by
    ext z
    simp only [T,Face.misses,mem_filter,row,zero_add]
    constructor
    · rintro ⟨a,b,c,e⟩
      exact ⟨f.inside s.h (mem_pool.mp a).2 c e,b⟩
    rintro ⟨a,b⟩
    obtain ⟨ne,t,u,v⟩ := Face.mem a
    exact ⟨mem_pool.mpr ⟨ne,t⟩,b,u,v⟩
  unfold gap3
  rw [← sum_filter,cut,sum_const]
  have e : T.card = 1 := d.one
  rw [e,one_smul]

theorem six (k : ℕ) : (∑ y ∈ pool A x, A (s.w k) y) = 6 := by
  rw [s.outside,s.wdeg,s.wcommon,s.h.symm _ x,(mem_pool.mp (s.wp k)).2]
  decide

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At29
