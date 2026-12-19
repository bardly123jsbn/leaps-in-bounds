module

public import LeapsInBounds.Proofs.BookRamseyB3.Short29

@[expose] public section

/-! All pages of an eight-cycle have the same orientation. The forced
edges at the eight occurrences of 000 then give a third red page. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29.Tour
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
variable {A : Mat} {x : V} (s : Tour A x 8)

def offset (k : ℕ) : Tour A x 8 where
  h := s.h
  v := fun i => s.v (k+i)
  face i := by rw [← Nat.add_assoc];exact s.face _
  apart i := by rw [← Nat.add_assoc];exact s.apart _
  period i := by rw [← Nat.add_assoc];exact s.period _
  inj i hi j hj e := by
    have per (m : ℕ) : s.v (m%8) = s.v m := by simpa using s.periodic (by decide) 0 m
    have a := s.inj ((k+i)%8) (by omega) ((k+j)%8) (by omega)
      (by rw [per,per];exact e)
    omega

theorem sep (k : ℕ) : s.w k ≠ s.w (k+4) := by
  let u := s.offset (k+7)
  have eq (j : ℕ) : u.w j = s.w (k+7+j) := s.single _ (u.wp j) (u.ws j).xp
    (by rw [Nat.add_assoc k];simpa [u,offset,add_assoc] using (u.ws j).ip)
  have t := u.different
  rw [eq 1,eq 5,show k+7+5=k+4+8 by omega,s.wpers,s.wpers] at t
  exact t

def front (k : ℕ) : Prop := A (s.v (k+4)) (s.w k) = 0

theorem shapes (k : ℕ) :
    (s.front k → A (s.v (k+2)) (s.w k) = 0 ∧ A (s.v (k+3)) (s.w k) = 0 ∧
      A (s.v (k+4)) (s.w k) = 0 ∧ A (s.v (k+5)) (s.w k) = 1) ∧
    (¬ s.front k → A (s.v (k+5)) (s.w k) = 0 ∧ A (s.v (k+6)) (s.w k) = 0 ∧
      A (s.v (k+7)) (s.w k) = 0 ∧ A (s.v (k+4)) (s.w k) = 1) := by
  have t := s.use_w (by decide) k (fun r =>
    ¬ (r 4 = 1 ∧ r 5 = 1) →
    (r 4 = 0 → r 2 = 0 ∧ r 3 = 0 ∧ r 4 = 0 ∧ r 5 = 1) ∧
    (¬ r 4 = 0 → r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0 ∧ r 4 = 1)) (by rw [tab8];decide +kernel)
  exact t fun e => s.sep k (s.single (k+4) (s.wp k) e.1 e.2)

theorem step (k : ℕ) (a : s.front k) : s.front (k+5) := by
  by_contra b
  obtain ⟨o,p,q,_⟩ := (s.shapes k).1 a
  obtain ⟨r,t,u,_⟩ := (s.shapes (k+5)).2 b
  rw [show k+5+5=k+2+8 by omega,s.period] at r
  rw [show k+5+6=k+3+8 by omega,s.period] at t
  rw [show k+5+7=k+4+8 by omega,s.period] at u
  have f := s.face (k+3)
  have one := (f.pair s.h (s.across (k+2)) (s.after (k+3))).one
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have eq (y : V) (hy : y ∈ pool A x) (l : A (s.v (k+2)) y = 0)
      (c : A (s.v (k+3)) y = 0) (d : A (s.v (k+4)) y = 0) : y = z := by
    apply mem_singleton.mp
    rw [← hz]
    exact mem_filter.mpr ⟨f.inside s.h (mem_pool.mp hy).2 c d,l⟩
  have same := (eq _ (s.wp k) o p q).trans (eq _ (s.wp (k+5)) r t u).symm
  have v := (s.ws k).xp
  rw [same] at v
  have e := s.use_w (by decide) (k+5) (fun r => r 3 = 0) (by rw [tab8];decide +kernel)
  change A (s.v (k+5+3)) (s.w (k+5)) = 0 at e
  rw [s.period] at e
  omega

theorem touch (k : ℕ) (a : s.front k) :
    A (s.w k) (s.w (k+2)) = 1 ∧ A (s.w k) (s.w (k+3)) = 1 := by
  obtain ⟨u,v,w,_⟩ := (s.shapes k).1 a
  obtain ⟨p,q,_⟩ := s.trail (k+2) (s.wp k) u v w
  exact ⟨(s.h.symm _ _).trans p,(s.h.symm _ _).trans q⟩

theorem behind (k : ℕ) (a : ¬ s.front k) :
    A (s.w k) (s.w (k+5)) = 1 ∧ A (s.w k) (s.w (k+6)) = 1 := by
  obtain ⟨u,v,w,_⟩ := (s.shapes k).2 a
  obtain ⟨p,q,_⟩ := s.trail (k+5) (s.wp k) u v w
  exact ⟨(s.h.symm _ _).trans p,(s.h.symm _ _).trans q⟩

theorem wn (k : ℕ) : s.w k ≠ s.w (k+1) := by
  intro he
  have h := s.triple k (s.wp k) (s.ws k).xp (s.ws k).ip
  rw [he,(s.ws (k+1)).ip] at h
  contradiction

theorem no_front (k : ℕ) : ¬ s.front k := by
  intro a
  have c5 := s.step k a
  have c2 := s.step _ c5
  have c7 := s.step _ c2
  have c4 := s.step _ c7
  have c1 := s.step _ c4
  have c6 := s.step _ c1
  have c3 := s.step _ c6
  have pm (d : ℕ) (u : s.front (d+8)) : s.front d := by
    unfold front at *
    rw [show d+8+4=d+4+8 by omega,s.period,s.wpers] at u
    exact u
  have b : s.front (k+3) := pm _ (pm _ (pm _ (pm _ c3)))
  have c : s.front (k+6) := pm _ (pm _ (pm _ c6))
  have v := ((s.shapes (k+3)).1 b).2.2.2
  rw [s.period] at v
  have t := (s.touch (k+5) c5).2
  have u := (s.touch (k+6) c).1
  rw [s.wpers] at t u
  have diff : s.v k ≠ s.w (k+5) := (s.wp_ne _ _).symm
  have either := two_only s.h (s.touch k a).2
    ((s.h.symm _ _).trans (s.ws k).xp) ((s.h.symm _ _).trans v)
    ((s.h.symm _ _).trans t) (s.touch (k+3) b).1 diff
    ((s.h.symm _ _).trans u) (s.touch (k+3) b).2
  exact either.elim (s.wp_ne _ _) (s.wn (k+5) ∘ Eq.symm)

include s in
theorem no8 : False := by
  have f (k : ℕ) := s.behind k (s.no_front k)
  have a := ((s.shapes 5).2 (s.no_front 5)).2.2.2
  rw [show 5+4=1+8 by decide,s.period] at a
  have t := (f 2).2
  have u := (f 3).1
  have q := (f 5).1
  have r := (f 5).2
  rw [show 2+6=0+8 by decide,s.wpers] at t
  rw [show 3+5=0+8 by decide,s.wpers] at u
  rw [show 5+5=2+8 by decide,s.wpers] at q
  rw [show 5+6=3+8 by decide,s.wpers] at r
  have diff : s.v 1 ≠ s.w 2 := (s.wp_ne _ _).symm
  have either := two_only s.h (f 0).1
    ((s.h.symm _ _).trans (s.ws 0).ip) ((s.h.symm _ _).trans a)
    ((s.h.symm _ _).trans t) q diff ((s.h.symm _ _).trans u) r
  exact either.elim (s.wp_ne _ _) (s.wn 2 ∘ Eq.symm)

end LeapsInBounds.Proofs.BookRamseyB3.At29.Tour
