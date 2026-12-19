module

public import LeapsInBounds.Proofs.BookRamseyB3.Walk29

@[expose] public section

/-! Restrictions on the cyclic zero-one word written by an outside vertex
along a walk. Three zeroes force both adjacent opposite pages. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

variable {A : Mat} {x y u : V} {n : ℕ}

def pool (A : Mat) (x : V) := blueNeighbors A x

@[simp] theorem mem_pool : y ∈ pool A x ↔ x ≠ y ∧ A x y = 0 := mem_blueNeighbors

theorem Face.seen {i j p q : V} (f : Face A x i j) (h : Avoiding 2 11 A)
    (o : Other A x i j p) (v : Other A x j i q)
    (ne : x ≠ u) (pu : A p u = 1) (qu : A q u = 1) :
    A x u = 0 ∧ A i u = 0 ∧ A j u = 0 := by
  exact (f.pair h o v).seen u ne pu qu

namespace Tour
variable (s : Tour A x n)

theorem start (k : ℕ) : A x (s.v k) = 1 := (s.face k).xi
theorem next (k : ℕ) : A (s.v k) (s.v (k+1)) = 1 := (s.face k).ij
theorem val (k : ℕ) : deg A (s.v k) = 10 := (s.face k).di

theorem across (k : ℕ) : Other A x (s.v (k+1)) (s.v (k+2)) (s.v k) :=
  ⟨s.start k,(s.h.symm _ _).trans (s.next k),(s.apart k).symm⟩

theorem after (k : ℕ) : Other A x (s.v (k+1)) (s.v k) (s.v (k+2)) :=
  ⟨s.start (k+2),s.next (k+1),s.apart k⟩

noncomputable def w (k : ℕ) := Classical.choose (((s.face k).rot s.h).other s.h)

theorem ws (k : ℕ) : Other A (s.v k) (s.v (k+1)) x (s.w k) :=
  Classical.choose_spec (((s.face k).rot s.h).other s.h)

theorem wface (k : ℕ) : Face A (s.v k) (s.v (k+1)) (s.w k) :=
  ((s.face k).rot s.h).rotate_other s.h (s.ws k)

theorem wdeg (k : ℕ) : deg A (s.w k) = 10 := (s.wface k).dj

theorem wp (k : ℕ) : s.w k ∈ pool A x :=
  mem_pool.mpr ⟨(s.ws k).ne, (s.h.binary x _).resolve_right
    (fun e => (s.face k).plain _ e (s.ws k).xp (s.ws k).ip)⟩

theorem wp_ne (k l : ℕ) : s.w k ≠ s.v l := by
  intro eq
  have b := (mem_pool.mp (s.wp k)).2
  rw [eq,s.start] at b
  contradiction

theorem single (k : ℕ) (hy : y ∈ pool A x)
    (a : A (s.v k) y = 1) (b : A (s.v (k+1)) y = 1) : y = s.w k :=
  (two_only s.h (s.next k) ((s.h.symm _ _).trans (s.start k))
    ((s.h.symm _ _).trans (s.start (k+1))) (s.ws k).xp (s.ws k).ip
    (s.ws k).ne a b).resolve_left (mem_pool.mp hy).1.symm

theorem wcommon (k : ℕ) : common A x (s.w k) = 4 :=
  ((s.face k).rot s.h).opposite s.h (s.ws k)

theorem wpers (k : ℕ) : s.w (k+n) = s.w k := by
  have a := (s.ws (k+n)).xp
  have b := (s.ws (k+n)).ip
  rw [s.period] at a
  rw [show k+n+1=k+1+n by omega,s.period] at b
  exact s.single k (s.wp _) a b

theorem links (k : ℕ) :
    A (s.v k) (s.v (k+3)) = 0 ∧ s.v k ≠ s.v (k+3) := by
  have left := s.across k
  have right := s.after (k+1)
  have eq := (s.face (k+1)).pair s.h left right
  refine ⟨eq.blue,fun e => ?_⟩
  have a : A (s.v (k+2)) (s.v k) = 1 := e.symm ▸ (s.next (k+2))
  exact (s.face (k+1)).plain (s.v k) left.xp left.ip a

theorem distinct4 (k : ℕ) : s.v k ≠ s.v (k+4) := by
  intro eq
  have t := s.next (k+3)
  change A (s.v (k+3)) (s.v (k+4)) = 1 at t
  rw [← eq,s.h.symm,(s.links k).1] at t
  contradiction

theorem block_right (k : ℕ) (hy : y ∈ pool A x)
    (w : A (s.w k) y = 1) (r : A (s.v (k+2)) y = 1) :
    A (s.v k) y = 0 ∧ A (s.v (k+1)) y = 0 := by
  have f := ((s.face k).rot s.h).rot s.h
  have a : Other A (s.v (k+1)) x (s.v k) (s.v (k+2)) :=
    ⟨s.next (k+1),s.start (k+2),s.apart k⟩
  have b : Other A (s.v (k+1)) (s.v k) x (s.w k) :=
    ⟨(s.ws k).ip,(s.ws k).xp,(s.ws k).ne⟩
  have ne : s.v (k+1) ≠ y := by
    intro eq
    have e := (mem_pool.mp hy).2
    rw [← eq,s.start] at e
    contradiction
  have t := f.seen s.h a b ne r w
  exact ⟨t.2.2,t.1⟩

theorem block_left (k : ℕ) (hy : y ∈ pool A x)
    (w : A (s.w (k+1)) y = 1) (r : A (s.v k) y = 1) :
    A (s.v (k+1)) y = 0 ∧ A (s.v (k+2)) y = 0 := by
  have f := (s.face (k+1)).rot s.h
  have b : Other A (s.v (k+1)) x (s.v (k+2)) (s.v k) :=
    ⟨(s.across k).ip,s.start k,(s.apart k).symm⟩
  have ne : s.v (k+1) ≠ y := by
    intro eq
    have e := (mem_pool.mp hy).2
    rw [← eq,s.start] at e
    contradiction
  have t := f.seen s.h (s.ws (k+1)) b ne w r
  exact ⟨t.1,t.2.1⟩

theorem flank (k : ℕ) (hy : y ∈ pool A x)
    (a : A (s.v k) y = 1) (b : A (s.v (k+3)) y = 1) :
    A (s.v (k+1)) y = 0 ∧ A (s.v (k+2)) y = 0 :=
  ((s.face (k+1)).seen s.h (s.across k) (s.after (k+1)) (mem_pool.mp hy).1 a b).2

theorem trail (k : ℕ) (hy : y ∈ pool A x)
    (a : A (s.v k) y = 0) (b : A (s.v (k+1)) y = 0) (c : A (s.v (k+2)) y = 0) :
    A (s.w k) y = 1 ∧ A (s.w (k+1)) y = 1 ∧ A (s.v (k+3)) y = 1 := by
  have t := (mem_pool.mp hy).2
  have g := ((s.face k).rot s.h).rot s.h
  have h := (s.face (k+1)).rot s.h
  have u : Other A (s.v (k+1)) x (s.v k) (s.v (k+2)) :=
    ⟨s.next (k+1),s.start (k+2),s.apart k⟩
  have v : Other A (s.v (k+1)) (s.v k) x (s.w k) :=
    ⟨(s.ws k).ip,(s.ws k).xp,(s.ws k).ne⟩
  have w : Other A (s.v (k+1)) x (s.v (k+2)) (s.v k) :=
    ⟨(s.across k).ip,s.start k,(s.apart k).symm⟩
  exact ⟨((g.pair s.h u v).cover y (g.inside s.h b t a)).resolve_left (by omega),
    ((h.pair s.h (s.ws (k+1)) w).cover y (h.inside s.h b c t)).resolve_right (by omega),
    (((s.face (k+1)).pair s.h (s.across k) (s.after (k+1))).cover y
      ((s.face (k+1)).inside s.h t b c)).resolve_left (by omega)⟩

theorem triple (k : ℕ) (hy : y ∈ pool A x)
    (a : A (s.v k) y = 1) (b : A (s.v (k+1)) y = 1) : A (s.v (k+2)) y = 0 := by
  have f := ((s.face k).rot s.h).rot s.h
  have o : Other A (s.v (k+1)) x (s.v k) (s.v (k+2)) :=
    ⟨s.next (k+1),s.start (k+2),s.apart k⟩
  have v : Other A (s.v (k+1)) (s.v k) x y := ⟨b,a,(mem_pool.mp hy).1⟩
  exact (f.pair s.h o v).blue

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At29
