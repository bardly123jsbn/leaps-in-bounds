module

public import LeapsInBounds.Proofs.BookRamseyB3.Diamond

@[expose] public section

/-! A red face with three degrees 10 and three double sides.
We show that every ordinary face of this type continues across each
edge to another of the same type. We also describe the red neighbours
shared by any two opposite pages. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

abbrev V := Fin 29
abbrev Mat := V → V → ℤ

structure Face (A : Mat) (x i j : V) : Prop where
  xi : A x i = 1
  xj : A x j = 1
  ij : A i j = 1
  dx : deg A x = 10
  di : deg A i = 10
  dj : deg A j = 10
  cx : common A x i = 2
  cy : common A x j = 2
  cz : common A i j = 2
  plain : ∀ z, A x z = 1 → A i z = 1 → A j z = 1 → False

structure Other (A : Mat) (x i j p : V) : Prop where
  xp : A x p = 1
  ip : A i p = 1
  ne : j ≠ p

variable {A : Mat} {x i j p q : V}

theorem pair_set (h : Avoiding 2 11 A) {a b c d : V}
    (ab : A a b = 1) (ac : A a c = 1) (bc : A b c = 1)
    (ad : A a d = 1) (bd : A b d = 1) (ne : c ≠ d) : redCommon A a b = {c,d} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_redCommon.mpr ⟨ac,bc⟩)
      (singleton_subset_iff.mpr (mem_redCommon.mpr ⟨ad,bd⟩))
  rw [card_pair ne]
  have := card_redCommon h a b
  have := h.red_cap a b ab
  omega

theorem two_only (h : Avoiding 2 11 A) {a b c d z : V}
    (ab : A a b = 1) (ac : A a c = 1) (bc : A b c = 1)
    (ad : A a d = 1) (bd : A b d = 1) (ne : c ≠ d)
    (az : A a z = 1) (bz : A b z = 1) : z = c ∨ z = d := by
  have m : z ∈ redCommon A a b := mem_redCommon.mpr ⟨az,bz⟩
  rwa [pair_set h ab ac bc ad bd ne,mem_insert,mem_singleton] at m

theorem cap (h : Avoiding 2 11 A) (dp : deg A p = 10) (dq : deg A q = 10)
    (ne : p ≠ q) : common A p q ≤ 4 := by
  rcases h.binary p q with e | e
  · have := deficit_nonnegative h p q
    rw [blue_pair_red_common 2 11 p q ne e]
    norm_num [dp,dq]
    omega
  exact le_trans (h.red_cap p q e) (by decide)

namespace Face
theorem swap (f : Face A x i j) (h : Avoiding 2 11 A) : Face A x j i :=
  ⟨f.xj,f.xi,(h.symm j i).trans f.ij,f.dx,f.dj,f.di,f.cy,f.cx,
    (Diamond.comm h j i).trans f.cz,fun l a b c => f.plain l a c b⟩

theorem rot (f : Face A x i j) (h : Avoiding 2 11 A) : Face A i j x :=
  ⟨f.ij,(h.symm i x).trans f.xi,(h.symm j x).trans f.xj,f.di,f.dj,f.dx,f.cz,
    (Diamond.comm h i x).trans f.cx,(Diamond.comm h j x).trans f.cy,fun l a b c => f.plain l c a b⟩

theorem other (f : Face A x i j) (h : Avoiding 2 11 A) : ∃ p, Other A x i j p := by
  have := card_redCommon h x i
  have := f.cx
  obtain ⟨p,hp,ne⟩ := exists_mem_ne (show 1 < (redCommon A x i).card by omega) j
  obtain ⟨a,b⟩ := mem_redCommon.mp hp
  exact ⟨p,a,b,ne.symm⟩

def void (A : Mat) (x i j : V) := blueNeighbors A j ∩ blueCommon A x i

theorem count (f : Face A x i j) (h : Avoiding 2 11 A) : (void A x i j).card = 5 := by
  have em : (redNeighbors A j ∩ redCommon A x i).card = 0 := by
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun z hz => by
      obtain ⟨r,t⟩ := mem_inter.mp hz
      obtain ⟨a,b⟩ := mem_redCommon.mp t
      exact f.plain z a b (mem_redNeighbors.mp r)
  have eq := triangle_neighborhoods h f.xi f.xj f.ij
  rw [em,f.cx,f.cy,f.cz,f.dx,f.di,f.dj] at eq
  unfold void
  omega

variable {z : V}

theorem mem (hz : z ∈ void A x i j) : x ≠ z ∧ A x z = 0 ∧ A i z = 0 ∧ A j z = 0 := by
  obtain ⟨b,c⟩ := mem_inter.mp hz
  obtain ⟨d,e⟩ := mem_blueCommon.mp c
  exact ⟨d.1,d.2,e.2,(mem_blueNeighbors.mp b).2⟩

theorem inside (f : Face A x i j) (h : Avoiding 2 11 A)
    (a : A x z = 0) (b : A i z = 0) (c : A j z = 0) : z ∈ void A x i j := by
  have xz : x ≠ z := by intro eq; subst z; rw [h.symm,f.xi] at b; contradiction
  have iz : i ≠ z := by intro eq; subst z; rw [f.xi] at a; contradiction
  have jz : j ≠ z := by intro eq; subst z; rw [f.xj] at a; contradiction
  exact mem_inter.mpr ⟨mem_blueNeighbors.mpr ⟨jz,c⟩,
    mem_blueCommon.mpr ⟨⟨xz,a⟩,⟨iz,b⟩⟩⟩

theorem flip (f : Face A x i j) (h : Avoiding 2 11 A) : void A x j i = void A x i j := by
  ext y
  constructor
  · intro m
    obtain ⟨_,a,b,c⟩ := mem m
    exact f.inside h a c b
  intro m
  obtain ⟨_,a,b,c⟩ := mem m
  exact (f.swap h).inside h a c b

theorem no4 (f : Face A x i j) (h : Avoiding 2 11 A) (o : Other A x i j p) :
    ∀ z, A x z = 1 → A i z = 1 → A p z = 1 → False := by
  intro z a b c
  rcases two_only h f.xi f.xj f.ij o.xp o.ip o.ne a b with rfl | rfl
  · exact f.plain p o.xp o.ip ((h.symm z p).trans c)
  exact red_ne h c rfl

def misses (A : Mat) (x i j p : V) := (void A x i j).filter fun z => A p z = 0

theorem bound (f : Face A x i j) (h : Avoiding 2 11 A) (o : Other A x i j p) :
    ((misses A x i j p).card:ℤ) + deficit 2 11 A j p + 3 ≤ common A x p + common A i p := by
  have blue := (h.binary j p).resolve_right (f.plain p o.xp o.ip)
  have u := Diamond.refined h f.xi f.xj f.ij o.xp o.ip o.ne blue
  have eq : (∑ z, Diamond.miss A x i j p z) = ((misses A x i j p).card:ℤ) := by
    have point (z : V) : Diamond.miss A x i j p z =
        if z ∈ misses A x i j p then 1 else 0 := by
      have iff : z ∈ void A x i j ↔ A x z = 0 ∧ A i z = 0 ∧ A j z = 0 :=
        ⟨fun a => (mem a).2,fun a => f.inside h a.1 a.2.1 a.2.2⟩
      simp [misses,iff,Diamond.miss,and_assoc]
    simp [point]
  rw [eq,f.dx,f.di,f.cx,f.cy,f.cz] at u
  omega

theorem data (f : Face A x i j) (h : Avoiding 2 11 A) (o : Other A x i j p) :
    deg A p ≤ 10 ∧ (misses A x i j p).card ≤ 1 := by
  have u := f.bound h o
  have nn := deficit_nonnegative h j p
  have cp := h.red_cap x p o.xp
  have ci := h.red_cap i p o.ip
  refine ⟨?_,by omega⟩
  have no := f.no4 h o
  have px := (h.symm p x).trans o.xp
  have pi := (h.symm p i).trans o.ip
  have sp := Diamond.side h px f.xi o.ip (fun z a b c => no z b c a)
  have si := Diamond.side h pi ((h.symm i x).trans f.xi) o.xp (fun z a b c => no z c b a)
  rw [Diamond.comm h p x,f.cx,f.dx] at sp
  rw [Diamond.comm h p i,Diamond.comm h i x,f.cx,f.di] at si
  by_contra! bad
  have hi : deg A p = 11 := by omega
  have H := Diamond.corner h px f.xi o.ip (fun z a b c => no z b c a)
    (by rw [hi,f.dx]) (by rw [hi,f.di])
    (by rw [Diamond.comm h p x];omega) (by rw [Diamond.comm h p i];omega) f.cx
  rw [hi,f.dx,f.di] at H
  norm_num at H

end Face
end LeapsInBounds.Proofs.BookRamseyB3.At29
