module

public import LeapsInBounds.Proofs.BookRamseyB3.Diamond

@[expose] public section

/-! A red face with three degrees 11 and three double sides.
We show that every ordinary face of this type continues across each
edge to another of the same type. We also describe the red neighbours
shared by any two opposite pages. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

abbrev V := Fin 31
abbrev Mat := V → V → ℤ

structure Face (A : Mat) (x i j : V) : Prop where
  xi : A x i = 1
  xj : A x j = 1
  ij : A i j = 1
  dx : deg A x = 11
  di : deg A i = 11
  dj : deg A j = 11
  cx : common A x i = 2
  cy : common A x j = 2
  cz : common A i j = 2
  plain : ∀ z, A x z = 1 → A i z = 1 → A j z = 1 → False

structure Other (A : Mat) (x i j p : V) : Prop where
  xp : A x p = 1
  ip : A i p = 1
  ne : j ≠ p

variable {A : Mat} {x i j p q : V}

theorem pair_set (h : Avoiding 2 12 A) {a b c d : V}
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

theorem two_only (h : Avoiding 2 12 A) {a b c d z : V}
    (ab : A a b = 1) (ac : A a c = 1) (bc : A b c = 1)
    (ad : A a d = 1) (bd : A b d = 1) (ne : c ≠ d)
    (az : A a z = 1) (bz : A b z = 1) : z = c ∨ z = d := by
  have m : z ∈ redCommon A a b := mem_redCommon.mpr ⟨az,bz⟩
  rwa [pair_set h ab ac bc ad bd ne,mem_insert,mem_singleton] at m

theorem cap (h : Avoiding 2 12 A) (dp : deg A p = 11) (dq : deg A q = 11)
    (ne : p ≠ q) : common A p q ≤ 5 := by
  rcases h.binary p q with e | e
  · have := deficit_nonnegative h p q
    rw [blue_pair_red_common 2 12 p q ne e]
    norm_num [dp,dq]
    omega
  exact le_trans (h.red_cap p q e) (by decide)

namespace Face
theorem swap (f : Face A x i j) (h : Avoiding 2 12 A) : Face A x j i :=
  ⟨f.xj,f.xi,(h.symm j i).trans f.ij,f.dx,f.dj,f.di,f.cy,f.cx,
    (Diamond.comm h j i).trans f.cz,fun l a b c => f.plain l a c b⟩

theorem rot (f : Face A x i j) (h : Avoiding 2 12 A) : Face A i j x :=
  ⟨f.ij,(h.symm i x).trans f.xi,(h.symm j x).trans f.xj,f.di,f.dj,f.dx,f.cz,
    (Diamond.comm h i x).trans f.cx,(Diamond.comm h j x).trans f.cy,fun l a b c => f.plain l c a b⟩

theorem other (f : Face A x i j) (h : Avoiding 2 12 A) : ∃ p, Other A x i j p := by
  have := card_redCommon h x i
  have := f.cx
  obtain ⟨p,hp,ne⟩ := exists_mem_ne (show 1 < (redCommon A x i).card by omega) j
  obtain ⟨a,b⟩ := mem_redCommon.mp hp
  exact ⟨p,a,b,ne.symm⟩

theorem data (f : Face A x i j) (h : Avoiding 2 12 A) (o : Other A x i j p) :
    deg A p ≤ 11 ∧ ∀ z, A x z = 0 → A i z = 0 → A j z = 0 → A p z = 1 := by
  obtain ⟨l,ne,a,b,_,d,t⟩ := Diamond.opposite h f.xi f.ij ((h.symm j x).trans f.xj)
    f.plain (by rw [f.dx,f.di];decide) f.cx
  rcases two_only h f.xi f.xj f.ij o.xp o.ip o.ne a b with e | e
  · exact False.elim (ne e.symm)
  subst l
  exact ⟨d.trans_eq f.di,t⟩

def void (A : Mat) (x i j : V) := blueNeighbors A j ∩ blueCommon A x i

theorem count (f : Face A x i j) (h : Avoiding 2 12 A) : (void A x i j).card = 4 := by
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

theorem pair (f : Face A x i j) (h : Avoiding 2 12 A)
    (o : Other A x i j p) (v : Other A x j i q) :
    deg A p = 11 ∧ deg A q = 11 ∧ A p q = 0 ∧ redCommon A p q = insert x (void A x i j) := by
  obtain ⟨dp,op⟩ := f.data h o
  obtain ⟨dq,oq⟩ := (f.swap h).data h v
  have ne : p ≠ q := by
    rintro rfl
    exact f.plain p o.xp o.ip v.ip
  have sub : insert x (void A x i j) ⊆ redCommon A p q := by
    intro z hz
    rcases mem_insert.mp hz with rfl | t
    · exact mem_redCommon.mpr ⟨(h.symm p z).trans o.xp,(h.symm q z).trans v.xp⟩
    obtain ⟨a,b⟩ := mem_inter.mp t
    obtain ⟨⟨_,r⟩,⟨_,s⟩⟩ := mem_blueCommon.mp b
    have t' := (mem_blueNeighbors.mp a).2
    exact mem_redCommon.mpr ⟨op z r s t',oq z r t' s⟩
  have size : (insert x (void A x i j)).card = 5 := by
    have nt : x ∉ void A x i j := fun t =>
      (mem_blueCommon.mp (mem_inter.mp t).2).1.1 rfl
    rw [card_insert_of_notMem nt,f.count h]
  have le := card_le_card sub
  have cd := card_redCommon h p q
  have blue : A p q = 0 := (h.binary p q).resolve_right fun e => by
    have := h.red_cap p q e
    omega
  have bp := blue_pair_red_common 2 12 p q ne blue
  have := deficit_nonnegative h p q
  norm_num [V] at bp
  exact ⟨by omega,by omega,blue,(eq_of_subset_of_card_le sub (by omega)).symm⟩

theorem rotate_other (f : Face A x i j) (h : Avoiding 2 12 A)
    (o : Other A x i j p) : Face A x i p := by
  obtain ⟨q,v⟩ := (f.swap h).other h
  have dp := (f.pair h o v).1
  have no : ∀ z, A x z = 1 → A i z = 1 → A p z = 1 → False := by
    intro z a b c
    rcases two_only h f.xi f.xj f.ij o.xp o.ip o.ne a b with rfl | rfl
    · exact f.plain p o.xp o.ip ((h.symm z p).trans c)
    exact red_ne h c rfl
  have side := Diamond.side h f.xi o.ip ((h.symm p x).trans o.xp) no
  rw [f.cx,f.dx,f.di,Diamond.comm h p x] at side
  have ca := h.red_cap i p o.ip
  have cb := h.red_cap x p o.xp
  exact ⟨f.xi,o.xp,o.ip,f.dx,f.di,dp,f.cx,by omega,by omega,no⟩

end Face
end LeapsInBounds.Proofs.BookRamseyB3.At31
