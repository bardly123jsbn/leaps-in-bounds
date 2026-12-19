module

public import LeapsInBounds.Proofs.BookRamseyB3.Star38

@[expose] public section

/-! The three opposite pages see the entire five-set. Pairs of them
have exactly six common neighbours, forcing the next faces to be tiles. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38.Tile
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
variable {A : Mat} {x i j p q z : V}

structure Data (A : Mat) (x i j p q : V) : Prop where
  dp : deg A p = 13
  dq : deg A q = 13
  blue : A p q = 0
  size : common A p q = 6
  seen : ∀ z, x ≠ z → A p z = 1 → A q z = 1 → A x z = 0 ∧ A i z = 0 ∧ A j z = 0

theorem pair (f : Tile A x i j) (h : Avoiding 2 16 A)
    (o : Other A x i j p) (v : Other A x j i q) : Data A x i j p q := by
  obtain ⟨dp,op⟩ := f.data h o
  obtain ⟨dq,oq⟩ := (f.swap h).data h v
  rw [f.flip h] at oq
  have ne : p ≠ q := by
    rintro rfl
    exact f.plain p o.xp o.ip v.ip
  have sub : insert x (void A x i j) ⊆ redCommon A p q := by
    intro z hz
    rcases mem_insert.mp hz with rfl | t
    · exact mem_redCommon.mpr ⟨(h.symm p z).trans o.xp,(h.symm q z).trans v.xp⟩
    exact mem_redCommon.mpr ⟨op z t,oq z t⟩
  have nt : x ∉ void A x i j := fun u => (mem u).1 rfl
  have sz : (insert x (void A x i j)).card = 6 := by
    rw [card_insert_of_notMem nt,f.count h]
  have le := card_le_card sub
  have cd := card_redCommon h p q
  have blue : A p q = 0 := (h.binary p q).resolve_right fun e => by
    have := h.red_cap p q e
    omega
  have bp := blue_pair_red_common 2 16 p q ne blue
  have := deficit_nonnegative h p q
  norm_num [V] at bp
  refine ⟨by omega,by omega,blue,by omega,?_⟩
  intro z nz a b
  have m : z ∈ redCommon A p q := mem_redCommon.mpr ⟨a,b⟩
  rw [← eq_of_subset_of_card_le sub (by omega),mem_insert] at m
  exact (mem (m.resolve_left nz.symm)).2

theorem independent (f : Tile A x i j) (h : Avoiding 2 16 A)
    {u v : V} (a : u ∈ void A x i j) (b : v ∈ void A x i j) (uv : A u v = 1) : False := by
  obtain ⟨p,hp⟩ := f.other h
  obtain ⟨q,hq⟩ := (f.swap h).other h
  obtain ⟨r,hr⟩ := (f.rot h).other h
  have sp := (f.data h hp).2
  have sq := ((f.swap h).data h hq).2
  rw [f.flip h] at sq
  have sr (y : V) (hy : y ∈ void A x i j) : A r y = 1 := by
    obtain ⟨_,hx,hi,hj⟩ := mem hy
    exact ((f.rot h).data h hr).2 y ((f.rot h).inside h hi hj hx)
  have pq : p ≠ q := fun e => f.plain p hp.xp hp.ip (e.symm ▸ hq.ip)
  rcases two_only h uv ((h.symm _ _).trans (sp u a)) ((h.symm _ _).trans (sp v b))
      ((h.symm _ _).trans (sq u a)) ((h.symm _ _).trans (sq v b)) pq
      ((h.symm _ _).trans (sr u a)) ((h.symm _ _).trans (sr v b)) with e|e
  · exact f.plain p hp.xp hp.ip (e ▸ hr.ip)
  exact f.plain q hq.xp (e ▸ hr.xp) hq.ip

theorem rotate_other (f : Tile A x i j) (h : Avoiding 2 16 A)
    (o : Other A x i j p) : Tile A x i p := by
  obtain ⟨q,v⟩ := (f.swap h).other h
  have e := f.pair h o v
  have t := f.bound h o
  have := deficit_nonnegative h j p
  have a := h.red_cap x p o.xp
  have b := h.red_cap i p o.ip
  exact ⟨f.xi,o.xp,o.ip,f.dx,f.di,e.dp,f.cx,by omega,by omega,f.no4 h o⟩

theorem opposite (f : Tile A x i j) (h : Avoiding 2 16 A) (o : Other A x i j p) :
    common A j p = 6 := by
  obtain ⟨q,v⟩ := (f.swap h).other h
  have e := f.pair h o v
  have t := f.bound h o
  have a := h.red_cap x p o.xp
  have b := h.red_cap i p o.ip
  have blue := (h.binary j p).resolve_right (f.plain p o.xp o.ip)
  have bp := blue_pair_red_common 2 16 j p o.ne blue
  rw [f.dj,e.dp] at bp
  norm_num [V] at bp
  have := deficit_nonnegative h j p
  omega

end LeapsInBounds.Proofs.BookRamseyB3.At38.Tile
