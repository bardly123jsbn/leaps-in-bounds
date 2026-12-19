module

public import LeapsInBounds.Proofs.BookRamseyB3.NoTile38

@[expose] public section

/-! Exclude the triangles with three double sides and large degree sum, and
the triangles in which two double sides both attain the degree limit 25. -/

open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyB3.At38
variable {A : Mat} {i j k p : V}

structure Full (A : Mat) (i j k : V) : Prop extends Face A i j k where
  a : common A i j = 2
  b : common A j k = 2
  c : common A k i = 2

theorem Full.rotate (u : Full A i j k) : Full A j k i :=
  ⟨u.toFace.rot,u.b,u.c,u.a⟩

theorem Full.reverse (u : Full A i j k) (h : Avoiding 2 16 A) : Full A i k j :=
  ⟨u.toFace.flip h,(Diamond.comm h i k).trans u.c,(Diamond.comm h k j).trans u.b,
    (Diamond.comm h j i).trans u.a⟩

theorem Full.limit (u : Full A i j k) (h : Avoiding 2 16 A) : deg A i + deg A j ≤ 26 := by
  have hs := u.toFace.side h
  rw [u.a,u.b,u.c] at hs
  omega

theorem Page.upper (u : Page A i j k p) (h : Avoiding 2 16 A) (a : common A i j = 2)
    (b0 : common A j k = 2) (c0 : common A k i = 2)
    (hi : 14 ≤ deg A i) (lo : 11 ≤ deg A j) :
    deg A p + missed A i j k p ≤ 14 ∧ missed A i j k p ≤ 1 ∧
    (deg A i + deg A j = 26 → deg A p + missed A i j k p ≤ 12) := by
  have b := u.adj.rot.side h
  have c := u.adj.rot.rot.side h
  have bd := u.bound
  have nn := u.nn
  omega

theorem Full.high (u : Full A i j k) (h : Avoiding 2 16 A)
    (hi : 14 ≤ deg A i) (lo : 11 ≤ deg A j) (lo' : 11 ≤ deg A k) : False := by
  obtain ⟨p,q,hp,hq,cap⟩ := u.toFace.corner h u.a u.c
  obtain ⟨p1,p2,p3⟩ := hp.upper h u.a u.b u.c hi lo
  obtain ⟨q1,q2,q3⟩ := hq.upper h (u.reverse h).a (u.reverse h).b (u.reverse h).c hi lo'
  have ij := u.limit h
  have ik := (u.reverse h).limit h
  rw [u.a,u.b,u.c] at cap
  omega

theorem Full.no_high (u : Full A i j k) (h : Avoiding 2 16 A)
    (s : 37 ≤ deg A i + deg A j + deg A k) : deg A i ≤ 13 := by
  have ij := u.limit h
  have ik := (u.reverse h).limit h
  by_contra! hi
  exact u.high h hi (by omega) (by omega)

theorem Full.tile (u : Full A i j k) (h : Avoiding 2 16 A)
    (hi : deg A i = 13) (hj : deg A j = 13) (hk : deg A k = 13) : False :=
  no_tile h (show Tile A i j k from ⟨u.ij,(h.symm _ _).trans u.ki,u.jk,hi,hj,hk,
    u.a,(Diamond.comm h _ _).trans u.c,u.b,u.empty⟩)

theorem Page.mid (u : Page A i j k p) (h : Avoiding 2 16 A) (a : common A i j = 2)
    (b : common A j k = 2) (c : common A k i = 2)
    (hi : deg A i = 13) (hj : 12 ≤ deg A j) :
    deg A p + missed A i j k p ≤ 14 ∧ missed A i j k p ≤ 1 ∧
    (deg A j = 13 → missed A i j k p = 0 ∧ deg A p ≤ 12) ∧
    (14 ≤ deg A p + missed A i j k p → Full A i j p ∧ deg A p = 13) := by
  have bd := u.bound
  have nn := u.nn
  have hp := u.adj.rot.side h
  have hq := u.adj.rot.rot.side h
  by_cases hx : common A j p = 2 ∧ common A p i = 2
  · have v : Full A i j p := ⟨u.adj,a,hx.1,hx.2⟩
    have ne : ¬ (deg A j = 13 ∧ deg A p = 13) := fun t => v.tile h hi t.1 t.2
    refine ⟨by omega,by omega,by omega,fun z => ⟨v,by omega⟩⟩
  refine ⟨by omega,by omega,by omega,?_⟩
  intro z
  omega

theorem Full.no_pair (u : Full A i j k) (h : Avoiding 2 16 A)
    (hi : deg A i = 13) (hj : deg A j = 13) (hk : 12 ≤ deg A k) : False := by
  have kk := (u.reverse h).limit h
  have bad := u.tile h hi hj
  obtain ⟨p,q,hp,hq,cap⟩ := u.toFace.corner h u.a u.c
  obtain ⟨l,m⟩ := (hp.mid h u.a u.b u.c hi (by omega)).2.2.1 hj
  have v := u.reverse h
  have r := hq.mid h v.a v.b v.c hi hk
  rw [u.a,u.b,u.c] at cap
  omega

theorem Full.no_mix (u : Full A i j k) (h : Avoiding 2 16 A)
    (hi : deg A i = 13) (hj : 12 ≤ deg A j) (hk : 12 ≤ deg A k) : False := by
  obtain ⟨p,q,hp,hq,cap⟩ := u.toFace.corner h u.a u.c
  obtain ⟨_,lp,_,fp⟩ := hp.mid h u.a u.b u.c hi hj
  have v := u.reverse h
  obtain ⟨_,lq,_,fq⟩ := hq.mid h v.a v.b v.c hi hk
  have pp : deg A p + missed A i j k p ≤ 13 := by
    by_contra! hh
    obtain ⟨f,hp'⟩ := fp hh
    exact (f.reverse h).no_pair h hi hp' hj
  have qq : deg A q + missed A i k j q ≤ 13 := by
    by_contra! hh
    obtain ⟨f,hq'⟩ := fq hh
    exact (f.reverse h).no_pair h hi hq' hk
  have ca := u.limit h
  have cb := v.limit h
  have a : deg A j ≠ 13 := fun e => u.no_pair h hi e hk
  have b : deg A k ≠ 13 := fun e => v.no_pair h hi e hj
  rw [u.a,u.b,u.c] at cap
  omega

def fullRule (x y z : ℤ) : Prop :=
  (x+y+z ≤ 36 ∨ (x+y+z = 37 ∧ x ≤ 13 ∧ y ≤ 13 ∧ z ≤ 13 ∧ (x ≤ 11 ∨ y ≤ 11 ∨ z ≤ 11))) ∧
  (14 ≤ x → 11 ≤ y → 11 ≤ z → False) ∧
  (14 ≤ y → 11 ≤ z → 11 ≤ x → False) ∧
  (14 ≤ z → 11 ≤ x → 11 ≤ y → False)

instance (x y z : ℤ) : Decidable (fullRule x y z) := by unfold fullRule; infer_instance

theorem Full.bound (u : Full A i j k) (h : Avoiding 2 16 A) :
    fullRule (deg A i) (deg A j) (deg A k) := by
  refine ⟨?_,u.high h,u.rotate.high h,u.rotate.rotate.high h⟩
  by_cases low : deg A i + deg A j + deg A k ≤ 36
  · exact Or.inl low
  have hi := u.no_high h (by omega)
  have hj := u.rotate.no_high h (by omega)
  have hk := u.rotate.rotate.no_high h (by omega)
  have x : ¬ (deg A i = 13 ∧ 12 ≤ deg A j ∧ 12 ≤ deg A k) :=
    fun a => u.no_mix h a.1 a.2.1 a.2.2
  have y : ¬ (deg A j = 13 ∧ 12 ≤ deg A k ∧ 12 ≤ deg A i) :=
    fun a => u.rotate.no_mix h a.1 a.2.1 a.2.2
  have z : ¬ (deg A k = 13 ∧ 12 ≤ deg A i ∧ 12 ≤ deg A j) :=
    fun a => u.rotate.rotate.no_mix h a.1 a.2.1 a.2.2
  omega

theorem Page.tight (u : Page A i j k p) (h : Avoiding 2 16 A) (a : common A i j = 2)
    (b : common A j k + common A k i = 3) (tight : deg A i + deg A j = 25) :
    deg A p ≤ 12 ∧ missed A i j k p = 0 := by
  have bd := u.bound
  have nn := u.nn
  have hp := h.red_cap j p u.adj.jk
  have hq := h.red_cap p i u.adj.ki
  have v : Full A i j p := ⟨u.adj,a,by omega,by omega⟩
  have t := v.bound h
  unfold fullRule at t
  omega

theorem Face.twin (f : Face A i j k) (h : Avoiding 2 16 A)
    (a : common A i j = 2) (b : common A j k = 1) (c : common A k i = 2)
    (l : deg A i + deg A j = 25) (r : deg A i + deg A k = 25) : deg A i ≤ 8 := by
  obtain ⟨p,q,hp,hq,cap⟩ := f.corner h a c
  have t := hp.tight h a (by omega) l
  have ac := (Diamond.comm h i k).trans c
  have b' := (Diamond.comm h k j).trans b
  have a' := (Diamond.comm h j i).trans a
  have u := hq.tight h ac (by omega) r
  have jp := hp.adj.rot.side h
  have kq := hq.adj.rot.side h
  have bd := hp.bound
  have bd' := hq.bound
  have := h.red_cap p i hp.adj.ki
  have := h.red_cap q i hq.adj.ki
  omega

end LeapsInBounds.Proofs.BookRamseyB3.At38
