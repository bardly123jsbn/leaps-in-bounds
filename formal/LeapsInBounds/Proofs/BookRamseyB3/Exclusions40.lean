module

public import LeapsInBounds.Proofs.BookRamseyB3.Triangles40

@[expose] public section

/-! Exclude the triangles with three double sides and large degree sum, and
the triangles in which two double sides both attain the degree limit 26. -/

open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyB3.At40
variable {A : Mat} {i j k p : V}

structure Full (A : Mat) (i j k : V) : Prop extends Face A i j k where
  a : common A i j = 2
  b : common A j k = 2
  c : common A k i = 2

theorem Full.rotate (u : Full A i j k) : Full A j k i :=
  ⟨u.toFace.rot,u.b,u.c,u.a⟩

theorem Full.reverse (u : Full A i j k) (h : Avoiding 2 17 A) : Full A i k j :=
  ⟨u.toFace.flip h,(Diamond.comm h i k).trans u.c,(Diamond.comm h k j).trans u.b,
    (Diamond.comm h j i).trans u.a⟩

theorem Full.limit (u : Full A i j k) (h : Avoiding 2 17 A) : deg A i + deg A j ≤ 27 := by
  have hs := u.toFace.side h
  rw [u.a,u.b,u.c] at hs
  omega

theorem Page.upper (u : Page A i j k p) (h : Avoiding 2 17 A) (a : common A i j = 2)
    (b0 : common A j k = 2) (c0 : common A k i = 2)
    (hi : 14 ≤ deg A i) (lo : 12 ≤ deg A j) :
    deg A p + missed A i j k p ≤ 14 ∧ missed A i j k p ≤ 1 ∧
    (deg A i + deg A j = 27 → deg A p + missed A i j k p ≤ 13) := by
  have b := u.adj.rot.side h
  have c := u.adj.rot.rot.side h
  have bd := u.bound
  have nn := u.nn
  omega

theorem Full.high (u : Full A i j k) (h : Avoiding 2 17 A)
    (hi : 14 ≤ deg A i) (lo : 12 ≤ deg A j) (lo' : 12 ≤ deg A k) : False := by
  obtain ⟨p,q,hp,hq,cap⟩ := u.toFace.corner h u.a u.c
  obtain ⟨p1,p2,p3⟩ := hp.upper h u.a u.b u.c hi lo
  obtain ⟨q1,q2,q3⟩ := hq.upper h (u.reverse h).a (u.reverse h).b (u.reverse h).c hi lo'
  have ij := u.limit h
  have ik := (u.reverse h).limit h
  have jk := u.rotate.limit h
  rw [u.a,u.b,u.c] at cap
  omega

theorem Full.low (u : Full A i j k) (h : Avoiding 2 17 A)
    (hi : 14 ≤ deg A i) (lo : deg A k ≤ 11) (s : 38 ≤ deg A i + deg A j + deg A k) : False := by
  obtain ⟨p,hp⟩ := u.toFace.other h u.a
  have bd := hp.bound
  rw [u.b,u.c] at bd
  have b := h.red_cap j p hp.adj.jk
  have c := h.red_cap p i hp.adj.ki
  have nn := hp.nn
  have lp := hp.lower
  have v : Full A i j p := ⟨hp.adj,u.a,by omega,by omega⟩
  have ip := (v.reverse h).limit h
  exact v.high h hi (by omega) (by omega)

theorem Full.no_high (u : Full A i j k) (h : Avoiding 2 17 A)
    (s : 38 ≤ deg A i + deg A j + deg A k) : deg A i ≤ 13 := by
  by_contra! hi
  by_cases hj : 12 ≤ deg A j
  · by_cases hk : 12 ≤ deg A k
    · exact u.high h hi hj hk
    exact u.low h hi (by omega) s
  exact (u.reverse h).low h hi (by omega) (by omega)

theorem Page.mid (u : Page A i j k p) (h : Avoiding 2 17 A) (a : common A i j = 2)
    (b : common A j k = 2) (c : common A k i = 2)
    (hi : deg A i = 13) (hj : deg A j = 13) :
    deg A p + missed A i j k p ≤ 14 ∧ missed A i j k p ≤ 1 := by
  have bd := u.bound
  have nn := u.nn
  have hp := u.adj.rot.side h
  have hq := u.adj.rot.rot.side h
  by_cases hx : common A j p = 2 ∧ common A p i = 2
  · have v : Full A i j p := ⟨u.adj,a,hx.1,hx.2⟩
    by_cases high : deg A p ≥ 14
    · have := v.rotate.rotate.no_high h (by omega)
      omega
    omega
  omega

theorem Full.bound (u : Full A i j k) (h : Avoiding 2 17 A) :
    deg A i + deg A j + deg A k ≤ 37 ∨
    (deg A i + deg A j + deg A k = 38 ∧ deg A i ≤ 13 ∧ deg A j ≤ 13 ∧ deg A k ≤ 13) := by
  by_cases low : deg A i + deg A j + deg A k ≤ 37
  · exact Or.inl low
  have hi := u.no_high h (by omega)
  have hj := u.rotate.no_high h (by omega)
  have hk := u.rotate.rotate.no_high h (by omega)
  by_cases exact38 : deg A i + deg A j + deg A k = 38
  · exact Or.inr ⟨exact38,hi,hj,hk⟩
  obtain ⟨p,q,hp,hq,cap⟩ := u.toFace.corner h u.a u.c
  have l := hp.mid h u.a u.b u.c (by omega) (by omega)
  have v := u.reverse h
  have r := hq.mid h v.a v.b v.c (by omega) (by omega)
  rw [u.a,u.b,u.c] at cap
  omega

theorem Page.tight (u : Page A i j k p) (h : Avoiding 2 17 A) (a : common A i j = 2)
    (b : common A j k + common A k i = 3) (tight : deg A i + deg A j = 26) :
    deg A p ≤ 12 ∧ missed A i j k p = 0 := by
  have bd := u.bound
  have nn := u.nn
  have hp := h.red_cap j p u.adj.jk
  have hq := h.red_cap p i u.adj.ki
  have v : Full A i j p := ⟨u.adj,a,by omega,by omega⟩
  have := v.bound h
  omega

theorem Face.twin (f : Face A i j k) (h : Avoiding 2 17 A)
    (a : common A i j = 2) (b : common A j k = 1) (c : common A k i = 2)
    (l : deg A i + deg A j = 26) (r : deg A i + deg A k = 26) : deg A i ≤ 9 := by
  obtain ⟨p,q,hp,hq,cap⟩ := f.corner h a c
  have t := hp.tight h a (by omega) l
  have ac := (Diamond.comm h i k).trans c
  have b' := (Diamond.comm h k j).trans b
  have a' := (Diamond.comm h j i).trans a
  have u := hq.tight h ac (by omega) r
  omega

end LeapsInBounds.Proofs.BookRamseyB3.At40
