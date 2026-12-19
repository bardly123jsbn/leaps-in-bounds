module

public import LeapsInBounds.Proofs.BookRamseyB3.Weighted

@[expose] public section

/-! Scalar certificates for order 33. All weights are in units of one quarter.
The deviation D adjusts the coefficient of the blue deficit at a vertex.
The check uses the three possible numbers of red pages and no graph search. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At33
open LeapsInBounds.Proofs.BookRamseyWeighted

abbrev V := Fin 33
abbrev Mat := V → V → ℤ

abbrev Weights := Weighted.Weights

def outer (a : ℤ) : Weights where
  D x := if x = 11 then a else 0
  u x := if x = 11 then a-2 else min (min 8 (39-2*x)) (min (3*x-32) (8*x-88))

def middle : Weights where
  D x := if x = 11 ∨ x = 12 then 0 else 1
  u x := if x = 11 then -2 else if x = 12 then 4 else min 8 (min (63-4*x) (14*x-144))

abbrev pair := Weighted.pair 4
abbrev face := Weighted.face 4

def allowed (x y a t : ℤ) : Prop :=
  a = 1 ∨ (a = 2 ∧ x+y ≤ 17+t)

instance (x y a t : ℤ) : Decidable (allowed x y a t) := by unfold allowed; infer_instance

def ok (W : Weights) (x y z a b c : ℤ) : Prop :=
  x+y+z ≤ 33+a+b+c → allowed x y a (a+b+c) → allowed y z b (a+b+c) →
    allowed z x c (a+b+c) → face W x y z a b c ≤ 0

instance (W : Weights) (x y z a b c : ℤ) : Decidable (ok W x y z a b c) := by
  unfold ok
  infer_instance

def check (W : Weights) : Bool :=
  (List.range 34).all fun x => decide (-4 ≤ W.D x) &&
    (List.range 34).all fun y =>
      decide (pair W x y 0 ≤ 0 ∧ pair W x y 2 ≤ 4*((x:ℤ)+y-21)) &&
      (List.range (min 34 (40-x-y))).all fun z =>
        (List.range 2).all fun a => (List.range 2).all fun b => (List.range 2).all fun c =>
          decide (ok W x y z (a+1) (b+1) (c+1))

theorem dm {A : Mat} (h : Avoiding 2 13 A) (i : V) :
    ∃ x ∈ List.range 34, deg A i = (x:ℤ) := Edge.degree_mem h i

theorem d_check {W : Weights} (hw : check W = true) {A : Mat} (h : Avoiding 2 13 A)
    (i : V) : -4 ≤ W.D (deg A i) := by
  obtain ⟨x,hx,ex⟩ := dm h i
  rw [ex]
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hw x hx)).1

theorem pair_check {W : Weights} (hw : check W = true) {A : Mat} (h : Avoiding 2 13 A)
    (i j : V) : pair W (deg A i) (deg A j) 0 ≤ 0 ∧
    pair W (deg A i) (deg A j) 2 ≤ 4*(deg A i+deg A j-21) := by
  obtain ⟨x,hx,ex⟩ := dm h i
  obtain ⟨y,hy,ey⟩ := dm h j
  rw [ex,ey]
  have h1 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hw x hx)).2
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h1 y hy)).1

theorem face_check {W : Weights} (hw : check W = true) {A : Mat} (h : Avoiding 2 13 A)
    (i j k : V) {a b c : ℤ} (hs : deg A i+deg A j+deg A k ≤ 33+a+b+c)
    (ha : allowed (deg A i) (deg A j) a (a+b+c))
    (hb : allowed (deg A j) (deg A k) b (a+b+c))
    (hc : allowed (deg A k) (deg A i) c (a+b+c)) :
    face W (deg A i) (deg A j) (deg A k) a b c ≤ 0 := by
  obtain ⟨x,hx,ex⟩ := dm h i
  obtain ⟨y,hy,ey⟩ := dm h j
  obtain ⟨z,hz,ez⟩ := dm h k
  rw [ex,ey,ez] at hs ⊢
  rw [ex,ey] at ha
  rw [ey,ez] at hb
  rw [ez,ex] at hc
  have one {d e f t : ℤ} (hp : allowed d e f t) : ∃ a ∈ List.range 2, f = (a:ℤ)+1 := by
    rcases hp with rfl | ⟨rfl,_⟩
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
  obtain ⟨p,hp,ep⟩ := one ha
  obtain ⟨q,hq,eq⟩ := one hb
  obtain ⟨r,hr,er⟩ := one hc
  have hm : z ∈ List.range (min 34 (40-x-y)) := by
    rw [List.mem_range] at hz hp hq hr ⊢
    omega
  have h1 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hw x hx)).2
  have h2 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h1 y hy)).2
  have h3 := List.all_eq_true.mp h2 z hm
  have h4 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h3 p hp) q hq) r hr
  have w := of_decide_eq_true h4
  change ok W x y z ((p:ℤ)+1) ((q:ℤ)+1) ((r:ℤ)+1) at w
  rw [← ep, ← eq, ← er] at w
  exact w hs ha hb hc

end LeapsInBounds.Proofs.BookRamseyB3.At33
