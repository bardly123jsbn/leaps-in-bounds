module

public import LeapsInBounds.Proofs.BookRamseyB3.Star31
public import LeapsInBounds.Proofs.BookRamseyB3.Weighted

@[expose] public section

/-! Two scalar certificates at order 31. The first is used at
total red degrees at most 340 and the second at 342 or more. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31
open LeapsInBounds.Proofs.BookRamseyWeighted

structure Choice where
  L : ℤ
  K : ℤ
  W : Weighted.Weights

def small : Choice where
  L := 53
  K := 16
  W := {
    D := fun d => if d=11 then -21 else 0
    u := fun d => min 33 (min (min (21*(d-10)) (40*(d-10)))
      (min (33-24*(d-12)) (9-42*(d-13)))) }

def large : Choice where
  L := 23
  K := 10
  W := {
    D := fun d => if d=11 then -1 else 0
    u := fun d => min 46 (min (min (14+23*(d-11)) (14+40*(d-11))) (46-2*(d-13))) }

def clearSide (x y z a t c : ℤ) : Prop :=
  a=2 → t=2 → c=2 → (¬ (x=11 ∧ y=11 ∧ z=11)) ∧ (¬ (x=12 ∧ y=10 ∧ z=10))

instance (x y z a t c : ℤ) : Decidable (clearSide x y z a t c) := by
  unfold clearSide
  infer_instance

def allowed (x y a t : ℤ) : Prop :=
  a = 1 ∨ (a = 2 ∧ x+y ≤ 16+t)

instance (x y a t : ℤ) : Decidable (allowed x y a t) := by unfold allowed; infer_instance

def ok (W : Choice) (x y z a b c : ℤ) : Prop :=
  x+y+z ≤ 31+a+b+c → allowed x y a (a+b+c) → allowed y z b (a+b+c) →
    allowed z x c (a+b+c) → clearSide x y z a b c → clearSide y z x b c a →
    clearSide z x y c a b → Weighted.face W.L W.W x y z a b c ≤ 0

instance (W : Choice) (x y z a b c : ℤ) : Decidable (ok W x y z a b c) := by
  unfold ok
  infer_instance

def check (W : Choice) : Bool :=
  (List.range 32).all fun x => decide (-W.L ≤ W.W.D x) &&
    (List.range 32).all fun y =>
      decide (Weighted.pair W.L W.W x y 0 ≤ 0 ∧ Weighted.pair W.L W.W x y 2 ≤ W.K*(2*((x:ℤ)+y)-40)) &&
      (List.range (min 32 (38-x-y))).all fun z =>
        (List.range 2).all fun a => (List.range 2).all fun b => (List.range 2).all fun c =>
          decide (ok W x y z (a+1) (b+1) (c+1))

theorem dm {A : Mat} (h : Avoiding 2 12 A) (i : V) :
    ∃ x ∈ List.range 32, deg A i = (x:ℤ) := Edge.degree_mem h i

theorem d_check {W : Choice} (hw : check W = true) {A : Mat} (h : Avoiding 2 12 A)
    (i : V) : -W.L ≤ W.W.D (deg A i) := by
  obtain ⟨x,hx,ex⟩ := dm h i
  rw [ex]
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hw x hx)).1

theorem pair_check {W : Choice} (hw : check W = true) {A : Mat} (h : Avoiding 2 12 A)
    (i j : V) : Weighted.pair W.L W.W (deg A i) (deg A j) 0 ≤ 0 ∧
    Weighted.pair W.L W.W (deg A i) (deg A j) 2 ≤ W.K*(2*(deg A i+deg A j)-40) := by
  obtain ⟨x,hx,ex⟩ := dm h i
  obtain ⟨y,hy,ey⟩ := dm h j
  rw [ex,ey]
  have h1 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hw x hx)).2
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h1 y hy)).1

theorem face_check {W : Choice} (hw : check W = true) {A : Mat} (h : Avoiding 2 12 A)
    (i j k : V) {a b c : ℤ} (hs : deg A i+deg A j+deg A k ≤ 31+a+b+c)
    (ha : allowed (deg A i) (deg A j) a (a+b+c))
    (hb : allowed (deg A j) (deg A k) b (a+b+c))
    (hc : allowed (deg A k) (deg A i) c (a+b+c))
    (cx : clearSide (deg A i) (deg A j) (deg A k) a b c)
    (cy : clearSide (deg A j) (deg A k) (deg A i) b c a)
    (cz : clearSide (deg A k) (deg A i) (deg A j) c a b)
    : Weighted.face W.L W.W (deg A i) (deg A j) (deg A k) a b c ≤ 0 := by
  obtain ⟨x,hx,ex⟩ := dm h i
  obtain ⟨y,hy,ey⟩ := dm h j
  obtain ⟨z,hz,ez⟩ := dm h k
  rw [ex,ey,ez] at hs cx cy cz ⊢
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
  have hm : z ∈ List.range (min 32 (38-x-y)) := by
    rw [List.mem_range] at hz hp hq hr ⊢
    omega
  have h1 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hw x hx)).2
  have h2 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h1 y hy)).2
  have h3 := List.all_eq_true.mp h2 z hm
  have h4 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h3 p hp) q hq) r hr
  have w := of_decide_eq_true h4
  change ok W x y z ((p:ℤ)+1) ((q:ℤ)+1) ((r:ℤ)+1) at w
  rw [← ep, ← eq, ← er] at w
  exact w hs ha hb hc cx cy cz

end LeapsInBounds.Proofs.BookRamseyB3.At31
