module

public import LeapsInBounds.Proofs.BookRamseyB3.Cubic
public import LeapsInBounds.Proofs.BookRamseyB3.SeriesTriangles

@[expose] public section

/-! Interface between the integer charges and the graph arguments. All
quantities in the sheet, including the Gram matrix entries, are integers. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.Series
open LeapsInBounds.Proofs.BookRamseyWeighted

structure Row where
  blue : ℤ
  red : ℤ
  mass : ℤ
  pages : ℤ
  deriving Inhabited

structure Sheet where
  order : ℕ
  cap : ℤ
  top : ℕ
  low : ℤ
  high : ℤ
  slope : ℤ
  rows : List Row

variable (w : Sheet)

def form : Cubic.Form where
  coord d t := 6 - 5*d + (if t = -1 then -6*(w.order:ℤ) else 5*(w.order:ℤ)*t)
  wt d := max 14 (min 39 (d+10))

def fee (x y c r : ℤ) :=
  let t := w.rows[x.toNat]?.getD default
  (if r = 1 then t.red else t.blue) + t.mass * y + t.pages * (c - r * (y - 1))

def cost (x y c r : ℤ) :=
  2 * Cubic.entry (form w) w.order x y c r - fee w x y c r - fee w y x c r

theorem reverse_cost (x y c r : ℤ) : cost w x y c r = cost w y x c r := by
  unfold cost
  rw [Cubic.swap]
  ring

def vertex (x m : ℤ) :=
  let t := w.rows[x.toNat]?.getD default
  Cubic.diag (form w) w.order x + x * t.red + ((w.order:ℤ) - 1 - x) * t.blue + (m - x) * t.mass

def positive (x m : ℤ) : Prop := vertex w x m < 0

def sideCost (x y c : ℤ) := (3 - c) * cost w x y c 1

def faceCost (x y z a b c : ℤ) :=
  sideCost w x y a + sideCost w y z b + sideCost w z x c

def smallSide (x y a s : ℤ) : Prop := a = 1 ∨ (a = 2 ∧ x + y ≤ w.cap + 4 + s)

def possible (x y z a b c : ℤ) : Prop :=
  let s := a+b+c
  x+y+z ≤ (w.order:ℤ)+s ∧
  smallSide w x y a s ∧ smallSide w y z b s ∧ smallSide w z x c s ∧
  (s = 6 → x+y+z ≤ 2*w.cap+4)

instance (x y a s : ℤ) : Decidable (smallSide w x y a s) := by
  unfold smallSide
  infer_instance
instance (x y z a b c : ℤ) : Decidable (possible w x y z a b c) := by
  unfold possible
  dsimp only
  infer_instance

instance (w : Sheet) (x m : ℤ) : Decidable (positive w x m) := by
  unfold positive
  infer_instance

theorem Face.admissible {A : Cubic.Mat w.order} {i j k : Fin w.order}
    (f : Face A i j k) (h : Avoiding 2 w.cap A)
    (hb : 18 ≤ w.cap) (hn : (w.order:ℤ) = 2*w.cap + 6) :
    possible w (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have a := f.side h
  have b := f.rot.side h
  have c := f.rot.rot.side h
  have tot := f.out h
  unfold possible smallSide
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro eq
  exact f.full h hb hn (by omega) (by omega) (by omega)

theorem cyclePossible {x y z a b c : ℤ} (t : possible w x y z a b c) :
    possible w y z x b c a := by
  unfold possible smallSide at *
  dsimp only at *
  omega

theorem swapPossible {x y z a b c : ℤ} (t : possible w x y z a b c) :
    possible w x z y c b a := by
  unfold possible smallSide at *
  dsimp only at *
  omega

theorem cycleCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w y z x b c a := by
  unfold faceCost
  ring

theorem swapCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w x z y c b a := by
  unfold faceCost sideCost
  rw [reverse_cost w x y,reverse_cost w y z,reverse_cost w z x]
  ring

def stop (w : Sheet) (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ (w.top:ℤ)

structure Valid (w : Sheet) : Prop where
  slope : 0 ≤ w.slope
  bound (x m : ℤ) (hx : stop w x) (lm : w.low ≤ m) (hm : m ≤ w.high) : positive w x m
  alone (x y : ℤ) (hx : stop w x) (hy : stop w y) : cost w x y 0 1 ≤ 0
  clique (x y : ℤ) (hx : stop w x) (hy : stop w y) : cost w x y 2 1 ≤ w.slope*(x+y-(w.cap+7))
  blue (x y c : ℤ) (hx : stop w x) (hy : stop w y) (hc : 0 ≤ c)
    (cx : c ≤ x) (cy : c ≤ y) (cap : c ≤ x+y-(w.cap+4)) : cost w x y c 0 ≤ 0
  plain (x y z a b c : ℤ) (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (t : possible w x y z a b c) : faceCost w x y z a b c ≤ 0

end LeapsInBounds.Proofs.BookRamseyB3.Series
