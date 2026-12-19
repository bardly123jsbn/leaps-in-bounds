module

public import LeapsInBounds.Proofs.BookRamseyB3.Cubic
public import LeapsInBounds.Proofs.BookRamseyB3.Exclusions38

@[expose] public section

/-! Interface between the integer charges and the graph arguments. All
quantities in the sheet, including the Gram matrix entries, are integers. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38
open LeapsInBounds.Proofs.BookRamseyWeighted

def form : Cubic.Form where
  coord d t := 11 - 10*d + (if t = -1 then -418 else 380*t)
  wt d := max 55 (min 155 (24*d-220))

structure Charge where
  blue : ℤ
  red : ℤ
  mass : ℤ
  pages : ℤ
  walks : ℤ
  deriving Inhabited

structure Sheet where
  top : ℕ
  low : ℤ
  high : ℤ
  rows : List Charge

variable (w : Sheet)

def mult (x : ℤ) := (w.rows[x.toNat]?.getD default).walks

def quad (x y c r : ℤ) := c * (c-1) - 2*r*(x-1)*y

def baseFee (x y c r : ℤ) :=
  let t := w.rows[x.toNat]?.getD default
  (if r = 1 then t.red else t.blue) + t.mass * y + t.pages * (c - r * (y - 1))

def fee (x y c r : ℤ) :=
  baseFee w x y c r + mult w x * quad x y c r

def cost (x y c r : ℤ) :=
  2 * Cubic.entry form 38 x y c r - fee w x y c r - fee w y x c r

theorem reverse_cost (x y c r : ℤ) : cost w x y c r = cost w y x c r := by
  unfold cost
  rw [Cubic.swap]
  ring

def vertex (x m : ℤ) :=
  let t := w.rows[x.toNat]?.getD default
  Cubic.diag form 38 x + x * t.red + (37 - x) * t.blue + (m - x) * t.mass -
    mult w x * (21*x*(x-1))

def positive (x m : ℤ) : Prop := vertex w x m < 0

def sideCost (x y z c : ℤ) :=
  (3 - c) * cost w x y c 1 + 4 * mult w z * (20+c-x-y)

def faceCost (x y z a b c : ℤ) :=
  sideCost w x y z a + sideCost w y z x b + sideCost w z x y c

def dense (x y z : ℤ) := faceCost w x y z 2 2 2

def tetra (x y z t : ℤ) :=
  dense w x y z + dense w x y t + dense w y z t + dense w z x t

def smallSide (x y a s : ℤ) : Prop := a = 1 ∨ (a = 2 ∧ x + y ≤ 20 + s)

def two (x y z a b c : ℤ) : Prop :=
  a = 2 → b = 1 → c = 2 → x + y = 25 → x + z = 25 → x ≤ 8

def possible (x y z a b c : ℤ) : Prop :=
  let s := a+b+c
  x+y+z ≤ 38+s ∧
  smallSide x y a s ∧ smallSide y z b s ∧ smallSide z x c s ∧
  (s = 6 → fullRule x y z) ∧
  two x y z a b c ∧ two y z x b c a ∧ two z x y c a b

instance (x y a s : ℤ) : Decidable (smallSide x y a s) := by
  unfold smallSide
  infer_instance
instance (x y z a b c : ℤ) : Decidable (two x y z a b c) := by
  unfold two
  infer_instance
instance (x y z a b c : ℤ) : Decidable (possible x y z a b c) := by
  unfold possible
  dsimp only
  infer_instance

instance (w : Sheet) (x m : ℤ) : Decidable (positive w x m) := by
  unfold positive
  infer_instance

theorem Face.admissible {A : Mat} {i j k : V} (f : Face A i j k) (h : Avoiding 2 16 A) :
    possible (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have a := f.side h
  have b := f.rot.side h
  have c := f.rot.rot.side h
  have tot := f.out h
  unfold possible smallSide
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · intro eq
    exact (show Full A i j k from ⟨f,by omega,by omega,by omega⟩).bound h
  · exact f.twin h
  · exact f.rot.twin h
  · exact f.rot.rot.twin h

theorem cyclePossible {x y z a b c : ℤ} (t : possible x y z a b c) : possible y z x b c a := by
  obtain ⟨hs,r,s,u,e,p,q,l⟩ := t
  unfold possible
  dsimp
  rw [show b+c+a = a+b+c by ring]
  refine ⟨by omega,s,u,r,fun ht => ?_,q,l,p⟩
  obtain ⟨a,b,c,d⟩ := e ht
  exact ⟨by omega,c,d,b⟩

theorem swapPossible {x y z a b c : ℤ} (t : possible x y z a b c) : possible x z y c b a := by
  obtain ⟨hs,r,s,u,e,p,q,l⟩ := t
  unfold possible
  dsimp
  rw [show c+b+a = a+b+c by ring,show x+z+y = x+y+z by ring]
  have sy (d e t g : ℤ) (h : smallSide d e t g) : smallSide e d t g := by
    unfold smallSide
    rw [add_comm e d]
    exact h
  refine ⟨hs,sy _ _ _ _ u,sy _ _ _ _ s,sy _ _ _ _ r,?_,?_,?_,?_⟩
  · intro hh
    obtain ⟨a,b,c,d⟩ := e hh
    exact ⟨by omega,fun hx hz hy => b hx hy hz,fun hz hy hx => d hz hx hy,
      fun hy hx hz => c hy hz hx⟩
  · intro ha hb hc xy xz; exact p hc hb ha xz xy
  · intro ha hb hc xy xz; exact l hc hb ha xz xy
  · intro ha hb hc xy xz; exact q hc hb ha xz xy

theorem cycleCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w y z x b c a := by
  unfold faceCost
  ring

theorem swapCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w x z y c b a := by
  unfold faceCost sideCost
  rw [reverse_cost w x y,reverse_cost w y z,reverse_cost w z x]
  ring

def stop (w : Sheet) (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ (w.top:ℤ)

structure Valid (w : Sheet) : Prop where
  nn (x : ℤ) (h : stop w x) : 0 ≤ mult w x
  bound (x m : ℤ) (hx : stop w x) (lm : w.low ≤ m) (hm : m ≤ w.high) : positive w x m
  alone (x y : ℤ) (hx : stop w x) (hy : stop w y) : cost w x y 0 1 ≤ 0
  clique (x y z t : ℤ) (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (ht : stop w t) (sm : x+y+z+t ≤ 46) : tetra w x y z t ≤ 0
  blue (x y c : ℤ) (hx : stop w x) (hy : stop w y) (hc : 0 ≤ c)
    (cx : c ≤ x) (cy : c ≤ y) (cap : c ≤ x+y-20) : cost w x y c 0 ≤ 0
  plain (x y z a b c : ℤ) (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (t : possible x y z a b c) : faceCost w x y z a b c ≤ 0

end LeapsInBounds.Proofs.BookRamseyB3.At38
