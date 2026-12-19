module

public import LeapsInBounds.Proofs.BookRamseyB3.PairCols29
public import LeapsInBounds.Proofs.BookRamseyB3.Tables29

@[expose] public section

/-! An integer certificate for a link of length ten. A position with 11
has one of four types. The row functions at that position are bounded
by linear combinations of the neighbouring column counts. A skew
transfer between two pages is used in the pointwise checks. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29.Ten
open Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

def mask (r : Row) : ℕ := ∑ i ∈ range 10, (r i).toNat * 2^i

def fee (r : Row) : ℤ :=
  match mask r with
  | 808 | 332 => 2
  | 664 | 404 => 1
  | 580 | 548 | 660 => -2
  | 648 | 792 | 676 | 276 | 596 | 396 | 394 | 298 | 170 | 337 | 329 | 281 => -1
  | _ => 0

def kind (r : Row) := 2*(r 4).toNat + (r 6).toNat

def flat (r : Row) : ℤ := if kind r = 2 then -6 else 0

def cf (r : Row) (j : ℕ) : ℤ :=
  match kind r with
  | 0 => [-5,-4,-2,0,0,0,1,1,3,0][j]?.getD 0
  | 1 => [-2,-2,-1,0,0,1,1,0,0,-1][j]?.getD 0
  | 2 => [-1,-1,2,3,0,1,1,0,3,2][j]?.getD 0
  | _ => [-4,-5,0,3,1,1,0,0,0,-2][j]?.getD 0

def credit (r : Row) : ℤ := if kind r = 1 then -8 else -2

def mark (r : Row) (j : ℕ) : ℕ :=
  match kind r with
  | 0 => j
  | 1 => 10 + min j ((10-j)%10)
  | 2 => 20 + min j ((10-j)%10)
  | _ => (10-j)%10

def forward (p q : ℕ) : ℤ :=
  match p,q with
  | 2,8 | 5,25 | 3,7 | 2,22 | 12,22 => -1
  | 8,12 | 3,13 | 2,12 | 3,23 => 2
  | 7,13 => 1
  | 13,23 => -2
  | _,_ => 0

def back (d : ℕ) := (10-d)%10

def swapFee (r t : Row) (d : ℕ) :=
  forward (mark r d) (mark t (back d)) - forward (mark t (back d)) (mark r d)

def move (r t : Row) : ℤ :=
  ∑ d ∈ range 10, (t d*t (d+1)) * swapFee r (turn t d) d

def line (r t : Row) := flat r + ∑ j ∈ range 10, cf r j * t j

def total (r : Row) := ∑ i ∈ range 10,
  (fee (turn r i) - r i*r (i+1) * credit (turn r i))

theorem checked_rows : ∀ k ∈ legal 10,
    let t := bit 10 k
    (-2 + 7*both 10 1 t - both 10 3 t ≤ total t) ∧
      (0 < fee t → gap3 t 9 = 1 ∨ gap3 t 0 = 1) := by
  rw [tab10]
  decide +kernel

theorem checked_columns : ∀ k ∈ legal 10,
    let r := bit 10 k
    r 0 = 1 → r 1 = 1 →
    (6*flat r + ∑ j ∈ range 10, cf r j * limit r j = credit r) ∧
    (∀ j ∈ List.range 10, 0 ≤ cf r j ∨ (j=0 ∨ j=1 ∨ j=2 ∨ j=9)) := by
  rw [tab10]
  decide +kernel

theorem checked_pairs : ∀ k ∈ legal 10,
    let r := bit 10 k
    r 0 = 1 → r 1 = 1 → ∀ l ∈ legal 10,
    let t := bit 10 l
    condition r t → fee t + move r t ≤ line r t := by
  rw [tab10]
  decide +kernel

end LeapsInBounds.Proofs.BookRamseyB3.At29.Ten
