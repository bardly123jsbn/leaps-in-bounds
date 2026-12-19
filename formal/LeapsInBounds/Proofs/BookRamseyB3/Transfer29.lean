module

public import LeapsInBounds.Proofs.BookRamseyB3.Fees29

@[expose] public section

/-! Sum the correction on every page pair in both directions. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29.Tour
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyB3.At29.Ten
open Finset
set_option maxHeartbeats 2000000

variable {A : Mat} {x : V} (s : Tour A x 10)

noncomputable def atPage (k : ℕ) := s.row k (s.w k)

theorem extract (k : ℕ) (g : V → ℤ) :
    (∑ y ∈ pool A x, A (s.v k) y * A (s.v (k+1)) y * g y) = g (s.w k) := by
  apply sum_eq_single_of_mem _ (s.wp k) _ |>.trans
  · rw [(s.ws k).xp,(s.ws k).ip,one_mul,one_mul]
  intro z hz e
  rcases s.h.binary (s.v k) z with a | a
  · simp [a]
  rw [(s.h.binary (s.v (k+1)) z).resolve_right (fun b => e (s.single k hz a b)),mul_zero,zero_mul]

noncomputable def transfer (k d : ℕ) :=
  A (s.w k) (s.w (k+d)) * swapFee (s.atPage k) (s.atPage (k+d)) d

theorem as_transfer (k : ℕ) :
    (∑ y ∈ pool A x, A (s.w k) y * move (s.atPage k) (s.row k y)) =
    ∑ d ∈ range 10, s.transfer k d := by
  simp only [move,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  let g := fun y => A (s.w k) y * swapFee (s.atPage k) (s.row (k+d) y) d
  refine Eq.trans ?_ (s.extract (k+d) g)
  apply sum_congr rfl
  intro y _
  rw [s.row_turn]
  simp only [g,row,add_assoc]
  ring

theorem move_sum :
    (∑ k ∈ range 10, ∑ y ∈ pool A x, A (s.w k) y * move (s.atPage k) (s.row k y)) = 0 := by
  simp only [s.as_transfer]
  let B := (range 10) ×ˢ (range 10)
  let flip := fun p : ℕ × ℕ => ((p.1+p.2)%10,back p.2)
  let g := fun p : ℕ × ℕ => s.transfer p.1 p.2
  have maps (p : ℕ × ℕ) (_ : p ∈ B) : flip p ∈ B := by
    simp [B,flip,back,Nat.mod_lt _ (by decide : 0 < 10)]
  have inv (p : ℕ × ℕ) (hp : p ∈ B) : flip (flip p) = p := by
    obtain ⟨i,j⟩ := p
    simp [B] at hp
    simp only [flip,back,Prod.mk.injEq]
    constructor <;> omega
  have skew (p : ℕ × ℕ) (hp : p ∈ B) : g p = -g (flip p) := by
    have wp (q : ℕ × ℕ) (hq : q ∈ B) : s.w (flip q).1 = s.w (q.1+q.2) := by
      have v : q.1 < 10 := mem_range.mp (mem_product.mp hq).1
      have w : q.2 < 10 := mem_range.mp (mem_product.mp hq).2
      dsimp [flip]
      by_cases a : q.1+q.2 < 10
      · rw [Nat.mod_eq_of_lt a]
      have e : q.1+q.2 = (q.1+q.2)%10 + 10 := by omega
      exact (s.wpers _).symm.trans (congrArg s.w e.symm)
    have ep (q : ℕ × ℕ) (hq : q ∈ B) : s.atPage (flip q).1 = s.atPage (q.1+q.2) := by
      unfold atPage
      rw [wp q hq]
      funext j
      simp only [row,flip]
      have t := s.periodic (by decide) j (q.1+q.2)
      rw [add_comm _ j,t,add_comm j]
    have w := wp (flip p) (maps p hp)
    have e := ep (flip p) (maps p hp)
    rw [inv p hp] at w e
    change s.transfer p.1 p.2 = - s.transfer (flip p).1 (flip p).2
    unfold transfer swapFee
    rw [wp p hp,ep p hp,← w,← e,
      show back (flip p).2 = p.2 from congrArg Prod.snd (inv p hp),
      show (flip p).2 = back p.2 from rfl,s.h.symm (s.w (p.1+p.2)) (s.w p.1)]
    ring
  have eq : (∑ p ∈ B, g p) = ∑ p ∈ B, - g p :=
    sum_nbij' flip flip maps maps inv inv skew
  rw [sum_neg_distrib] at eq
  have zero : ∑ p ∈ B, g p = 0 := by omega
  rw [show B = (range 10) ×ˢ (range 10) from rfl,sum_product] at zero
  exact zero

end LeapsInBounds.Proofs.BookRamseyB3.At29.Tour
