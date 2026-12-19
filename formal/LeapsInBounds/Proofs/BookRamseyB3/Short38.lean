module

public import LeapsInBounds.Proofs.BookRamseyB3.Flanks38
public import LeapsInBounds.Proofs.BookRamseyB3.Tables38

@[expose] public section

/-! Eliminate all lengths except 9, 11 and 13. At eight the same page
would have to cover two five-sets meeting in at most one point. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38.Tour
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {A : Mat} {x : V}

theorem no4 (s : Tour A x 4) : False := s.distinct4 0 (s.period 0).symm

theorem no3 (s : Tour A x 3) : False :=
  s.check_w (by decide) 0 (fun _ => False) (by rw [tab3];decide +kernel)

theorem no5 (s : Tour A x 5) : False :=
  s.check_w (by decide) 0 (fun _ => False) (by rw [tab5];decide +kernel)

theorem no6 (s : Tour A x 6) : False :=
  s.check_w (by decide) 0 (fun _ => False) (by rw [tab6];decide +kernel)

theorem no10 (s : Tour A x 10) : False :=
  s.check_w (by decide) 0 (fun _ => False) (by rw [tab10];decide +kernel)

theorem no12 (s : Tour A x 12) : False :=
  s.check_w (by decide) 0 (fun _ => False) (by rw [tab12];decide +kernel)

theorem no7 (s : Tour A x 7) : False := by
  have le := sum_le_sum (s:=pool A x) fun _ hy =>
    s.use_row (by decide) 0 hy (fun r => 3 ≤ ones 7 r) (by rw [tab7];decide +kernel)
  rw [s.total_ones,sum_const,s.pool_size] at le
  norm_num at le

theorem no8 (s : Tour A x 8) : False := by
  have t := s.check_w (by decide) 0 (fun r => r 4 = 1 ∧ r 5 = 1)
    (by rw [tab8];decide +kernel)
  have eq : s.w 0 = s.w 4 := s.single 4 (s.wp 0) t.1 t.2
  let T (i : ℕ) := Tile.void A x (s.v i) (s.v (i+1))
  have part (i : ℕ) (y : V) (hy : y ∈ T i) :
      y ∈ pool A x ∧ A (s.v i) y = 0 ∧ A (s.v (i+1)) y = 0 := by
    obtain ⟨n,b,u,v⟩ := Tile.mem hy
    exact ⟨mem_pool.mpr ⟨n,b⟩,u,v⟩
  have sub : T 0 ∩ T 4 ⊆ {s.w 2} := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    obtain ⟨p,c,d⟩ := part _ _ a
    obtain ⟨_,e,f⟩ := part _ _ b
    have h := s.use_row (by decide) 0 p (fun r => r 0 = 0 → r 1 = 0 →
      r 4 = 0 → r 5 = 0 → r 2 = 1 ∧ r 3 = 1) (by rw [tab8];decide +kernel) c d e f
    exact mem_singleton.mpr (s.single 2 p h.1 h.2)
  have size := card_union_add_card_inter (T 0) (T 4)
  have ct (i : ℕ) : (T i).card = 5 := (s.face i).count s.h
  rw [ct,ct] at size
  have small := card_le_card sub
  rw [card_singleton] at small
  have allin : T 0 ∪ T 4 ⊆ pool A x := by
    intro y hy
    exact (mem_union.mp hy).elim (fun a => (part _ _ a).1) (fun b => (part _ _ b).1)
  have full (y : V) (hy : y ∈ T 0 ∪ T 4) : A (s.w 0) y = 1 := by
    rcases mem_union.mp hy with a|b
    · obtain ⟨p,c,d⟩ := part _ _ a
      exact s.cover 0 p c d
    obtain ⟨p,c,d⟩ := part _ _ b
    rw [eq]
    exact s.cover 4 p c d
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun y => A (s.w 0) y) allin
    (fun y _ _ => by have := s.h.binary (s.w 0) y; omega)
  rw [s.outside,s.wdeg,s.wcommon,s.h.symm,(mem_pool.mp (s.wp 0)).2,
      sum_congr rfl full,sum_const,nsmul_eq_mul,mul_one] at le
  omega

end LeapsInBounds.Proofs.BookRamseyB3.At38.Tour
