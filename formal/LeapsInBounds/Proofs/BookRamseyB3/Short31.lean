module

public import LeapsInBounds.Proofs.BookRamseyB3.Columns31
public import LeapsInBounds.Proofs.BookRamseyB3.Tables31

@[expose] public section

/-! The short link cycles, up to length eight. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At31.Tour
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
variable {A : Mat} {x : V}

theorem no3 (s : Tour A x 3) : False :=
  s.use_w (by decide) 0 (fun _ => False) (by rw [tab3]; decide +kernel)

theorem no4 (s : Tour A x 4) : False := s.distinct4 0 (s.period 0).symm

theorem no5 (s : Tour A x 5) : False :=
  s.use_w (by decide) 0 (fun _ => False) (by rw [tab5]; decide +kernel)

theorem no6 (s : Tour A x 6) : False :=
  s.use_w (by decide) 0 (fun _ => False) (by rw [tab6]; decide +kernel)

theorem no7 (s : Tour A x 7) : False := by
  have eq := sum_congr (s₁ := pool A x) rfl fun y hy =>
    s.use_row (by decide) 0 hy (fun r => ones 7 r = 3) (by rw [tab7];decide +kernel)
  rw [s.total_ones,sum_const,s.pool_size] at eq
  norm_num at eq

def zeroPair (r : Row) (i : ℕ) := 1-r i-r (i+1)+r i*r (i+1)

theorem no8 (s : Tour A x 8) : False := by
  have we : s.w 0 = s.w 4 := by
    have t := s.use_w (by decide) 0 (fun r => r 4 = 1 ∧ r 5 = 1) (by rw [tab8];decide +kernel)
    exact s.single 4 (s.wp 0) t.1 t.2
  have lower (y : V) (hy : y ∈ pool A x) :
      zeroPair (s.row 0 y) 0 + zeroPair (s.row 0 y) 4 - s.row 0 y 2 * s.row 0 y 3 ≤
      A (s.w 0) y := by
    have t := s.use_row (by decide) 0 hy (fun r =>
      (zeroPair r 0 + zeroPair r 4 - r 2 * r 3 ≤ 0) ∨
      ((zeroPair r 0 + zeroPair r 4 - r 2 * r 3 ≤ 1) ∧
        (r 0 = 0 ∧ r 1 = 0 ∨ r 4 = 0 ∧ r 5 = 0))) (by rw [tab8];decide +kernel)
    rcases t with t | ⟨le,hz⟩
    · have := s.h.binary (s.w 0) y
      omega
    rcases hz with h | h
    · rw [s.forced 0 hy h.1 h.2]
      exact le
    rw [we,s.forced 4 hy h.1 h.2]
    exact le
  have two := (s.face 0).rot s.h
  have eq : common A x (s.w 0) = 5 := by
    -- The two page vertices of a saturated spine use the entire blue budget.
    have d := s.wdeg 0
    have b := blue_pair_red_common 2 12 x (s.w 0) (s.ws 0).ne (mem_pool.mp (s.wp 0)).2
    have t := Diamond.tight s.h two.xi two.xj two.ij (s.ws 0).xp (s.ws 0).ip
      (s.ws 0).ne (mem_pool.mp (s.wp 0)).2 (by rw [two.dx,two.di];decide)
    rw [(s.face 0).dx,d,t] at b
    norm_num at b
    exact b
  have tot := sum_le_sum lower
  simp only [zeroPair,row,zero_add,sum_sub_distrib,sum_add_distrib,sum_const,s.pool_size,
    s.column] at tot
  rw [s.adjacent 0,s.adjacent 4,s.adjacent 2,s.outside,s.wdeg,eq,s.h.symm _ x,
    (mem_pool.mp (s.wp 0)).2] at tot
  norm_num at tot

end LeapsInBounds.Proofs.BookRamseyB3.At31.Tour
