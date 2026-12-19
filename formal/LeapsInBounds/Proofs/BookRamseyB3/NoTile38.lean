module

public import LeapsInBounds.Proofs.BookRamseyB3.Long38

@[expose] public section

/-! In a nine-cycle, a neighbour of x outside the cycle which sees
w_{j+1} must also see w_j. This gives w₂ and w₀ too many common neighbours. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {A : Mat} {x i j : V}

namespace Tour
variable (s : Tour A x 9)
abbrev rim := (range 9).image s.v

theorem in_rim (k : ℕ) : s.v k ∈ s.rim :=
  mem_image.mpr ⟨k%9,mem_range.mpr (by omega),by simpa using s.periodic (by decide) 0 k⟩

theorem shape9 (k : ℕ) : marks (s.row k (s.w k)) :=
  s.check_w (by decide) k marks (by rw [tab9];decide +kernel)

theorem move_back (k : ℕ) {y : V} (xy : A x y = 1) (out : y ∉ s.rim)
    (r : A (s.w (k+1)) y = 1) : A (s.w k) y = 1 := by
  have blue (j : ℕ) : A (s.v j) y = 0 := by
    have c := pair_set s.h (s.start (j+8+1)) (s.start (j+8)) ((s.h.symm _ _).trans (s.next (j+8)))
      (s.start (j+8+2)) (s.next (j+8+1)) (s.apart (j+8))
    rw [s.period] at c
    apply (s.h.binary _ _).resolve_right
    intro a
    have m := mem_redCommon.mpr ⟨xy,a⟩
    rw [c,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> exact out (s.in_rim _)
  apply (s.h.binary _ _).resolve_left
  intro a
  have m := (s.wface k).inside s.h (blue k) (blue (k+1)) a
  rcases s.fence (by decide) s.shape9 k y m r with rfl|rfl <;> exact out (s.in_rim _)

include s in
theorem no9 : False := by
  let S := redCommon A x (s.w 2)
  have size : S.card = 6 := by
    have c := card_redCommon s.h x (s.w 2)
    rw [s.wcommon] at c
    unfold S
    omega
  have low : (S \ s.rim).card ≥ 2 := by
    have ct : ((s.rim ∩ S).card:ℤ) = ones 9 (s.row 0 (s.w 2)) := by
      have eq (z : V) (hz : z ∈ s.rim) :
          (if z ∈ S then 1 else 0 : ℤ) = A z (s.w 2) := by
        have d := mem_redNeighbors.mp (s.sub_cycle hz)
        rw [s.h.symm]
        rcases s.h.binary (s.w 2) z with a|a <;> simp [S,d,a]
      rw [← filter_mem_eq_inter,← sum_boole, sum_congr rfl eq, s.cycle_sum]
      simp [ones,row]
    have eq := s.use_row (by decide) 0 (s.wp 2)
      (fun r => r 2 = 1 → r 3 = 1 → ones 9 r ≤ 4)
      (by rw [tab9];decide +kernel) (s.ws 2).xp (s.ws 2).ip
    rw [card_sdiff]
    omega
  have ww : A (s.w 2) (s.w 0) = 1 :=
    s.cover 2 (s.wp 0) (s.triple 0 (s.wp 0) (s.ws 0).xp (s.ws 0).ip) (s.shape9 0).1
  have sub : insert (s.v 6) (S \ s.rim) ⊆ redCommon A (s.w 2) (s.w 0) := by
    intro y hy
    apply mem_redCommon.mpr
    rcases mem_insert.mp hy with rfl | m
    · exact ⟨(s.h.symm _ _).trans (s.shape9 2).2.1,(s.h.symm _ _).trans (s.shape9 0).2.2.2.1⟩
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    obtain ⟨u,v⟩ := mem_redCommon.mp a
    exact ⟨v,s.move_back 0 u b (s.move_back 1 u b v)⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (fun t => (mem_sdiff.mp t).2 (s.in_rim 6))] at le
  have := card_redCommon s.h (s.w 2) (s.w 0)
  have := s.h.red_cap _ _ ww
  omega

end Tour

theorem no_tile (h : Avoiding 2 16 A) (f : Tile A x i j) : False := by
  obtain ⟨n,lo,hi,⟨s⟩⟩ := short_tour h f
  interval_cases n
  · exact s.no3
  · exact s.no4
  · exact s.no5
  · exact s.no6
  · exact s.no7
  · exact s.no8
  · exact s.no9
  · exact s.no10
  · exact s.no11
  · exact s.no12
  · exact s.no13

end LeapsInBounds.Proofs.BookRamseyB3.At38
