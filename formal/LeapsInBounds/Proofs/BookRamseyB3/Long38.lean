module

public import LeapsInBounds.Proofs.BookRamseyB3.Short38

@[expose] public section

/-! The other page on (v_j,w_j) is adjacent to w_{j+1}. They have
two forced common neighbours. A longer cycle would give them a third. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38.Tour
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {A : Mat} {x : V} {n : ℕ} (s : Tour A x n)

theorem second (j : ℕ) (hn : 9 ≤ n) (b : s.row j (s.w j) 3 = 0) :
    ∃ p, A (s.w (j+1)) p = 1 ∧
      ∀ y ∈ Tile.void A (s.v j) (s.v (j+1)) (s.w j), A p y = 1 := by
  have f := s.wface j
  obtain ⟨p,hp⟩ := (f.swap s.h).other s.h
  have opp : Other A (s.v j) (s.v (j+1)) (s.w j) x :=
    ⟨(s.h.symm _ _).trans (s.start j),(s.h.symm _ _).trans (s.start _),(s.ws j).ne.symm⟩
  have neq : x ≠ p := by
    rintro rfl
    exact f.plain _ hp.xp opp.ip hp.ip
  have poolp := mem_pool.mpr ⟨neq,(f.pair s.h opp hp).blue⟩
  have cov := ((f.swap s.h).data s.h hp).2
  rw [f.flip s.h] at cov
  have r := cov _ (s.in_void j (by decide) (by omega) b)
  have t := s.flank j poolp hp.xp ((s.h.symm _ _).trans r)
  exact ⟨p,s.cover (j+1) poolp t.1 t.2,cov⟩

def marks (r : Row) : Prop :=
  r 3 = 0 ∧ r 4 = 1 ∧ r 5 = 0 ∧ r 6 = 1 ∧ r 7 = 0

instance (r : Row) : Decidable (marks r) := by unfold marks;infer_instance

theorem fence (hn : 9 ≤ n) (shape : ∀ j, marks (s.row j (s.w j))) (j : ℕ) :
    ∀ y ∈ Tile.void A (s.v j) (s.v (j+1)) (s.w j), A (s.w (j+1)) y = 1 →
      y = s.v (j+5) ∨ y = s.v (j+7) := by
  obtain ⟨p,wp,cov⟩ := s.second j hn (shape j).1
  have a := cov _ (s.in_void j (by decide) (by omega) (shape j).2.2.1)
  have b := cov _ (s.in_void j (by decide) (by omega) (shape j).2.2.2.2)
  have c : A (s.w (j+1)) (s.v (j+5)) = 1 :=
    (s.h.symm _ _).trans (shape (j+1)).2.1
  have d : A (s.w (j+1)) (s.v (j+7)) = 1 :=
    (s.h.symm _ _).trans (shape (j+1)).2.2.2.1
  intro y hy r
  exact two_only s.h wp c a d b (s.distinct j (by omega) (by omega) (by decide)) r (cov y hy)

def longMarks (r : Row) : Prop := marks r ∧ r 8 = 1 ∧ r 9 = 0
instance (r : Row) : Decidable (longMarks r) := by unfold longMarks;infer_instance

theorem too_long (hn : 11 ≤ n) (shape : ∀ j, longMarks (s.row j (s.w j))) : False := by
  have m := s.in_void 0 (by decide) (by omega) (shape 0).2.2
  have a : A (s.w (0+1)) (s.v (0+9)) = 1 := (s.h.symm _ _).trans (shape 1).2.1
  exact (s.fence (by omega) (fun j => (shape j).1) 0 _ m a).elim
    (s.distinct _ (by omega) (by omega) (by decide))
    (s.distinct _ (by omega) (by omega) (by decide))

theorem no11 (t : Tour A x 11) : False :=
  t.too_long (by decide) fun j => t.check_w (by decide) j longMarks (by rw [tab11];decide +kernel)

theorem no13 (t : Tour A x 13) : False :=
  t.too_long (by decide) fun j => t.check_w (by decide) j longMarks (by rw [tab13];decide +kernel)

end LeapsInBounds.Proofs.BookRamseyB3.At38.Tour
