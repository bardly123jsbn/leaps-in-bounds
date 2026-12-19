module

public import LeapsInBounds.Proofs.BookRamseyB3.Continue38

@[expose] public section

/-! Walking along the ordinary faces through x without backtracking
gives a periodic walk in the red neighbourhood of x, of period at most 13. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

variable {A : Mat} {x i j : V}

structure Tour (A : Mat) (x : V) (n : ℕ) where
  h : Avoiding 2 16 A
  v : ℕ → V
  face : ∀ k, Tile A x (v k) (v (k+1))
  apart : ∀ k, v k ≠ v (k+2)
  period : ∀ k, v (k+n) = v k
  inj : ∀ i < n, ∀ j < n, v i = v j → i = j

theorem walk (h : Avoiding 2 16 A) (g : Tile A x i j) :
    ∃ f : ℕ → V, (∀ k, Tile A x (f k) (f (k+1))) ∧ ∀ k, f k ≠ f (k+2) := by
  let T := {p : V × V // Tile A x p.1 p.2}
  have next (p : T) : ∃ q : T, q.val.1 = p.val.2 ∧ p.val.1 ≠ q.val.2 := by
    have a := p.property.swap h
    obtain ⟨z,hz⟩ := a.other h
    exact ⟨⟨(p.val.2,z),a.rotate_other h hz⟩,rfl,hz.ne⟩
  choose G e w using next
  let F : ℕ → T := Nat.rec ⟨(i,j),g⟩ (fun _ p => G p)
  have step (k : ℕ) : (F (k+1)).val.1 = (F k).val.2 := e (F k)
  refine ⟨fun k => (F k).val.1,fun k => ?_,fun k => ?_⟩
  · dsimp only
    rw [step]
    exact (F k).property
  dsimp only
  change (F k).val.1 ≠ (F (k+1+1)).val.1
  rw [step (k+1)]
  exact w (F k)

theorem short_tour (h : Avoiding 2 16 A) (g : Tile A x i j) :
    ∃ n : ℕ, 3 ≤ n ∧ n ≤ 13 ∧ Nonempty (Tour A x n) := by
  classical
  obtain ⟨f,e,w⟩ := walk h g
  have red (k : ℕ) : A x (f k) = 1 := (e k).xi
  have edge (k : ℕ) : A (f k) (f (k+1)) = 1 := (e k).ij
  have back (k : ℕ) : A (f (k+1)) (f k) = 1 := (h.symm _ _).trans (edge k)
  let P (b : ℕ) := ∃ a < b, f b = f a
  have repeatEx : ∃ b, P b ∧ b ≤ 13 := by
    let G : Fin 14 → ↥(redNeighbors A x) := fun k =>
      ⟨f k.val,mem_redNeighbors.mpr (red k.val)⟩
    have not_inj : ¬ Function.Injective G := by
      intro inj
      have ct := Fintype.card_le_of_injective G inj
      rw [Fintype.card_fin,Fintype.card_coe] at ct
      have d := card_redNeighbors h x
      rw [g.dx] at d
      omega
    unfold Function.Injective at not_inj
    push Not at not_inj
    obtain ⟨a,b,eq,ne⟩ := not_inj
    have he : f a.val = f b.val := congrArg Subtype.val eq
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨b,⟨a,lt,he.symm⟩,by omega⟩
    exact ⟨a,⟨b,gt,he⟩,by omega⟩
  let n := Nat.find repeatEx
  obtain ⟨⟨a,lt,ha⟩,le⟩ := show P n ∧ n ≤ 13 from Nat.find_spec repeatEx
  have unique {c d : ℕ} (hc : c < n) (hd : d < n) (eq : f c = f d) : c = d := by
    rcases lt_trichotomy c d with l | m | r
    · exact False.elim ((Nat.find_min repeatEx hd) ⟨⟨c,l,eq.symm⟩,by omega⟩)
    · exact m
    exact False.elim ((Nat.find_min repeatEx hc) ⟨⟨d,r,eq⟩,by omega⟩)
  have far : a+3 ≤ n := by
    have n1 := red_ne h (edge a)
    have n2 := w a
    by_contra! bad
    rcases (show n=a+1 ∨ n=a+2 by omega) with r | r <;> rw [r] at ha
    · exact n1 ha.symm
    · exact n2 ha.symm
  have prev : A (f a) (f (n-1)) = 1 := by
    have b := back (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),ha] at b
    exact b
  have diff : f (a+1) ≠ f (n-1) := fun eq => by
    have := unique (c := a+1) (d := n-1) (by omega) (by omega) eq
    omega
  have match1 : f (n+1) = f (a+1) := by
    have t := edge n
    rw [ha] at t
    rcases two_only h (red a) (red (a+1)) (edge a) (red (n-1)) prev diff (red _) t with z | z
    · exact z
    have u := w (n-1)
    rw [show n-1+2=n+1 by omega] at u
    exact False.elim (u z.symm)
  have same (k : ℕ) : f (n+k) = f (a+k) ∧ f (n+k+1) = f (a+k+1) := by
    induction k with
    | zero => exact ⟨ha,match1⟩
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc a k 1]
      refine ⟨ih.2,?_⟩
      have t := edge (n+k+1)
      rw [ih.2] at t
      rcases two_only h (red (a+k+1)) (red _) (back (a+k)) (red _) (edge (a+k+1))
        (w (a+k)) (red _) t with r | r
      · exact False.elim (w (n+k) (ih.1.trans r.symm))
      exact r
  refine ⟨n-a,by omega,by omega,⟨h,fun k => f (a+k),?_,?_,?_,?_⟩⟩
  · intro k
    rw [← Nat.add_assoc]
    exact e (a+k)
  · intro k
    rw [← Nat.add_assoc]
    exact w (a+k)
  · intro k
    rw [show a+(k+(n-a))=n+k by omega]
    exact (same k).1

  · intro k hk l hl eq
    have := unique (c := a+k) (d := a+l) (by omega) (by omega) eq
    omega

end LeapsInBounds.Proofs.BookRamseyB3.At38
