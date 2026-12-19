module

public import LeapsInBounds.Proofs.BookRamseyB3.Columns38

@[expose] public section

/-! A point in the link far enough from both endpoints of a side is
blue to both. Such points missed by the opposite page form an independent set. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38.Tour
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
variable {A : Mat} {x y : V} {n : ℕ} (s : Tour A x n)

theorem distinct (j : ℕ) {a b : ℕ} (ha : a < n) (hb : b < n) (ne : a ≠ b) :
    s.v (j+a) ≠ s.v (j+b) := by
  intro eq
  have pos : 0 < n := by omega
  have per (i : ℕ) : s.v (i%n) = s.v i := by simpa using s.periodic pos 0 i
  have h : j + a ≡ j + b [MOD n] :=
    s.inj _ (Nat.mod_lt _ pos) _ (Nat.mod_lt _ pos) (by rw [per,per,eq])
  have hh := Nat.ModEq.add_left_cancel' j h
  exact ne (by simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hh)

theorem far (j : ℕ) {t : ℕ} (lo : 2 ≤ t) (hi : t+2 ≤ n) :
    A (s.v j) (s.v (j+t)) = 0 := by
  have c := pair_set s.h (s.start (j+(n-1)+1)) (s.start (j+(n-1)))
    ((s.h.symm _ _).trans (s.next (j+(n-1)))) (s.start (j+(n-1)+2))
    (s.next (j+(n-1)+1)) (s.apart (j+(n-1)))
  rw [show j+(n-1)+1=j+n by omega,show j+(n-1)+2=j+1+n by omega,s.period,s.period] at c
  apply (s.h.binary _ _).resolve_right
  intro red
  have m := mem_redCommon.mpr ⟨s.start (j+t),red⟩
  rw [c,mem_insert,mem_singleton] at m
  exact m.elim (s.distinct _ (by omega) (by omega) (by omega))
    (s.distinct _ (by omega) (by omega) (by omega))

theorem in_void (j : ℕ) {t : ℕ} (lo : 3 ≤ t) (hi : t+2 ≤ n)
    (z : s.row j (s.w j) t = 0) :
    s.v (j+t) ∈ Tile.void A (s.v j) (s.v (j+1)) (s.w j) := by
  apply (s.wface j).inside s.h (s.far j (by omega) hi)
  · rw [show j+t=j+1+(t-1) by omega]
    exact s.far _ (by omega) (by omega)
  exact (s.h.symm _ _).trans z

def separated (n : ℕ) (r : Row) : Prop :=
  ∀ i ∈ List.range n, 3 ≤ i → i+3 ≤ n → r i = 0 → r (i+1) = 0 → False

instance (n : ℕ) (r : Row) : Decidable (separated n r) := by unfold separated; infer_instance

theorem gaps (j : ℕ) : separated n (s.row j (s.w j)) := by
  intro i _ lo hi a b
  have u := s.in_void j lo (by omega) a
  have v := s.in_void j (by omega) (by omega) b
  exact (s.wface j).independent s.h u v (by rw [← Nat.add_assoc];exact s.next _)

theorem check_w (hn : 0 < n) (j : ℕ) (P : Row → Prop)
    (test : ∀ k ∈ legal n, bit n k 0 = 1 → bit n k 1 = 1 →
       separated n (bit n k) → P (bit n k)) :
    P (s.row j (s.w j)) :=
  (s.use_w hn j (fun r => separated n r → P r) test) (s.gaps j)

end LeapsInBounds.Proofs.BookRamseyB3.At38.Tour
