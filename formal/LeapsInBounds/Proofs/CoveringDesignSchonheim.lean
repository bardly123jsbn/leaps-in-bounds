module

public import LeapsInBounds.Statements.CoveringDesign
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Schönheim bound for covering designs

Schönheim (1964): `C(v, k, t) ≥ ⌈(v / k) C(v - 1, k - 1, t - 1)⌉`. In a
`(v, k, t)` covering design, the blocks through a point `x`, with `x` removed,
form a `(v - 1, k - 1, t - 1)` covering design of the other points, so every
point lies in at least `C(v - 1, k - 1, t - 1)` blocks. Counting the pairs of a
point and a block through it, `k` times the number of blocks is at least `v`
times that. Iterating gives the bound `schonheim v k t` below, which is the
best lower bound known for the constants proved here.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoveringDesignSchonheim

open LeapsInBounds.CoveringDesign Finset

/-- The iterated Schönheim bound: `1` for `t = 0`, and otherwise
`⌈(v / k) · schonheim (v - 1) (k - 1) (t - 1)⌉`. -/
def schonheim : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | v, k, t + 1 => (v * schonheim (v - 1) (k - 1) t + k - 1) / k

/-- The Schönheim bound for covering designs of a set `S`, in any type: a set
of `k`-element subsets of `S` such that every `t`-element subset of `S` lies
in one of them has at least `schonheim |S| k t` members. -/
theorem schonheim_le {α : Type*} [DecidableEq α] :
    ∀ (t v k : ℕ) (S : Finset α) (B : Finset (Finset α)), S.card = v →
      (∀ b ∈ B, b ⊆ S ∧ b.card = k) → (∀ T ⊆ S, T.card = t → ∃ b ∈ B, T ⊆ b) →
      schonheim v k t ≤ B.card
  | 0, v, k, S, B, _, _, hcov => by
    obtain ⟨b, hb, -⟩ := hcov ∅ (empty_subset _) rfl
    simpa [schonheim] using Finset.card_pos.mpr ⟨b, hb⟩
  | t + 1, v, k, S, B, hS, hB, hcov => by
    -- Every point lies in at least `schonheim (v - 1) (k - 1) t` blocks
    have hdeg : ∀ x ∈ S, schonheim (v - 1) (k - 1) t ≤ (B.filter (x ∈ ·)).card := by
      intro x hx
      refine (schonheim_le t (v - 1) (k - 1) (S.erase x)
        ((B.filter (x ∈ ·)).image (·.erase x)) ?_ ?_ ?_).trans card_image_le
      · rw [card_erase_of_mem hx, hS]
      · intro b' hb'
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
        obtain ⟨hbB, hxb⟩ := mem_filter.mp hb
        exact ⟨erase_subset_erase x (hB b hbB).1, by rw [card_erase_of_mem hxb, (hB b hbB).2]⟩
      · intro T hT hTc
        have hxT : x ∉ T := fun h => by simpa using hT h
        obtain ⟨b, hb, hTb⟩ := hcov (insert x T)
          (insert_subset hx (hT.trans (erase_subset x S)))
          (by rw [card_insert_of_notMem hxT, hTc])
        refine ⟨b.erase x, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hTb (mem_insert_self x T)⟩, rfl⟩, ?_⟩
        intro y hy
        exact mem_erase.mpr ⟨fun h => hxT (h ▸ hy), hTb (mem_insert_of_mem hy)⟩
    -- Counting pairs of a point and a block through it
    have hsum : ∑ x ∈ S, (B.filter (x ∈ ·)).card = k * B.card := by
      calc ∑ x ∈ S, (B.filter (x ∈ ·)).card
          = ∑ x ∈ S, ∑ b ∈ B, if x ∈ b then 1 else 0 := by simp only [card_filter]
        _ = ∑ b ∈ B, ∑ x ∈ S, if x ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ B, k := sum_congr rfl fun b hb => by
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hB b hb).1, (hB b hb).2]
        _ = k * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hle : v * schonheim (v - 1) (k - 1) t ≤ k * B.card := by
      have h := sum_le_sum hdeg
      rwa [sum_const, smul_eq_mul, hS, hsum] at h
    show (v * schonheim (v - 1) (k - 1) t + k - 1) / k ≤ B.card
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.div_le_iff_le_mul_add_pred hk]
      generalize v * schonheim (v - 1) (k - 1) t = a at hle ⊢
      generalize k * B.card = c at hle ⊢
      omega

/-- A lower bound on `C(v, k, t)` from the Schönheim bound. -/
theorem lowerBound_of_le_schonheim {v k t m : ℕ} (h : m ≤ schonheim v k t) :
    LowerBound v k t m := fun B hB =>
  h.trans (schonheim_le t v k univ B (by simp) (fun b hb => ⟨subset_univ b, hB.1 b hb⟩)
    fun T _ hT => hB.2 T hT)

theorem lower_4_3_2 : LowerBound 4 3 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_5_3_2 : LowerBound 5 3 2 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_5_4_2 : LowerBound 5 4 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_5_4_3 : LowerBound 5 4 3 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_6_3_2 : LowerBound 6 3 2 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_6_4_2 : LowerBound 6 4 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_6_4_3 : LowerBound 6 4 3 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_6_5_2 : LowerBound 6 5 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_6_5_3 : LowerBound 6 5 3 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_6_5_4 : LowerBound 6 5 4 5 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_7_3_2 : LowerBound 7 3 2 7 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_7_5_2 : LowerBound 7 5 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_7_5_3 : LowerBound 7 5 3 5 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_7_5_4 : LowerBound 7 5 4 9 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_7_6_2 : LowerBound 7 6 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_7_6_3 : LowerBound 7 6 3 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_7_6_4 : LowerBound 7 6 4 5 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_7_6_5 : LowerBound 7 6 5 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_3_2 : LowerBound 8 3 2 11 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_4_2 : LowerBound 8 4 2 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_4_3 : LowerBound 8 4 3 14 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_5_2 : LowerBound 8 5 2 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_6_2 : LowerBound 8 6 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_6_3 : LowerBound 8 6 3 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_6_4 : LowerBound 8 6 4 7 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_6_5 : LowerBound 8 6 5 12 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_7_2 : LowerBound 8 7 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_7_3 : LowerBound 8 7 3 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_7_4 : LowerBound 8 7 4 5 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_7_5 : LowerBound 8 7 5 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_8_7_6 : LowerBound 8 7 6 7 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_3_2 : LowerBound 9 3 2 12 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_4_3 : LowerBound 9 4 3 25 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_6_2 : LowerBound 9 6 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_7_2 : LowerBound 9 7 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_7_3 : LowerBound 9 7 3 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_7_4 : LowerBound 9 7 4 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_7_5 : LowerBound 9 7 5 9 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_7_6 : LowerBound 9 7 6 16 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_8_2 : LowerBound 9 8 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_8_3 : LowerBound 9 8 3 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_8_4 : LowerBound 9 8 4 5 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_8_5 : LowerBound 9 8 5 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_8_6 : LowerBound 9 8 6 7 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_9_8_7 : LowerBound 9 8 7 8 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_3_2 : LowerBound 10 3 2 17 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_4_3 : LowerBound 10 4 3 30 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_5_2 : LowerBound 10 5 2 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_6_2 : LowerBound 10 6 2 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_7_2 : LowerBound 10 7 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_8_2 : LowerBound 10 8 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_8_3 : LowerBound 10 8 3 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_8_4 : LowerBound 10 8 4 5 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_8_5 : LowerBound 10 8 5 8 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_8_6 : LowerBound 10 8 6 12 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_10_8_7 : LowerBound 10 8 7 20 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_3_2 : LowerBound 11 3 2 19 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_4_2 : LowerBound 11 4 2 11 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_4_3 : LowerBound 11 4 3 47 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_5_2 : LowerBound 11 5 2 7 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_5_4 : LowerBound 11 5 4 66 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_6_3 : LowerBound 11 6 3 11 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_7_2 : LowerBound 11 7 2 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_8_2 : LowerBound 11 8 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_11_8_3 : LowerBound 11 8 3 5 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_12_3_2 : LowerBound 12 3 2 24 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_12_4_2 : LowerBound 12 4 2 12 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_12_4_3 : LowerBound 12 4 3 57 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_12_5_4 : LowerBound 12 5 4 113 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_12_6_2 : LowerBound 12 6 2 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_12_6_5 : LowerBound 12 6 5 132 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_12_8_2 : LowerBound 12 8 2 3 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_12_8_3 : LowerBound 12 8 3 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_13_3_2 : LowerBound 13 3 2 26 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_13_4_2 : LowerBound 13 4 2 13 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_13_4_3 : LowerBound 13 4 3 78 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_13_5_4 : LowerBound 13 5 4 149 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_13_6_2 : LowerBound 13 6 2 7 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_13_6_5 : LowerBound 13 6 5 245 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_13_8_2 : LowerBound 13 8 2 4 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_3_2 : LowerBound 14 3 2 33 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_4_2 : LowerBound 14 4 2 18 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_4_3 : LowerBound 14 4 3 91 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_5_2 : LowerBound 14 5 2 12 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_5_3 : LowerBound 14 5 3 37 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_5_4 : LowerBound 14 5 4 219 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_6_2 : LowerBound 14 6 2 7 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_6_5 : LowerBound 14 6 5 348 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_7_2 : LowerBound 14 7 2 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_7_5 : LowerBound 14 7 5 118 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_14_7_6 : LowerBound 14 7 6 490 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_3_2 : LowerBound 15 3 2 35 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_4_2 : LowerBound 15 4 2 19 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_4_3 : LowerBound 15 4 3 124 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_5_3 : LowerBound 15 5 3 54 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_6_3 : LowerBound 15 6 3 30 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_6_4 : LowerBound 15 6 4 93 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_6_5 : LowerBound 15 6 5 548 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_7_2 : LowerBound 15 7 2 7 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_7_3 : LowerBound 15 7 3 15 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_7_5 : LowerBound 15 7 5 161 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_7_6 : LowerBound 15 7 6 746 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_8_6 : LowerBound 15 8 6 222 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_15_8_7 : LowerBound 15 8 7 919 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_3_2 : LowerBound 16 3 2 43 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_4_2 : LowerBound 16 4 2 20 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_4_3 : LowerBound 16 4 3 140 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_5_3 : LowerBound 16 5 3 61 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_5_4 : LowerBound 16 5 4 397 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_6_4 : LowerBound 16 6 4 144 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_7_4 : LowerBound 16 7 4 69 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_7_5 : LowerBound 16 7 5 213 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_7_6 : LowerBound 16 7 6 1253 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_8_2 : LowerBound 16 8 2 6 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_8_3 : LowerBound 16 8 3 14 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_8_4 : LowerBound 16 8 4 30 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_8_6 : LowerBound 16 8 6 322 :=
  lowerBound_of_le_schonheim (by decide)

theorem lower_16_8_7 : LowerBound 16 8 7 1492 :=
  lowerBound_of_le_schonheim (by decide)

end LeapsInBounds.Proofs.CoveringDesignSchonheim
