module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Covering designs

Formal statements of bounds on the covering number `C(v, k, t)`: the fewest
`k`-element subsets (blocks) of `{0, …, v - 1}` such that every `t`-element
subset lies in at least one block.

A certificate for `covering-design-{v}-{k}-{t}` with lower bound `m` must
prove `LowerBound v k t m`, and one with upper bound `m` must prove
`UpperBound v k t m`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.CoveringDesign

/-- `B` is a `(v, k, t)` covering design: a set of `k`-element subsets of
`Fin v` such that every `t`-element subset of `Fin v` lies in one of them. -/
def IsCovering (v k t : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  (∀ b ∈ B, b.card = k) ∧ ∀ T : Finset (Fin v), T.card = t → ∃ b ∈ B, T ⊆ b

/-- `C(v, k, t) ≥ m`: every `(v, k, t)` covering design has at least `m`
blocks. -/
def LowerBound (v k t m : ℕ) : Prop :=
  ∀ B : Finset (Finset (Fin v)), IsCovering v k t B → m ≤ B.card

/-- `C(v, k, t) ≤ m`: some `(v, k, t)` covering design has at most `m`
blocks. -/
def UpperBound (v k t m : ℕ) : Prop :=
  ∃ B : Finset (Finset (Fin v)), IsCovering v k t B ∧ B.card ≤ m

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {v k t m l : ℕ} (hm : LowerBound v k t m)
    (hl : UpperBound v k t l) : m ≤ l := by
  obtain ⟨B, hB, hl'⟩ := hl
  exact (hm B hB).trans hl'

end LeapsInBounds.CoveringDesign
