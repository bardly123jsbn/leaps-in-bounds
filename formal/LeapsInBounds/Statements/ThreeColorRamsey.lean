module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Embedding

/-!
# Three-color Ramsey numbers

Formal statements of bounds on the three-color Ramsey number `R(r, s, t)`:
the smallest `n` such that every coloring of the edges of the complete graph
`K_n` with colors `0`, `1` and `2` has a `K_r` in color `0`, a `K_s` in color
`1` or a `K_t` in color `2`.

A certificate for `three-color-ramsey-{r}-{s}-{t}` with lower bound `n` must
prove `LowerBound r s t n`, and one with upper bound `n` must prove
`UpperBound r s t n`.

An edge coloring of `K_n` is a function `c : Fin n → Fin n → Fin 3`, where the
edge between `a < b` has color `c a b`. Only the values with `a < b` matter.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.ThreeColorRamsey

/-- The edge coloring `c` of `K_n` has a complete subgraph on `k` vertices
whose edges all have color `i`. -/
def HasMonoClique (n : ℕ) (c : Fin n → Fin n → Fin 3) (i : Fin 3) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → c a b = i

/-- `R(r, s, t) ≥ n`: some coloring of the edges of `K_{n - 1}` with three
colors has no `K_r` in color `0`, no `K_s` in color `1` and no `K_t` in
color `2`. -/
def LowerBound (r s t n : ℕ) : Prop :=
  ∃ c : Fin (n - 1) → Fin (n - 1) → Fin 3,
    ¬ HasMonoClique (n - 1) c 0 r ∧ ¬ HasMonoClique (n - 1) c 1 s ∧ ¬ HasMonoClique (n - 1) c 2 t

/-- `R(r, s, t) ≤ n`: every coloring of the edges of `K_n` with three colors
has a `K_r` in color `0`, a `K_s` in color `1` or a `K_t` in color `2`. -/
def UpperBound (r s t n : ℕ) : Prop :=
  ∀ c : Fin n → Fin n → Fin 3,
    HasMonoClique n c 0 r ∨ HasMonoClique n c 1 s ∨ HasMonoClique n c 2 t

/-- A monochromatic clique in the coloring restricted to the first `n`
vertices is one in the whole coloring. -/
theorem HasMonoClique.of_castLE {n m : ℕ} (hle : n ≤ m) {c : Fin m → Fin m → Fin 3}
    {i : Fin 3} {k : ℕ} (h : HasMonoClique n (fun x y => c (Fin.castLE hle x) (Fin.castLE hle y)) i k) :
    HasMonoClique m c i k := by
  obtain ⟨S, hcard, hS⟩ := h
  refine ⟨S.map (Fin.castLEEmb hle), by rw [Finset.card_map, hcard], ?_⟩
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
  exact hS a' ha' b' hb' hab

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {r s t m n : ℕ} (hl : LowerBound r s t m)
    (hu : UpperBound r s t n) : m ≤ n := by
  by_contra h
  obtain ⟨c, hr, hs, ht⟩ := hl
  have hle : n ≤ m - 1 := by omega
  rcases hu (fun x y => c (Fin.castLE hle x) (Fin.castLE hle y)) with h' | h' | h'
  · exact hr h'.of_castLE
  · exact hs h'.of_castLE
  · exact ht h'.of_castLE

end LeapsInBounds.ThreeColorRamsey
