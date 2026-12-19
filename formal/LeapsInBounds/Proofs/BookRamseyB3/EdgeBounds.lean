module

public import LeapsInBounds.Proofs.BookRamseyGen.Filter

@[expose] public section

/-!
A local extension of the degree and triangle bounds in Leaps in Bounds.
Distribute the page deficit budget over the red edges by degree.
The transfer term at each red triangle sums to zero over its six orderings.
A heavy edge with two pages needs the four-vertex degree bound as well.
-/

open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (tri_deg_le k4_deg)

namespace LeapsInBounds.Proofs.BookRamseyB3.Edge
variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

/-- The weight of a page or endpoint, capped at the blue page limit. -/
def w (b d : ℤ) : ℤ := 5 * min b d

/-- A strict upper rounding of 20 times the budget per red neighbour. -/
def u (N : ℕ) (b d : ℤ) : ℤ :=
  if d = 0 then -10000 else 20 * beta N 2 b d / d + 1

/-- An upper bound on the sum of the weights of the common red neighbours. -/
def cap (N : ℕ) (b x y c : ℤ) : ℤ :=
  if c = 2 ∧ b + 10 < x + y then
    5 * min (2*b) ((N:ℤ) + 8 - x - y)
  else
    c * w b ((N:ℤ) + 5 - x - y)

/-- There are just three possible counts of pages for each pair of degrees. -/
def scalar (N : ℕ) (b x y c : ℤ) : Prop :=
  u N b x + u N b y + 2 * cap N b x y c ≤ 40 * (2-c) + c * (w b x + w b y)

instance (N : ℕ) (b x y c : ℤ) : Decidable (scalar N b x y c) := by
  unfold scalar
  infer_instance

def check (N : ℕ) (b : ℤ) : Bool :=
  (List.range (N+1)).all fun x =>
    decide (20 * beta N 2 b x < (x:ℤ) * u N b x) &&
    (List.range (N+1)).all fun y =>
      (List.range 3).all fun c => decide (scalar N b x y c)

theorem degree_mem (h : Avoiding 2 b A) (i : Fin N) :
    ∃ x ∈ List.range (N+1), deg A i = (x : ℤ) := by
  have hN := Finset.card_le_univ (redNeighbors A i)
  rw [Fintype.card_fin] at hN
  exact ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hN), (card_redNeighbors h i).symm⟩

theorem page_sum (h : Avoiding 2 b A) (i j : Fin N) (e : A i j = 1) :
    (∑ k, tri A i j k * w b (deg A k)) = ∑ k ∈ redCommon A i j, w b (deg A k) := by
  have eq : redCommon A i j = Finset.univ.filter (fun k => A i k = 1 ∧ A j k = 1) := by
    ext k
    simp
  rw [eq, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro k _
  unfold tri
  rw [e, h.symm k i]
  rcases h.binary i k with hi | hi <;> rcases h.binary j k with hj | hj <;> simp [hi, hj]

theorem page_bound (h : Avoiding 2 b A) (hN : 3 * (b + 10) ≤ 2 * ((N:ℤ) + 5))
    (i j : Fin N) (e : A i j = 1) :
    (∑ k, tri A i j k * w b (deg A k)) ≤ cap N b (deg A i) (deg A j) (common A i j) := by
  rw [page_sum h i j e, ← card_redCommon h i j]
  unfold cap
  split
  · rename_i hp
    have hc : (redCommon A i j).card = 2 := by omega
    obtain ⟨k, l, hkl, hs⟩ := Finset.card_eq_two.mp hc
    obtain ⟨hik, hjk⟩ := (mem_redCommon (i := i) (j := j) (k := k) (A := A)).mp
      (by rw [hs]; simp)
    obtain ⟨hil, hjl⟩ := (mem_redCommon (i := i) (j := j) (k := l) (A := A)).mp
      (by rw [hs]; simp)
    have ee := (common_red_clique h e (by omega)).1 k l hik hjk hil hjl hkl
    have := k4_deg h e hik hil hjk hjl ee
    rw [hs, Finset.sum_pair hkl]
    unfold w
    omega
  · have pt : ∀ k ∈ redCommon A i j, w b (deg A k) ≤ w b ((N:ℤ) + 5 - deg A i - deg A j) := by
      intro k hk
      obtain ⟨hik, hjk⟩ := mem_redCommon.mp hk
      have := tri_deg_le h (by omega) e hjk ((h.symm k i).trans hik)
      unfold w
      omega
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum pt

theorem pair_bound (h : Avoiding 2 b A) (hN : 3 * (b + 10) ≤ 2 * ((N:ℤ) + 5))
    (ok : check N b = true) (i j : Fin N) :
    A i j * (u N b (deg A i) + u N b (deg A j)) +
       2 * (∑ k, tri A i j k * w b (deg A k)) ≤
    40 * deficit 2 b A i j + (∑ k, tri A i j k) * (w b (deg A i) + w b (deg A j)) := by
  rcases h.binary i j with e | e
  · have hz := deficit_nonnegative h i j
    simp only [tri, e, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    omega
  have hb := page_bound h hN i j e
  have t := red_common h i j e
  have hc := h.red_cap i j e
  obtain ⟨x, hx, ex⟩ := degree_mem h i
  obtain ⟨y, hy, ey⟩ := degree_mem h j
  have hz : (redCommon A i j).card ∈ List.range 3 :=
    List.mem_range.mpr (by rw [← card_redCommon h i j] at hc; omega)
  have h1 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok x hx)).2
  have p := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h1 y hy) _ hz)
  change scalar N b x y (redCommon A i j).card at p
  rw [← ex, ← ey, card_redCommon h i j] at p
  unfold scalar at p
  rw [tri_row h i j, e, one_mul, one_mul]
  rw [show 2 - common A i j = deficit 2 b A i j by omega] at p
  omega

/-- The two ends contribute equally to a sum over ordered pairs. -/
theorem ends (a : Fin N → Fin N → ℤ) (ha : ∀ i j, a i j = a j i) (f : Fin N → ℤ) :
    (∑ i, ∑ j, a i j * (f i + f j)) = 2 * (∑ i, ∑ j, a i j * f i) := by
  have sw : (∑ i, ∑ j, a i j * f j) = ∑ i, ∑ j, a i j * f i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [ha i j]
  simp only [mul_add, Finset.sum_add_distrib, sw, two_mul]

/-- Every triangle occurs with each of its vertices as the page equally often. -/
theorem cancel (h : Avoiding 2 b A) (f : Fin N → ℤ) :
    (∑ i, ∑ j, (∑ k, tri A i j k) * (f i + f j)) =
    2 * (∑ i, ∑ j, ∑ k, tri A i j k * f k) := by
  have hsym (i j : Fin N) : (∑ k, tri A i j k) = ∑ k, tri A j i k :=
    Finset.sum_congr rfl (fun k _ => tri_swap h i j k)
  rw [ends (fun i j => ∑ k, tri A i j k) hsym]
  simp only [Finset.sum_mul]
  have eq : (fun i j k => tri A i j k * f i) = (fun i j k => tri A j k i * f i) := by
    funext i j k
    rw [tri_swap h i j k, tri_last h j i k]
  let g := fun i j k => tri A i j k * f k
  have eq' : tripleSum (fun i j k => g j k i) = tripleSum g :=
    (triple_first_second (fun i j k => g i k j)).trans (triple_second_third g)
  change 2 * tripleSum (fun i j k => tri A i j k * f i) = 2 * tripleSum g
  rw [eq, eq']

theorem no_graph (hN : 3 * (b + 10) ≤ 2 * ((N:ℤ) + 5)) (pos : 0 < N)
    (ok : check N b = true) (A : Fin N → Fin N → ℤ) : ¬ Avoiding 2 b A := by
  intro h
  have strict (i : Fin N) : 20 * beta N 2 b (deg A i) < deg A i * u N b (deg A i) := by
    obtain ⟨x, hx, ex⟩ := degree_mem h i
    rw [ex]
    exact of_decide_eq_true ((Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok x hx)).1)
  let inst : NeZero N := ⟨pos.ne'⟩
  have low := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin N))
    (fun i _ => strict i)
  rw [← Finset.mul_sum, ← global_deficit_sum 2 b h.symm] at low
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair_bound h hN ok i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at upper
  have edge : (∑ i, ∑ j, A i j * (u N b (deg A i) + u N b (deg A j))) =
      2 * (∑ i, deg A i * u N b (deg A i)) := by
    rw [ends A h.symm (fun i => u N b (deg A i))]
    simp only [← Finset.sum_mul, deg]
  rw [edge, cancel h (fun i => w b (deg A i))] at upper
  unfold rowDeficit at low
  linarith only [upper, low]

theorem bound {s : ℕ} (hb : (s:ℤ) = b + 1) (hN : 3 * (b + 10) ≤ 2 * ((N:ℤ) + 5))
    (pos : 0 < N) (ok : check N b = true) : UpperBound 3 s N :=
  upperBound_of_no_avoiding (r := 2) (b := b) (by norm_num) hb (no_graph hN pos ok)

end LeapsInBounds.Proofs.BookRamseyB3.Edge
