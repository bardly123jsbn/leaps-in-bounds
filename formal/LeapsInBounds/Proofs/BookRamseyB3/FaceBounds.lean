module

public import LeapsInBounds.Proofs.BookRamseyB3.Bare
public import LeapsInBounds.Proofs.BookRamseyB3.Diamond

@[expose] public section

/-!
Charge the unused page budget to vertices, then to edges and triangles.
A red edge without a triangle has fixed weight 100 at each end. Other
ends receive weight u(d). Contributions cancel across the two faces of
a tetrahedron that meet at each of its edges.
-/

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (k4_deg)
open LeapsInBounds.Proofs.BookRamseyB3.Bare
namespace LeapsInBounds.Proofs.BookRamseyB3.Faces

variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

def part (u : ℤ → ℤ) (x y c : ℤ) : ℤ := 2 * (3-c) * (u x + u y - 100*(2-c))

def safe (N : ℕ) (b x y z a t c : ℤ) : Prop :=
  x+y = b+10 → x+z = b+10 → a = 2 → t = 2 → c = 2 →
    (N:ℤ)+7-x-y-z ≤ max 2 (y+z-((N:ℤ)-2-b))

theorem safe_side (h : Avoiding 2 b A) {i j k : Fin N}
    (a : A i j = 1) (e : A j k = 1) (c : A k i = 1)
    (no : ∀ l, A i l = 1 → A j l = 1 → A k l = 1 → False) :
    safe N b (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  intro ij ik ca ct cc
  rw [Diamond.comm h] at cc
  exact Diamond.corner h a e c no ij ik ca cc ct

structure Certificate (N : ℕ) (b : ℤ) (u : ℤ → ℤ) : Prop where
  ordinary (x y z a t c : ℤ)
    (ha : a = 1 ∨ a = 2 ∧ x+y ≤ b+4+(a+t+c)) (ht : t = 1 ∨ t = 2 ∧ y+z ≤ b+4+(a+t+c))
    (hc : c = 1 ∨ c = 2 ∧ z+x ≤ b+4+(a+t+c))
    (hs : x+y+z ≤ (N:ℤ)+a+t+c)
    (sx : safe N b x y z a t c) (sy : safe N b y z x t c a) (sz : safe N b z x y c a t) :
    part u x y a + part u y z t + part u z x c ≤ 0
  tetra (x y z t : ℤ) (hs : x+y+z+t ≤ (N:ℤ)+8) :
    u x + u y + u z + u t ≤ 0

variable (u : ℤ → ℤ)

def U (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ := u (deg A i)

def shift (A : Fin N → Fin N → ℤ) (i j k : Fin N) : ℤ :=
  ∑ l ∈ redCommon A i j, A k l * (U u A l - U u A k)

def score (A : Fin N → Fin N → ℤ) (i j k : Fin N) : ℤ :=
  tri A i j k * (part u (deg A i) (deg A j) (common A i j) + shift u A i j k)

theorem swap_shift (h : Avoiding 2 b A) (i j : Fin N) :
    (∑ k ∈ redCommon A i j, shift u A i j k) = 0 := by
  let f := fun k l => A k l * (U u A l - U u A k)
  let C := redCommon A i j
  have hh : (∑ k ∈ C, ∑ l ∈ C, f k l) = -(∑ k ∈ C, ∑ l ∈ C, f k l) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    unfold f
    rw [h.symm l k]
    ring
  change (∑ k ∈ C, ∑ l ∈ C, f k l) = 0
  omega

theorem red_sum (h : Avoiding 2 b A) (i j : Fin N) (e : A i j = 1) :
    (∑ k, score u A i j k) =
      common A i j * part u (deg A i) (deg A j) (common A i j) := by
  let g := fun k => part u (deg A i) (deg A j) (common A i j) + shift u A i j k
  have eq : (∑ k, score u A i j k) = ∑ k ∈ redCommon A i j, g k := by
    have heq : redCommon A i j = Finset.univ.filter (fun k => A i k = 1 ∧ A j k = 1) := by
      ext k
      simp
    rw [heq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold score tri
    rw [h.symm k i, e]
    rcases h.binary i k with hi | hi <;> rcases h.binary j k with hj | hj <;> simp [hi, hj, g]
  rw [eq]
  unfold g
  rw [Finset.sum_add_distrib, swap_shift u h, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_redCommon h]

def side (u : ℤ → ℤ) (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  A i j * (U u A i + U u A j) - ind (bare A i) j * (U u A i + U u A j - 200)

theorem edge (h : Avoiding 2 b A) (i j : Fin N) :
    4 * (side u A i j - 100 * deficit 2 b A i j) ≤ ∑ k, score u A i j k := by
  have hd := deficit_nonnegative h i j
  unfold side ind
  rcases h.binary i j with e | e
  · simp [e, score, tri]
    omega
  rw [red_sum u h i j e, e, one_mul]
  have hc := h.red_cap i j e
  have hn := card_redCommon h i j
  have he := red_common h i j e
  have cl : common A i j = 0 ∨ common A i j = 1 ∨ common A i j = 2 := by omega
  rcases cl with hx | hx | hx <;> simp [hx,e,part,U] <;> omega

theorem total (h : Avoiding 2 b A) :
    (∑ i, ∑ j, side u A i j) =
    2 * ∑ i, ((deg A i - count A i) * u (deg A i) + 100 * count A i) := by
  have eq : ∀ i j, ind (bare A i) j * (U u A i + U u A j - 200) =
      ind (bare A i) j * ((U u A i - 100) + (U u A j - 100)) := by
    intro i j
    ring
  simp only [side, eq, Finset.sum_sub_distrib]
  rw [Edge.ends A h.symm (U u A), Edge.ends _ (symmetry h) (fun i => U u A i - 100), ← mul_sub,
      ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_ind]
  change deg A i * u (deg A i) - count A i * (u (deg A i) - 100) = _
  ring

theorem four_side (h : Avoiding 2 b A) {i j k l : Fin N}
    (a : A i j = 1) (b : A j k = 1) (c : A k i = 1)
    (p : A i l = 1) (q : A j l = 1) (r : A k l = 1) :
    common A i j = 2 ∧ shift u A i j k = U u A l - U u A k := by
  have eq : redCommon A i j = {k,l} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (mem_redCommon.mpr ⟨(h.symm i k).trans c, b⟩)
        (Finset.singleton_subset_iff.mpr (mem_redCommon.mpr ⟨p,q⟩))
    · rw [Finset.card_pair (red_ne h r)]
      have := h.red_cap i j a
      have := card_redCommon h i j
      omega
  rw [← card_redCommon h i j, eq, Finset.card_pair (red_ne h r)]
  unfold shift
  rw [eq,Finset.sum_pair (red_ne h r)]
  simp [r]

theorem plain_side (h : Avoiding 2 b A) {i j k : Fin N}
    (a : A i j = 1) (e : A j k = 1) (c : A k i = 1)
    (no : ∀ l, A i l = 1 → A j l = 1 → A k l = 1 → False) :
    (common A i j = 1 ∨ common A i j = 2 ∧
      deg A i + deg A j ≤ b+4+(common A i j + common A j k + common A k i)) ∧
    shift u A i j k = 0 := by
  refine ⟨Diamond.side h a e c no,?_⟩
  apply Finset.sum_eq_zero
  intro l hl
  obtain ⟨p,q⟩ := mem_redCommon.mp hl
  rw [(h.binary k l).resolve_right (no l p q), zero_mul]

theorem face (cert : Certificate N b u) (h : Avoiding 2 b A) {i j k : Fin N}
    (a : A i j = 1) (b : A j k = 1) (c : A k i = 1) :
    score u A i j k + score u A j k i + score u A k i j ≤ 0 := by
  unfold score
  simp only [tri, a, b, c, one_mul]
  by_cases hex : ∃ l, A i l = 1 ∧ A j l = 1 ∧ A k l = 1
  · obtain ⟨l,p,q,r⟩ := hex
    obtain ⟨e1,t1⟩ := four_side u h a b c p q r
    obtain ⟨e2,t2⟩ := four_side u h b c a q r p
    obtain ⟨e3,t3⟩ := four_side u h c a b r p q
    have hk := k4_deg h a ((h.symm i k).trans c) p b q r
    have sl := cert.tetra _ _ _ _ hk
    rw [e1,t1,e2,t2,e3,t3]
    unfold part U
    norm_num
    omega
  · push Not at hex
    obtain ⟨e1,t1⟩ := plain_side u h a b c hex
    obtain ⟨e2,t2⟩ := plain_side u h b c a (fun l q r p => hex l p q r)
    obtain ⟨e3,t3⟩ := plain_side u h c a b (fun l r p q => hex l p q r)
    have hp := triangle_neighborhoods h a ((h.symm i k).trans c) b
    have sym : common A i k = common A k i := by
      rw [← card_redCommon h, ← card_redCommon h]
      simp only [redCommon, Finset.inter_comm]
    rw [t1,t2,t3,add_zero,add_zero,add_zero]
    rw [show common A j k + common A k i + common A i j =
      common A i j + common A j k + common A k i by ring] at e2
    rw [show common A k i + common A i j + common A j k =
      common A i j + common A j k + common A k i by ring] at e3
    exact cert.ordinary _ _ _ _ _ _ e1 e2 e3 (by omega)
      (safe_side h a b c hex)
      (safe_side h b c a (fun l q r p => hex l p q r))
      (safe_side h c a b (fun l r p q => hex l p q r))

theorem rotate (f : Fin N → Fin N → Fin N → ℤ) :
    tripleSum (fun i j k => f j k i) = tripleSum f :=
  (triple_first_second (fun i j k => f i k j)).trans (triple_second_third f)

theorem sum_nonpos (cert : Certificate N b u) (h : Avoiding 2 b A) :
    tripleSum (score u A) ≤ 0 := by
  have pt (i j k : Fin N) :
      score u A i j k + score u A j k i + score u A k i j ≤ 0 := by
    by_cases hr : A i j = 1 ∧ A j k = 1 ∧ A k i = 1
    · exact face u cert h hr.1 hr.2.1 hr.2.2
    · rcases h.binary i j with x | x <;> rcases h.binary j k with y | y <;>
        rcases h.binary k i with z | z <;> simp [x,y,z,score,tri] at hr ⊢
  have tot := Finset.sum_nonpos (s := Finset.univ) fun i _ =>
    Finset.sum_nonpos (s := Finset.univ) fun j _ =>
      Finset.sum_nonpos (s := Finset.univ) fun k _ => pt i j k
  simp only [Finset.sum_add_distrib] at tot
  change tripleSum (score u A) + tripleSum (fun i j k => score u A j k i) +
    tripleSum (fun i j k => score u A k i j) ≤ 0 at tot
  rw [rotate (fun i j k => score u A j k i),rotate (score u A)] at tot
  omega

def spare (N : ℕ) (b : ℤ) (u : ℤ → ℤ) (d a : ℤ) : ℤ :=
  (d-a) * u d + 100*a - 50 * beta N 2 b d + a*(a-1) - allowance N a

theorem budget (cert : Certificate N b u) (hn : 2*b + 4 < (N:ℤ)) (h : Avoiding 2 b A) :
    ∑ i, spare N b u (deg A i) (count A i) ≤ 0 := by
  have hp := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => edge u h i j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hp
  rw [total u h] at hp
  have hl := sum_nonpos u cert h
  unfold tripleSum at hl
  have hc := total_paths h hn
  have ht := global_deficit_sum 2 b h.symm
  unfold rowDeficit at ht
  simp only [spare, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hp ⊢
  linarith only [hp,hl,hc,ht]

/-- If all scalar checks are nonnegative, every actual vertex attains equality. -/
theorem rigid (cert : Certificate N b u) (hn : 2*b + 4 < (N:ℤ)) (h : Avoiding 2 b A)
    (test : ∀ d a : ℕ, d ≤ N → a ≤ d → 0 ≤ spare N b u d a) (i : Fin N) :
    spare N b u (deg A i) (count A i) = 0 := by
  have point (j : Fin N) : 0 ≤ spare N b u (deg A j) (count A j) := by
    rw [← card_redNeighbors h]
    have hs := Finset.card_le_univ (redNeighbors A j)
    rw [Fintype.card_fin] at hs
    exact test _ _ hs (Finset.card_le_card (Finset.filter_subset _ _))
  have eq := le_antisymm (budget u cert hn h) (Finset.sum_nonneg fun j _ => point j)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => point j)).mp eq i (Finset.mem_univ i)

end LeapsInBounds.Proofs.BookRamseyB3.Faces
