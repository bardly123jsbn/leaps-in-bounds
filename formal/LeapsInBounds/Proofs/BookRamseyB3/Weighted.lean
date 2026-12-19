module

public import LeapsInBounds.Proofs.BookRamseyB3.FaceBounds

@[expose] public section

/-! General degree-dependent edge transfers. The case-specific
ordinary triangle and pair tests are supplied by each application. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.Weighted
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (k4_deg)

structure Weights where
  D : ℤ → ℤ
  u : ℤ → ℤ

variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ} {W : Weights}

def pair (L : ℤ) (W : Weights) (x y c : ℤ) : ℤ :=
  W.u x + W.u y + 2*(W.D x - W.D y)*(x-y) - (2*L + W.D x + W.D y)*(2-c)

def part (L : ℤ) (W : Weights) (x y c : ℤ) : ℤ := (3-c) * pair L W x y c

def face (L : ℤ) (W : Weights) (x y z a b c : ℤ) : ℤ :=
  part L W x y a + part L W y z b + part L W z x c

structure Test (L K : ℤ) (W : Weights) (A : Fin N → Fin N → ℤ) : Prop where
  pos : 0 ≤ K
  edges (i j : Fin N) : pair L W (deg A i) (deg A j) 0 ≤ 0 ∧
    pair L W (deg A i) (deg A j) 2 ≤ K*(2*(deg A i + deg A j)-((N:ℤ)+9))
  plain {i j k : Fin N} (a : A i j = 1) (e : A j k = 1) (c : A k i = 1)
    (no : ∀ l, A i l = 1 → A j l = 1 → A k l = 1 → False) :
    face L W (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) ≤ 0

variable {L K : ℤ}

def twist (K d : ℤ) := K*d

def score (L K : ℤ) (W : Weights) (A : Fin N → Fin N → ℤ) (i j k : Fin N) : ℤ :=
  tri A i j k * (part L W (deg A i) (deg A j) (common A i j) + Faces.shift (twist K) A i j k)

theorem red_sum (h : Avoiding 2 b A) (i j : Fin N) (e : A i j = 1) :
    (∑ k, score L K W A i j k) =
      common A i j * part L W (deg A i) (deg A j) (common A i j) := by
  let g := fun k => part L W (deg A i) (deg A j) (common A i j) + Faces.shift (twist K) A i j k
  have eq : (∑ k, score L K W A i j k) = ∑ k ∈ redCommon A i j, g k := by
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
  rw [Finset.sum_add_distrib, Faces.swap_shift (twist K) h, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_redCommon h]

theorem face_bound (hw : Test L K W A) (h : Avoiding 2 b A) {i j k : Fin N}
    (a : A i j = 1) (b : A j k = 1) (c : A k i = 1) :
    score L K W A i j k + score L K W A j k i + score L K W A k i j ≤ 0 := by
  unfold score
  simp only [tri,a,b,c,one_mul]
  by_cases hex : ∃ l, A i l = 1 ∧ A j l = 1 ∧ A k l = 1
  · obtain ⟨l,p,q,r⟩ := hex
    obtain ⟨e1,t1⟩ := Faces.four_side (twist K) h a b c p q r
    obtain ⟨e2,t2⟩ := Faces.four_side (twist K) h b c a q r p
    obtain ⟨e3,t3⟩ := Faces.four_side (twist K) h c a b r p q
    have hk := k4_deg h a ((h.symm i k).trans c) p b q r
    have u := (hw.edges i j).2
    have v := (hw.edges j k).2
    have w := (hw.edges k i).2
    rw [e1,t1,e2,t2,e3,t3]
    unfold part Faces.U twist
    norm_num
    have pn := mul_le_mul_of_nonneg_left hk hw.pos
    have pn' := hw.pos
    linarith only [u,v,w,pn,pn']
  · push Not at hex
    have y := fun l q r p => hex l p q r
    have z := fun l r p q => hex l p q r
    rw [(Faces.plain_side (twist K) h a b c hex).2, (Faces.plain_side (twist K) h b c a y).2,
      (Faces.plain_side (twist K) h c a b z).2, add_zero, add_zero, add_zero]
    exact hw.plain a b c hex

theorem sum_nonpos (hw : Test L K W A) (h : Avoiding 2 b A) :
    tripleSum (score L K W A) ≤ 0 := by
  have pt (i j k : Fin N) :
      score L K W A i j k + score L K W A j k i + score L K W A k i j ≤ 0 := by
    by_cases hr : A i j = 1 ∧ A j k = 1 ∧ A k i = 1
    · exact face_bound hw h hr.1 hr.2.1 hr.2.2
    · rcases h.binary i j with x | x <;> rcases h.binary j k with y | y <;>
        rcases h.binary k i with z | z <;> simp [x,y,z,score,tri] at hr ⊢
  have tot := Finset.sum_nonpos (s := Finset.univ) fun i _ =>
    Finset.sum_nonpos (s := Finset.univ) fun j _ =>
      Finset.sum_nonpos (s := Finset.univ) fun k _ => pt i j k
  simp only [Finset.sum_add_distrib] at tot
  change tripleSum (score L K W A) + tripleSum (fun i j k => score L K W A j k i) +
    tripleSum (fun i j k => score L K W A k i j) ≤ 0 at tot
  rw [Faces.rotate (fun i j k => score L K W A j k i),Faces.rotate (score L K W A)] at tot
  omega

theorem edge (hw : Test L K W A) (h : Avoiding 2 b A) (i j : Fin N) :
    2 * (A i j * pair L W (deg A i) (deg A j) (common A i j)) ≤ ∑ k, score L K W A i j k := by
  rcases h.binary i j with e | e
  · simp [score,tri,e]
  rw [red_sum (W := W) (L := L) (K := K) h i j e, e,one_mul]
  have h1 := h.red_cap i j e
  have h2 := card_redCommon h i j
  have c : common A i j = 0 ∨ common A i j = 1 ∨ common A i j = 2 := by omega
  have p := (hw.edges i j).1
  unfold part
  rcases c with c | c | c <;> rw [c] <;> norm_num
  omega

def directed (L : ℤ) (W : Weights) (x y c : ℤ) :=
  W.u x + 2 * W.D x * (x-y) - (L+W.D x)*(2-c)

/-- Summing vertex-end contributions over ordered red edges gives a nonpositive total. -/
theorem directed_sum (hw : Test L K W A) (h : Avoiding 2 b A) :
    (∑ i, ∑ j, A i j * directed L W (deg A i) (deg A j) (common A i j)) ≤ 0 := by
  let g := fun i j => A i j * directed L W (deg A i) (deg A j) (common A i j)
  have pp (i j : Fin N) : A i j * pair L W (deg A i) (deg A j) (common A i j) =
      g i j + g j i := by
    unfold g pair directed
    rw [h.symm j i,Diamond.comm h j i]
    ring
  have bb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => edge hw h i j
  have hi := le_trans bb (sum_nonpos hw h)
  simp only [pp,← Finset.mul_sum,Finset.sum_add_distrib] at hi
  rw [Finset.sum_comm (f := fun i j => g j i)] at hi
  change (∑ i, ∑ j, g i j) ≤ 0
  omega

end LeapsInBounds.Proofs.BookRamseyB3.Weighted
