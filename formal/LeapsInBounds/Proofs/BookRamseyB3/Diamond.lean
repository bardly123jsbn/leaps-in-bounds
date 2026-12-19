module

public import LeapsInBounds.Proofs.BookRamseyB3.EdgeBounds

@[expose] public section

/-! If the two pages of a red spine are not adjacent, both pairs of neighbourhoods
control the degree sum of the spine. We keep the actual page counts on two sides,
which is stronger here than substituting the maximum on all four sides. -/

namespace LeapsInBounds.Proofs.BookRamseyB3.Diamond
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

theorem comm (h : Avoiding 2 b A) (i j : Fin N) : common A i j = common A j i := by
  rw [← card_redCommon h, ← card_redCommon h, redCommon, redCommon, Finset.inter_comm]

theorem cross (h : Avoiding 2 b A) (i j : Fin N) :
    common A i j = ∑ z, A i z * A j z := by
  unfold common
  exact Finset.sum_congr rfl fun z _ => by rw [h.symm z j]

def miss (A : Fin N → Fin N → ℤ) (i j k l z : Fin N) : ℤ :=
  if A i z = 0 ∧ A j z = 0 ∧ A k z = 0 ∧ A l z = 0 then 1 else 0

theorem refined (h : Avoiding 2 b A) {i j k l : Fin N}
    (e : A i j = 1) (p : A i k = 1) (q : A j k = 1)
    (r : A i l = 1) (t : A j l = 1) (ne : k ≠ l) (blue : A k l = 0) :
    deg A i + deg A j + (∑ z, miss A i j k l z) + deficit 2 b A k l ≤
      b + common A i j + common A i k + common A j k + common A i l + common A j l := by
  have point (z : Fin N) :
      (A i z + A j z - A i z * A j z) + (A k z + A l z - A k z * A l z) +
        (if z = i then 1 else 0) + (if z = j then 1 else 0) + miss A i j k l z ≤
      1 + A i z * A k z + A j z * A k z + A i z * A l z + A j z * A l z := by
    by_cases zi : z = i
    · subst z
      rw [h.symm j i,h.symm k i,h.symm l i]
      norm_num [miss,h.loopless,h.symm j i,e,p,r,red_ne h e]
    by_cases zj : z = j
    · subst z
      rw [h.symm k j,h.symm l j]
      norm_num [miss,h.loopless,e,q,t,zi]
    rcases h.binary i z with x | x <;> rcases h.binary j z with y | y <;>
      rcases h.binary k z with u | u <;> rcases h.binary l z with v | v <;>
      norm_num [miss,zi,zj,x,y,u,v]
  have tot := Finset.sum_le_sum (s := Finset.univ) fun z _ => point z
  have degree (x : Fin N) : (∑ z, A x z) = deg A x := rfl
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← cross h,degree] at tot
  have near := blue_pair_red_common 2 b k l ne blue
  omega

theorem miss_nn (A : Fin N → Fin N → ℤ) (i j k l z : Fin N) :
    0 ≤ miss A i j k l z := by unfold miss; split <;> decide

theorem diamond (h : Avoiding 2 b A) {i j k l : Fin N}
    (e : A i j = 1) (p : A i k = 1) (q : A j k = 1)
    (r : A i l = 1) (t : A j l = 1) (ne : k ≠ l) (blue : A k l = 0) :
    deg A i + deg A j + (∑ z, miss A i j k l z) ≤
      b + common A i j + common A i k + common A j k + common A i l + common A j l := by
  have := refined h e p q r t ne blue
  have := deficit_nonnegative h k l
  omega

theorem tight (h : Avoiding 2 b A) {i j k l : Fin N}
    (e : A i j = 1) (p : A i k = 1) (q : A j k = 1)
    (r : A i l = 1) (t : A j l = 1) (ne : k ≠ l) (blue : A k l = 0)
    (hh : deg A i + deg A j = b + 10) : deficit 2 b A k l = 0 := by
  have := refined h e p q r t ne blue
  have := deficit_nonnegative h k l
  have := Finset.sum_nonneg (s := Finset.univ) fun z _ => miss_nn A i j k l z
  have := h.red_cap i j e
  have := h.red_cap i k p
  have := h.red_cap j k q
  have := h.red_cap i l r
  have := h.red_cap j l t
  omega

theorem side (h : Avoiding 2 b A) {i j k : Fin N}
    (a : A i j = 1) (e : A j k = 1) (c : A k i = 1)
    (no : ∀ l, A i l = 1 → A j l = 1 → A k l = 1 → False) :
    common A i j = 1 ∨ (common A i j = 2 ∧
      deg A i + deg A j ≤ b + 4 + (common A i j + common A j k + common A k i)) := by
  have d := (h.symm i k).trans c
  have mem : k ∈ redCommon A i j := mem_redCommon.mpr ⟨d,e⟩
  have hm := Finset.card_pos.mpr (show (redCommon A i j).Nonempty from ⟨k,mem⟩)
  have hu := h.red_cap i j a
  have hn := card_redCommon h i j
  by_cases he : common A i j = 1
  · exact Or.inl he
  obtain ⟨l,hl,ne⟩ := Finset.exists_mem_ne (show 1 < (redCommon A i j).card by omega) k
  obtain ⟨p,q⟩ := mem_redCommon.mp hl
  have hd := diamond h a d e p q ne.symm ((h.binary k l).resolve_right (no l p q))
  have nn := Finset.sum_nonneg (s := Finset.univ) fun z _ => miss_nn A i j k l z
  have u := h.red_cap i l p
  have v := h.red_cap j l q
  rw [comm h i k] at hd
  exact Or.inr ⟨by omega,by omega⟩

/-- If the spine meets the two-page degree bound exactly, all four
side edges have two pages. No vertex misses all four vertices. -/
theorem opposite (h : Avoiding 2 b A) {i j k : Fin N}
    (a : A i j = 1) (e : A j k = 1) (c : A k i = 1)
    (no : ∀ l, A i l = 1 → A j l = 1 → A k l = 1 → False)
    (hh : deg A i + deg A j = b + 10) (hc : common A i j = 2) :
    ∃ l, k ≠ l ∧ A i l = 1 ∧ A j l = 1 ∧ A k l = 0 ∧ deg A l ≤ deg A j ∧
      ∀ z, A i z = 0 → A j z = 0 → A k z = 0 → A l z = 1 := by
  have d := (h.symm i k).trans c
  have hn := card_redCommon h i j
  obtain ⟨l,hl,ne⟩ := Finset.exists_mem_ne (show 1 < (redCommon A i j).card by omega) k
  obtain ⟨p,q⟩ := mem_redCommon.mp hl
  have bl := (h.binary k l).resolve_right (no l p q)
  have hd := diamond h a d e p q ne.symm bl
  have nn := Finset.sum_nonneg (s := Finset.univ) fun z _ => miss_nn A i j k l z
  have u := h.red_cap i l p
  have v := h.red_cap j l q
  have w := h.red_cap i k d
  have f := h.red_cap j k e
  refine ⟨l,ne.symm,p,q,bl,?_,?_⟩
  · have eq : redCommon A i j = {k,l} := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (mem_redCommon.mpr ⟨d,e⟩) (Finset.singleton_subset_iff.mpr hl)
      rw [Finset.card_pair ne.symm]
      omega
    have no' : ∀ z, A i z = 1 → A l z = 1 → A j z = 1 → False := by
      intro z iz lz jz
      have hz : z ∈ redCommon A i j := mem_redCommon.mpr ⟨iz,jz⟩
      rw [eq,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · rw [h.symm] at lz
        omega
      · exact red_ne h lz rfl
    have lj := (h.symm l j).trans q
    have ji := (h.symm j i).trans a
    have sh := side h p lj ji no'
    have ca := h.red_cap l j lj
    have cb := h.red_cap j i ji
    omega
  · intro z iz jz kz
    have hz := Finset.single_le_sum (f := miss A i j k l)
      (fun v _ => miss_nn A i j k l v) (Finset.mem_univ z)
    refine (h.binary l z).resolve_left fun lz => ?_
    rw [show miss A i j k l z = 1 by simp [miss,iz,jz,kz,lz]] at hz
    omega

/-- Intersect the sets forced by two spines at the degree limit. -/
theorem corner (h : Avoiding 2 b A) {i j k : Fin N}
    (a : A i j = 1) (e : A j k = 1) (c : A k i = 1)
    (no : ∀ l, A i l = 1 → A j l = 1 → A k l = 1 → False)
    (hij : deg A i + deg A j = b + 10) (hik : deg A i + deg A k = b + 10)
    (cij : common A i j = 2) (cik : common A i k = 2) (cjk : common A j k = 2) :
    (N:ℤ) + 7 - deg A i - deg A j - deg A k ≤
      max 2 (deg A j + deg A k - ((N:ℤ) - 2 - b)) := by
  have d := (h.symm i k).trans c
  obtain ⟨p,_,ip,jp,kp,dp,fp⟩ := opposite h a e c no hij cij
  obtain ⟨q,_,iq,kq,jq,dq,fq⟩ := opposite h d ((h.symm k j).trans e)
    ((h.symm j i).trans a) (fun l r t s => no l r s t) hik cik
  have ne : p ≠ q := fun he => by subst q; omega
  let T := blueNeighbors A k ∩ blueCommon A i j
  have empty : (redNeighbors A k ∩ redCommon A i j).card = 0 := by
    rw [Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun l hl => by
      obtain ⟨x,y⟩ := Finset.mem_inter.mp hl
      obtain ⟨r,s⟩ := mem_redCommon.mp y
      exact no l r s (mem_redNeighbors.mp x)
  have eq := triangle_neighborhoods h a d e
  rw [empty,cij,cik,cjk] at eq
  have ct : i ∉ T := fun hi => ((mem_blueCommon.mp (Finset.mem_inter.mp hi).2).1.1) rfl
  have sub : insert i T ⊆ redCommon A p q := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | ht
    · exact mem_redCommon.mpr ⟨(h.symm p z).trans ip,(h.symm q z).trans iq⟩
    obtain ⟨r,s⟩ := Finset.mem_inter.mp ht
    obtain ⟨⟨_,iz⟩,⟨_,jz⟩⟩ := mem_blueCommon.mp s
    have kz := (mem_blueNeighbors.mp r).2
    exact mem_redCommon.mpr ⟨fp z iz jz kz, fq z iz kz jz⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem ct] at count
  unfold T at count
  have pages := card_redCommon h p q
  rcases h.binary p q with blue | red
  · have defic := blue_pair_red_common 2 b p q ne blue
    have pos := deficit_nonnegative h p q
    omega
  have := h.red_cap p q red
  omega

end LeapsInBounds.Proofs.BookRamseyB3.Diamond
