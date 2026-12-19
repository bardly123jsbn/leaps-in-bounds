module

public import LeapsInBounds.Proofs.BookRamseyB3.Star29

@[expose] public section

/-! The three opposite pages each miss exactly one of the five vertices
blue to the entire face, and those exceptions are distinct. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At29.Face
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset
variable {A : Mat} {x i j p q z : V}

structure Data (A : Mat) (x i j p q : V) : Prop where
  dp : deg A p = 10
  dq : deg A q = 10
  blue : A p q = 0
  size : common A p q = 4
  one : (misses A x i j p).card = 1
  cover : ∀ z ∈ void A x i j, A p z = 1 ∨ A q z = 1
  seen : ∀ z, x ≠ z → A p z = 1 → A q z = 1 → A x z = 0 ∧ A i z = 0 ∧ A j z = 0

theorem pair (f : Face A x i j) (h : Avoiding 2 11 A)
    (o : Other A x i j p) (v : Other A x j i q) : Data A x i j p q := by
  obtain ⟨dp,op⟩ := f.data h o
  obtain ⟨dq,oq⟩ := (f.swap h).data h v
  unfold misses at oq
  rw [f.flip h] at oq
  let P := misses A x i j p
  let Q := misses A x i j q
  let T := void A x i j
  change P.card ≤ 1 at op
  change Q.card ≤ 1 at oq
  have ne : p ≠ q := by
    rintro rfl
    exact f.plain p o.xp o.ip v.ip
  have sub : insert x (T \ (P ∪ Q)) ⊆ redCommon A p q := by
    intro z hz
    rcases mem_insert.mp hz with rfl | t
    · exact mem_redCommon.mpr ⟨(h.symm p z).trans o.xp,(h.symm q z).trans v.xp⟩
    obtain ⟨a,b⟩ := mem_sdiff.mp t
    apply mem_redCommon.mpr
    exact ⟨(h.binary p z).resolve_left (fun e => b (mem_union_left _ (mem_filter.mpr ⟨a,e⟩))),
      (h.binary q z).resolve_left (fun e => b (mem_union_right _ (mem_filter.mpr ⟨a,e⟩)))⟩
  have su : P ∪ Q ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have nt : x ∉ T \ (P ∪ Q) := fun u => (mem (mem_sdiff.mp u).1).1 rfl
  have sz : (insert x (T \ (P ∪ Q))).card = 5 - (P ∪ Q).card + 1 := by
    rw [card_insert_of_notMem nt,card_sdiff_of_subset su,f.count h]
  have u := card_union_add_card_inter P Q
  have le := card_le_card sub
  have cd := card_redCommon h p q
  have blue : A p q = 0 := (h.binary p q).resolve_right fun e => by
    have := h.red_cap p q e
    omega
  have bp := blue_pair_red_common 2 11 p q ne blue
  have := deficit_nonnegative h p q
  norm_num [V] at bp
  refine ⟨by omega,by omega,blue,by omega,?_,?_,?_⟩
  · change P.card = 1
    omega
  · intro z hz
    rcases h.binary p z with a | a
    · rcases h.binary q z with b | b
      · have mm : z ∈ P ∩ Q := mem_inter.mpr
          ⟨mem_filter.mpr ⟨hz,a⟩,mem_filter.mpr ⟨hz,b⟩⟩
        have := card_pos.mpr ⟨z,mm⟩
        omega
      exact Or.inr b
    exact Or.inl a
  intro z nz a b
  have m : z ∈ redCommon A p q := mem_redCommon.mpr ⟨a,b⟩
  rw [← eq_of_subset_of_card_le sub (by omega),mem_insert] at m
  exact (mem (mem_sdiff.mp (m.resolve_left nz.symm)).1).2

theorem rotate_other (f : Face A x i j) (h : Avoiding 2 11 A)
    (o : Other A x i j p) : Face A x i p := by
  obtain ⟨q,v⟩ := (f.swap h).other h
  have e := f.pair h o v
  have t := f.bound h o
  rw [e.one] at t
  have := deficit_nonnegative h j p
  have a := h.red_cap x p o.xp
  have b := h.red_cap i p o.ip
  exact ⟨f.xi,o.xp,o.ip,f.dx,f.di,e.dp,f.cx,by omega,by omega,f.no4 h o⟩

theorem opposite (f : Face A x i j) (h : Avoiding 2 11 A) (o : Other A x i j p) :
    common A j p = 4 := by
  obtain ⟨q,v⟩ := (f.swap h).other h
  have e := f.pair h o v
  have t := f.bound h o
  rw [e.one] at t
  have a := h.red_cap x p o.xp
  have b := h.red_cap i p o.ip
  have blue := (h.binary j p).resolve_right (f.plain p o.xp o.ip)
  have bp := blue_pair_red_common 2 11 j p o.ne blue
  rw [f.dj,e.dp] at bp
  norm_num [V] at bp
  have := deficit_nonnegative h j p
  omega

end LeapsInBounds.Proofs.BookRamseyB3.At29.Face
