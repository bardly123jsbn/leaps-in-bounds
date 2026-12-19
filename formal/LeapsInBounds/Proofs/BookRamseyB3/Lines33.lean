module

public import LeapsInBounds.Proofs.BookRamseyB3.Structure33

@[expose] public section

/-!
In the mixed case the high vertices induce a graph in which every edge has
a unique common neighbour. Each vertex outside such a triangle has exactly
one neighbour on it.
-/
namespace LeapsInBounds.Proofs.BookRamseyB3.At33
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

variable {A : Mat}

theorem size (h : Avoiding 2 13 A) (hm : mass A = 378) (i : V) :
    ((nb A i).card : ℤ) = deg A i - 6 := nb_count h hm i

theorem pages (h : Avoiding 2 13 A) (hm : mass A = 378) {x y : V}
    (hx : deg A x = 12) (a : A x y = 1) :
    common A x y = 2 - ind (high A) y := by
  have slack' := slack_nonneg h x
  unfold slack at slack'
  rw [row_class h,nb_count h hm,hx,hm] at slack'
  norm_num at slack'
  have bound := loss_hi h hx
  have eq : hc A x = loss A x := by
    rw [nb_count h hm,hx] at bound ⊢
    omega
  rw [hc_eq h] at eq
  have ey := (sum_eq_sum_iff_of_le (fun j _ => cost (j := j) h hx)).mp eq y (mem_univ y)
  rw [a,one_mul,one_mul] at ey
  omega

theorem high_page (h : Avoiding 2 13 A) (hm : mass A = 378)
    {x y z : V} (hx : deg A x = 12) (hy : deg A y = 12)
    (a : A x y = 1) (b : A y z = 1) (c : A x z = 1) :
    deg A z = 12 := by
  by_contra ne
  have side := (h.symm z x).trans c
  have eq := pages h hm hy b
  simp [ind,ne] at eq
  have t := Diamond.side h b side a (no_four h b side a)
  have cap := h.red_cap z x side
  have limit := high_edge h hx hy a
  have := degree h z
  omega

theorem independent (h : Avoiding 2 13 A) (hm : mass A = 378)
    {i x y : V} (hi : deg A i = 11) (hx : x ∈ nb A i) (hy : y ∈ nb A i) :
    A x y = 0 := by
  obtain ⟨dx,ex⟩ := nb_iff.mp hx
  obtain ⟨dy,ey⟩ := nb_iff.mp hy
  refine (h.binary x y).resolve_right fun a => ?_
  have hz := high_page h hm dx dy a ((h.symm y i).trans ey) ((h.symm x i).trans ex)
  omega

theorem matching (h : Avoiding 2 13 A) (hm : mass A = 378)
    {x t : V} (hx : deg A x = 12) (ht : t ∈ nb A x) :
    (∑ p ∈ nb A x, A t p) = 1 := by
  obtain ⟨dt,et⟩ := nb_iff.mp ht
  have eq : nb A x ∩ redNeighbors A t = redCommon A x t := by
    ext p
    simp only [mem_inter,nb_iff,mem_redNeighbors,mem_redCommon]
    exact ⟨fun e => ⟨e.1.2,e.2⟩, fun e => ⟨⟨high_page h hm hx dt et e.2 e.1,e.1⟩,e.2⟩⟩
  rw [inner_sum h,eq,card_redCommon h,pages h hm hx et]
  simp [ind,dt]

theorem across (h : Avoiding 2 13 A) {x t p y : V} (hx : deg A x = 12)
    (ht : t ∈ nb A x) (hp : p ∈ nb A x) (tp : A t p = 1)
    (ne : x ≠ y) (e : A x y = 0) : A t y + A p y = 1 := by
  obtain ⟨dt,xt⟩ := nb_iff.mp ht
  obtain ⟨dp,xp⟩ := nb_iff.mp hp
  have yt : t ≠ y := by intro he; subst t; omega
  have yp : p ≠ y := by intro he; subst p; omega
  have tot := triangle_neighborhoods h xt xp tp
  have c₁ := high_edge h hx dt xt
  have c₂ := high_edge h hx dp xp
  have c₃ := high_edge h dt dp tp
  change _ = (33:ℤ) + _ + _ + _ at tot
  rcases h.binary t y with a | a <;> rcases h.binary p y with b | b
  · have pos := card_pos.mpr (show (blueNeighbors A p ∩ blueCommon A x t).Nonempty from
      ⟨y,mem_inter.mpr ⟨mem_blueNeighbors.mpr ⟨yp,b⟩,mem_blueCommon.mpr ⟨⟨ne,e⟩,⟨yt,a⟩⟩⟩⟩)
    omega
  · omega
  · omega
  · have two := Finset.one_lt_card.mpr (show ∃ i ∈ redCommon A t p,
          ∃ j ∈ redCommon A t p, i ≠ j from
      ⟨x,mem_redCommon.mpr ⟨(h.symm t x).trans xt,(h.symm p x).trans xp⟩,
        y,mem_redCommon.mpr ⟨a,b⟩,ne⟩)
    have := card_redCommon h t p
    omega

theorem common_nb (h : Avoiding 2 13 A) (x y : V) :
    ((nb A x ∩ nb A y).card : ℤ) = ∑ t ∈ nb A x, A t y := by
  simp_rw [fun t => h.symm t y]
  rw [inner_sum h]
  have eq : nb A x ∩ nb A y = nb A x ∩ redNeighbors A y := by
    ext p
    simp only [mem_inter,nb_iff,mem_redNeighbors]
    tauto
  rw [eq]

theorem three (h : Avoiding 2 13 A) (hm : mass A = 378) {x y : V}
    (hx : deg A x = 12) (ne : x ≠ y) (e : A x y = 0) :
    (nb A x ∩ nb A y).card = 3 := by
  let S := nb A x
  have pair (t : V) (ht : t ∈ S) : ∑ p ∈ S, A t p * A t y = A t y := by
    rw [← sum_mul,matching h hm hx ht,one_mul]
  have first : (∑ t ∈ S, ∑ p ∈ S, A t p * A t y) = ∑ t ∈ S, A t y :=
    sum_congr rfl pair
  have second : (∑ t ∈ S, ∑ p ∈ S, A t p * A p y) = ∑ t ∈ S, A t y := by
    rw [sum_comm]
    simp_rw [fun t p => h.symm t p]
    simp_rw [fun t => h.symm y t]
    exact first
  have each (t : V) (ht : t ∈ S) : (∑ p ∈ S, (A t p * A t y + A t p * A p y)) = 1 := by
    refine Eq.trans (b := ∑ p ∈ S, A t p) ?_ (matching h hm hx ht)
    refine sum_congr rfl fun p hp => ?_
    rcases h.binary t p with a | a
    · simp [a]
    simpa [a] using across h hx ht hp a ne e
  have tot := sum_congr rfl each
  simp only [sum_add_distrib,first,second,sum_const,nsmul_eq_mul,mul_one] at tot
  have sz := size h hm x
  have ct := common_nb h x y
  unfold S at tot
  omega

end LeapsInBounds.Proofs.BookRamseyB3.At33
