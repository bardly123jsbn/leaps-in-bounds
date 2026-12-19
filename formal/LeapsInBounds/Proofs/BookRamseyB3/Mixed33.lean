module

public import LeapsInBounds.Proofs.BookRamseyB3.Lines33
public import LeapsInBounds.Proofs.BookRamseyB3.Projection

@[expose] public section

/-!
The mixed case would have 18 independent sets of size five in the
15-vertex high-degree subgraph. Two of the sets must have at least two
vertices in common. The intersection counts make this impossible.
-/
namespace LeapsInBounds.Proofs.BookRamseyB3.At33
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.BookRamsey
open Finset

variable {A : Mat}

theorem split_deg (h : Avoiding 2 13 A) (hm : mass A = 378) :
    (high A).card = 15 ∧ (low A).card = 18 ∧
    ∀ i : V, (∑ j ∈ low A, A i j) = 6 := by
  have eq : high A ∪ low A = univ := by
    ext i
    simp only [mem_union,high_iff,low_iff,mem_univ,iff_true]
    exact (degree h i).symm
  have dis : Disjoint (high A) (low A) :=
    disjoint_left.mpr fun i a b => by have := high_iff.mp a; have := low_iff.mp b; omega
  have cnt := card_union_of_disjoint dis
  rw [eq,card_univ,Fintype.card_fin] at cnt
  have nh := high_card h
  refine ⟨by omega,by omega,?_⟩
  intro i
  have split := sum_union (f := fun j => A i j) dis
  rw [eq,inner_sum h i (high A)] at split
  change deg A i = hc A i + (∑ j ∈ low A, A i j) at split
  rw [nb_count h hm] at split
  omega

theorem overlap (h : Avoiding 2 13 A) (hm : mass A = 378)
    {u : V} (du : deg A u = 11) :
    ∃ v : V, deg A v = 11 ∧ u ≠ v ∧ 1 < (nb A u ∩ nb A v).card := by
  obtain ⟨_,nl,rows⟩ := split_deg h hm
  have sz := size h hm u
  have cu : (nb A u).card = 5 := by omega
  have total : (∑ v ∈ low A, ((nb A u ∩ nb A v).card : ℤ)) = 30 := by
    simp_rw [common_nb h]
    rw [sum_comm]
    simp only [rows,sum_const,cu]
    norm_num
  by_contra! bad
  have lim (v : V) (hv : v ∈ low A) :
      ((nb A u ∩ nb A v).card : ℤ) ≤ 1 + (if u = v then 4 else 0) := by
    by_cases e : u = v
    · subst v
      simp [cu]
    have := bad v (low_iff.mp hv) e
    simp [e]
    omega
  have bound := sum_le_sum lim
  rw [total,sum_add_distrib,sum_const,nl,sum_ite_eq,ite_eq_left (low_iff.mpr du)] at bound
  norm_num at bound

theorem overlap_cap (h : Avoiding 2 13 A) {u v : V}
    (du : deg A u = 11) (dv : deg A v = 11) (ne : u ≠ v) :
    (nb A u ∩ nb A v).card ≤ 4 := by
  have sub : nb A u ∩ nb A v ⊆ redCommon A u v := by
    intro p hp
    obtain ⟨a,b⟩ := mem_inter.mp hp
    exact mem_redCommon.mpr ⟨(nb_iff.mp a).2,(nb_iff.mp b).2⟩
  have c := card_le_card sub
  have eq := card_redCommon h u v
  rcases h.binary u v with a | a
  · have b := blue_pair_red_common 2 13 u v ne a
    have nn := deficit_nonnegative h u v
    change common A u v = _ + _ - ((33:ℤ)-2-13) - _ at b
    omega
  have := h.red_cap u v a
  omega

theorem dis_near (h : Avoiding 2 13 A) (hm : mass A = 378)
    {u x : V} (du : deg A u = 11) (hx : x ∈ nb A u) :
    Disjoint (nb A x) (nb A u) := by
  refine disjoint_left.mpr fun y hy ey => ?_
  have := independent h hm du hx ey
  have := (nb_iff.mp hy).2
  omega

theorem large_overlap (h : Avoiding 2 13 A) (hm : mass A = 378)
    {u v : V} (du : deg A u = 11) (dv : deg A v = 11)
    (two : 1 < (nb A u ∩ nb A v).card) :
    4 ≤ (nb A u ∩ nb A v).card := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  obtain ⟨xu,xv⟩ := mem_inter.mp hx
  obtain ⟨yu,yv⟩ := mem_inter.mp hy
  have dx := (nb_iff.mp xu).1
  have dy := (nb_iff.mp yu).1
  have cross := three h hm dx ne (independent h hm du xu yu)
  have dis : Disjoint (nb A x ∪ nb A y) (nb A u ∪ nb A v) := by
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dis_near h hm du xu,dis_near h hm dv xv⟩,
       disjoint_union_right.mpr ⟨dis_near h hm du yu,dis_near h hm dv yv⟩⟩
  have sub (t : V) : nb A t ⊆ high A := inter_subset_left
  have fit := card_le_card (union_subset (union_subset (sub x) (sub y))
    (union_subset (sub u) (sub v)))
  rw [card_union_of_disjoint dis,(split_deg h hm).1] at fit
  have cx := size h hm x
  have cy := size h hm y
  have cu := size h hm u
  have cv := size h hm v
  have cxy := card_union_add_card_inter (nb A x) (nb A y)
  have cuv := card_union_add_card_inter (nb A u) (nb A v)
  omega

theorem exclude_mixed (h : Avoiding 2 13 A) (hl : ∃ u, deg A u = 11) : False := by
  have hm := mixed h hl
  obtain ⟨u,du⟩ := hl
  obtain ⟨v,dv,ne,tw⟩ := overlap h hm du
  have cap := overlap_cap h du dv ne
  have big := large_overlap h hm du dv tw
  have cu := size h hm u
  have cv := size h hm v
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show (nb A u ∩ nb A v).card < (nb A v).card by omega)
  have dz := (nb_iff.mp hz).1
  have nz : z ∉ nb A u := fun p => hz' (mem_inter.mpr ⟨p,hz⟩)
  have ez : A z u = 0 := by
    rw [h.symm]
    exact (h.binary u z).resolve_right fun e => nz (nb_iff.mpr ⟨dz,e⟩)
  have neq : z ≠ u := fun eq => by subst z;omega
  have meet := three h hm dz neq ez
  have dis : Disjoint (nb A z ∩ nb A u) (nb A u ∩ nb A v) :=
    (dis_near h hm dv hz).mono inter_subset_left inter_subset_right
  have fit := card_le_card (show (nb A z ∩ nb A u) ∪ (nb A u ∩ nb A v) ⊆ nb A u
    from union_subset inter_subset_right inter_subset_left)
  rw [card_union_of_disjoint dis] at fit
  omega

theorem upper14 : UpperBound 3 14 33 := by
  refine upperBound_of_no_avoiding (r := 2) (b := 13) (by decide) (by decide) ?_
  intro A h
  by_cases hl : ∃ u, deg A u = 11
  · exact exclude_mixed h hl
  have reg (i : V) := (degree h i).resolve_left (fun e => hl ⟨i,e⟩)
  exact (by decide : ¬ 3*(6+1) ∣ 4*33)
    (regular_constraint (k := 6) (by decide) (by decide) h reg
      (fun i j => high_edge h (reg i) (reg j)))

end LeapsInBounds.Proofs.BookRamseyB3.At33
