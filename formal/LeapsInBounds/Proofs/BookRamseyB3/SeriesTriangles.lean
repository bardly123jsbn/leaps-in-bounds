module

public import LeapsInBounds.Proofs.BookRamseyB3.Cubic

@[expose] public section

/-! A bound for ordinary red triangles whose three sides have two pages.
For blue cap b ≥ 18 and order 2b+6, the three degrees sum to at most
2b+4. If they summed to more, the two pages opposite edges at the
highest-degree vertex would have too many common neighbours. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyB3.Series

variable {N : ℕ} {b : ℤ} {A : Cubic.Mat N} {i j k p q : Fin N}

theorem max_degree (h : Avoiding 2 b A) (hb : 0 ≤ b) (i : Fin N) : deg A i ≤ b + 6 := by
  by_contra! high
  have di := card_redNeighbors h i
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (redNeighbors A i).card by omega)
  have ij := mem_redNeighbors.mp hj
  have small : (redCommon A i j).card ≤ 2 := by
    have := h.red_cap i j ij
    have := card_redCommon h i j
    omega
  have sub : ¬ redNeighbors A i ⊆ insert j (redCommon A i j) := by
    intro ss
    have := (card_le_card ss).trans (card_insert_le j _)
    omega
  obtain ⟨k,hk,hk'⟩ := not_subset.mp sub
  have ik := mem_redNeighbors.mp hk
  have ne : j ≠ k := fun eq => hk' (mem_insert.mpr (Or.inl eq.symm))
  have jk : A j k = 0 := (h.binary j k).resolve_right fun e =>
    hk' (mem_insert_of_mem (mem_redCommon.mpr ⟨ik,e⟩))
  have pt (z : Fin N) :
      A i z + (A j z + A k z - A j z * A k z) ≤
        1 + A i z * A j z + A i z * A k z := by
    rcases h.binary i z with a|a <;> rcases h.binary j z with b|b <;>
      rcases h.binary k z with c|c <;> norm_num [a,b,c]
  have tot := sum_le_sum (s:=univ) fun z _ => pt z
  have d (u : Fin N) : ∑ z, A u z = deg A u := rfl
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← Diamond.cross h,d] at tot
  have := blue_pair_red_common 2 b j k ne jk
  have := deficit_nonnegative h j k
  have := h.red_cap i j ij
  have := h.red_cap i k ik
  omega

structure Face (A : Cubic.Mat N) (i j k : Fin N) : Prop where
  ij : A i j = 1
  jk : A j k = 1
  ki : A k i = 1
  empty : ∀ z, A i z = 1 → A j z = 1 → A k z = 1 → False

theorem Face.rot (f : Face A i j k) : Face A j k i :=
  ⟨f.jk,f.ki,f.ij,fun z q r p => f.empty z p q r⟩

theorem Face.flip (f : Face A i j k) (h : Avoiding 2 b A) : Face A i k j :=
  ⟨(h.symm i k).trans f.ki,(h.symm k j).trans f.jk,(h.symm j i).trans f.ij,
    fun z p r q => f.empty z p q r⟩

theorem Face.side (f : Face A i j k) (h : Avoiding 2 b A) :
    common A i j = 1 ∨ common A i j = 2 ∧
      deg A i + deg A j ≤ b + 4 + common A i j + common A j k + common A k i := by
  have := Diamond.side h f.ij f.jk f.ki f.empty
  omega

def outside (A : Cubic.Mat N) (i j k : Fin N) := blueNeighbors A k ∩ blueCommon A i j
theorem Face.out (f : Face A i j k) (h : Avoiding 2 b A) :
    ((outside A i j k).card : ℤ) =
      (N:ℤ) - deg A i - deg A j - deg A k + common A i j + common A j k + common A k i := by
  have empty : (redNeighbors A k ∩ redCommon A i j).card = 0 := by
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun l hl => by
      obtain ⟨x,y⟩ := mem_inter.mp hl
      obtain ⟨r,s⟩ := mem_redCommon.mp y
      exact f.empty l r s (mem_redNeighbors.mp x)
  have eq := triangle_neighborhoods h f.ij ((h.symm i k).trans f.ki) f.jk
  rw [empty,Diamond.comm h i k] at eq
  unfold outside
  omega

def missed (A : Cubic.Mat N) (i j k p : Fin N) : ℤ := ∑ z, Diamond.miss A i j k p z

structure Page (b : ℤ) (A : Cubic.Mat N) (i j k p : Fin N) : Prop where
  adj : Face A i j p
  blue : A k p = 0
  lower : N - b ≤ deg A k + deg A p
  nn : 0 ≤ missed A i j k p
  bound : deg A i + deg A j + missed A i j k p ≤
     b + 2 + common A j k + common A k i + common A j p + common A p i

theorem Face.other (f : Face A i j k) (h : Avoiding 2 b A) (a : common A i j = 2) :
    ∃ p, Page b A i j k p := by
  have ik := (h.symm i k).trans f.ki
  have n := card_redCommon h i j
  obtain ⟨p,hp,ne⟩ := exists_mem_ne (show 1 < (redCommon A i j).card by omega) k
  obtain ⟨ip,jp⟩ := mem_redCommon.mp hp
  have kp := (h.binary k p).resolve_right (f.empty p ip jp)
  have eq : redCommon A i j = {k,p} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_redCommon.mpr ⟨ik,f.jk⟩) (singleton_subset_iff.mpr hp)
    rw [card_pair ne.symm]
    omega
  have pi := (h.symm p i).trans ip
  have other : Face A i j p := by
    refine ⟨f.ij,jp,pi,?_⟩
    intro z iz jz pz
    have hz : z ∈ redCommon A i j := mem_redCommon.mpr ⟨iz,jz⟩
    rw [eq,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · rw [h.symm] at pz; omega
    · exact red_ne h pz rfl
  refine ⟨p,other,kp,?_,sum_nonneg fun z _ => Diamond.miss_nn A i j k p z,?_⟩
  · have sub : ({i,j} : Finset (Fin N)) ⊆ redCommon A k p :=
      insert_subset (mem_redCommon.mpr ⟨f.ki,pi⟩) (singleton_subset_iff.mpr
        (mem_redCommon.mpr ⟨(h.symm k j).trans f.jk,(h.symm p j).trans jp⟩))
    have size := card_le_card sub
    rw [card_pair (red_ne h f.ij)] at size
    have := card_redCommon h k p
    have := blue_pair_red_common 2 b k p ne.symm kp
    have := deficit_nonnegative h k p
    omega
  · have hh := Diamond.refined h f.ij ik f.jk ip jp ne.symm kp
    rw [Diamond.comm h i k,Diamond.comm h i p] at hh
    have := deficit_nonnegative h k p
    unfold missed
    omega

theorem Face.corner (f : Face A i j k) (h : Avoiding 2 b A)
    (a : common A i j = 2) (c : common A k i = 2) :
    ∃ p q, Page b A i j k p ∧ Page b A i k j q ∧
      (N:ℤ) + 1 - deg A i - deg A j - deg A k + common A i j + common A j k + common A k i ≤
        max 2 (deg A p + deg A q - (N - 2 - b)) + missed A i j k p + missed A i k j q := by
  obtain ⟨p,hp⟩ := f.other h a
  obtain ⟨q,hq⟩ := (f.flip h).other h ((Diamond.comm h i k).trans c)
  have ne : p ≠ q := fun eq => by
    have st := hp.adj.jk
    have jt := hq.blue
    subst q
    omega
  let T := insert i (outside A i j k)
  have ni : i ∉ outside A i j k :=
    fun hi => ((mem_blueCommon.mp (mem_inter.mp hi).2).1.1) rfl
  have ct : (T.card:ℤ) = 1 + (outside A i j k).card := by
    unfold T
    rw [card_insert_of_notMem ni]
    omega
  have point (z : Fin N) : (if z ∈ T then 1 else 0 : ℤ) ≤
      A p z * A q z + Diamond.miss A i j k p z + Diamond.miss A i k j q z := by
    split
    next hz =>
      rcases mem_insert.mp hz with rfl|ht
      · rw [hp.adj.ki,hq.adj.ki]
        have := Diamond.miss_nn A z j k p z
        have := Diamond.miss_nn A z k j q z
        omega
      obtain ⟨r,s⟩ := mem_inter.mp ht
      obtain ⟨⟨_,iz⟩,⟨_,jz⟩⟩ := mem_blueCommon.mp s
      have kz := (mem_blueNeighbors.mp r).2
      rcases h.binary p z with x|x <;> rcases h.binary q z with y|y <;>
        norm_num [Diamond.miss,iz,jz,kz,x,y]
    next =>
      have := Diamond.miss_nn A i j k p z
      have := Diamond.miss_nn A i k j q z
      rcases h.binary p z with x|x <;> rcases h.binary q z with y|y <;>
        rw [x,y] <;> omega
  have tot := sum_le_sum (s:=univ) fun z _ => point z
  rw [sum_boole,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_add_distrib,
      ← Diamond.cross h p q] at tot
  change (T.card : ℤ) ≤ common A p q + missed A i j k p + missed A i k j q at tot
  have ct' := f.out h
  refine ⟨p,q,hp,hq,?_⟩
  rcases h.binary p q with blue|red
  · have := blue_pair_red_common 2 b p q ne blue
    have := deficit_nonnegative h p q
    omega
  · have := h.red_cap p q red
    omega

set_option maxHeartbeats 2000000

theorem Page.large (u : Page b A i j k p) (h : Avoiding 2 b A)
    (a : common A i j = 2) (c : common A j k = 2) (e : common A k i = 2)
    (hi : 14 ≤ deg A i) (hh : 14 = deg A i → b ≤ 18)
    (lo : b-5 ≤ deg A j) (hb : b ≤ 20) :
    missed A i j k p ≤ 1 ∧ deg A p + missed A i j k p ≤ 15 ∧
      (deg A i + deg A j = b+10 → deg A p + missed A i j k p ≤ b+10-deg A i) := by
  have a1 := u.adj.rot.side h
  have a2 := u.adj.rot.rot.side h
  have a3 := u.bound
  have a4 := u.nn
  omega

theorem Face.largest (f : Face A i j k) (h : Avoiding 2 b A)
    (hb : 18 ≤ b) (hn : (N:ℤ) = 2*b + 6)
    (a : common A i j = 2) (c : common A j k = 2) (e : common A k i = 2)
    (ij : deg A j ≤ deg A i) (ik : deg A k ≤ deg A i) :
    deg A i + deg A j + deg A k ≤ 2*b + 4 := by
  by_contra! low
  have il := f.side h
  have jl := f.rot.side h
  have kl := f.rot.rot.side h
  have hi : 14 ≤ deg A i := by omega
  have hh : 14 = deg A i → b ≤ 18 := by omega
  have top : b ≤ 20 := by omega
  obtain ⟨p,q,hp,hq,cap⟩ := f.corner h a e
  obtain ⟨p1,p2,p3⟩ := hp.large h a c e hi hh (by omega) top
  obtain ⟨q1,q2,q3⟩ := hq.large h ((Diamond.comm h i k).trans e)
    ((Diamond.comm h k j).trans c) ((Diamond.comm h j i).trans a) hi hh (by omega) top
  rw [a,c,e] at cap
  omega

theorem Face.full (f : Face A i j k) (h : Avoiding 2 b A)
    (hb : 18 ≤ b) (hn : (N:ℤ) = 2*b + 6)
    (a : common A i j = 2) (c : common A j k = 2) (e : common A k i = 2) :
    deg A i + deg A j + deg A k ≤ 2*b + 4 := by
  by_cases first : deg A j ≤ deg A i ∧ deg A k ≤ deg A i
  · exact f.largest h hb hn a c e first.1 first.2
  by_cases second : deg A k ≤ deg A j
  · have := f.rot.largest h hb hn c e a second (by omega)
    omega
  have := f.rot.rot.largest h hb hn e a c (by omega) (by omega)
  omega

end LeapsInBounds.Proofs.BookRamseyB3.Series
