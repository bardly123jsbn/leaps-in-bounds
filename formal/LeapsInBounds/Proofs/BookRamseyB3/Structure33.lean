module

public import LeapsInBounds.Proofs.BookRamseyB3.Degrees33

@[expose] public section

/-! Degree-class counts and neighbourhoods for the remaining order-33 patterns. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At33
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (k4_deg)
open Finset

variable {A : Mat}

def high (A : Mat) := Finset.univ.filter fun v => deg A v = 12
def low (A : Mat) := Finset.univ.filter fun v => deg A v = 11
def nb (A : Mat) (u : V) := high A ∩ redNeighbors A u
def hc (A : Mat) (u : V) : ℤ := (nb A u).card

@[simp] theorem high_iff {v : V} : v ∈ high A ↔ deg A v = 12 := by simp [high]
@[simp] theorem low_iff {v : V} : v ∈ low A ↔ deg A v = 11 := by simp [low]
@[simp] theorem nb_iff {u v : V} : v ∈ nb A u ↔ deg A v = 12 ∧ A u v = 1 := by simp [nb]

theorem high_ind (h : Avoiding 2 13 A) (i : V) : ind (high A) i = deg A i - 11 := by
  rcases degree h i with h' | h' <;> simp [ind,h']

theorem high_card (h : Avoiding 2 13 A) : ((high A).card : ℤ) = mass A - 363 := by
  rw [← sum_ind]
  simp only [high_ind h,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold mass
  norm_num [V]

theorem inner_sum (h : Avoiding 2 13 A) (u : V) (T : Finset V) :
    (∑ v ∈ T, A u v) = ((T ∩ redNeighbors A u).card : ℤ) := by
  have e (j : V) : A u j = ind (redNeighbors A u) j := by
    rcases h.binary u j with x | x <;> simp [ind,x]
  simp only [e, ind, ← sum_filter, sum_const,nsmul_eq_mul,mul_one]
  congr 2

theorem hc_eq (h : Avoiding 2 13 A) (i : V) :
    hc A i = ∑ j, A i j * ind (high A) j := by
  unfold ind
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact (inner_sum h i (high A)).symm

theorem hc_sum (h : Avoiding 2 13 A) : (∑ i, hc A i) = 12*((high A).card : ℤ) := by
  have r (i : V) : hc A i = ∑ j ∈ high A, A i j := (inner_sum h i _).symm
  simp_rw [r]
  rw [sum_comm]
  have e : ∀ i ∈ high A, (∑ j, A j i) = 12 := by
    intro i hi
    simp_rw [fun j => h.symm j i]
    exact high_iff.mp hi
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_comm]

theorem row_class (h : Avoiding 2 13 A) (i : V) :
    rowDeficit 2 13 A i = 30*deg A i + mass A - 576 - deg A i^2 - 2*hc A i := by
  have s : hc A i = (∑ j, A i j * deg A j) - deg A i * 11 := by
    rw [hc_eq h]
    simp only [high_ind h,mul_sub,sum_sub_distrib,← sum_mul]
    rfl
  rw [row,s]
  ring

theorem no_four (h : Avoiding 2 13 A) {i j k : V}
    (a : A i j = 1) (b : A j k = 1) (c : A k i = 1)
    (l : V) (p : A i l = 1) (q : A j l = 1) (r : A k l = 1) : False := by
  have hk := k4_deg h a ((h.symm i k).trans c) p b q r
  have d := degree h i
  have e := degree h j
  have f := degree h k
  have g := degree h l
  omega

theorem high_edge (h : Avoiding 2 13 A) {i j : V} (hi : deg A i = 12)
    (hj : deg A j = 12) (e : A i j = 1) : common A i j ≤ 1 := by
  by_contra! large
  have hn := card_redCommon h i j
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (redCommon A i j).card by omega)
  obtain ⟨p,q⟩ := mem_redCommon.mp hk
  have t := (h.symm k i).trans p
  have d := Diamond.side h e q t (no_four h e q t)
  have v := h.red_cap j k q
  have w := h.red_cap k i t
  omega

theorem cost (h : Avoiding 2 13 A) {i j : V} (hi : deg A i = 12) :
    A i j * ind (high A) j ≤ A i j * (2 - common A i j) := by
  rcases h.binary i j with e | e
  · simp [e]
  have m := h.red_cap i j e
  by_cases hj : deg A j = 12
  · have := high_edge h hi hj e
    simp [ind,e,hj]
    omega
  simp [ind,e,hj]
  omega

theorem loss_lo (h : Avoiding 2 13 A) (i : V) : 0 ≤ loss A i := by
  apply sum_nonneg
  intro j _
  rcases h.binary i j with e | e
  · simp [e]
  rw [e,one_mul]
  have := h.red_cap i j e
  omega

theorem loss_hi (h : Avoiding 2 13 A) {i : V} (hi : deg A i = 12) : hc A i ≤ loss A i := by
  rw [hc_eq h]
  exact sum_le_sum fun j _ => cost h hi

theorem possibilities (h : Avoiding 2 13 A) (hl : ∃ i, deg A i = 11) :
    mass A = 378 ∨ mass A = 380 := by
  obtain ⟨i,hi⟩ := hl
  obtain ⟨z,hz⟩ := mass_even h
  have t {W : Weights} (hw : check W = true) (h12 : gap W (mass A) 12 = 0) :
      gap W (mass A) 11 ≤ 0 := by
    by_contra! bad
    have hp (j : V) : 0 ≤ gap W (mass A) (deg A j) := by
      rcases degree h j with he | he <;> rw [he] <;> omega
    have hh := (single_le_sum (f := fun j => gap W (mass A) (deg A j))
        (fun j _ => hp j) (mem_univ i)).trans (gap_sum hw h)
    rw [hi] at hh
    omega
  have hp := t checkPlus (by norm_num [gap,outer,beta])
  have hm := t checkMinus (by norm_num [gap,outer,beta])
  norm_num [gap,outer,beta] at hp hm
  omega

theorem incidence (h : Avoiding 2 13 A) (i : V) :
    (deg A i = 11 → 2*hc A i ≤ mass A - 368) ∧
    (deg A i = 12 → 3*hc A i ≤ mass A - 360) := by
  have pos := slack_nonneg h i
  unfold slack at pos
  rw [row_class h] at pos
  constructor
  · intro hi
    have t := loss_lo h i
    rw [hi] at pos
    norm_num at pos
    omega
  · intro hi
    have t := loss_hi h hi
    rw [hi] at pos
    norm_num at pos
    omega

theorem mixed (h : Avoiding 2 13 A) (hl : ∃ i, deg A i = 11) : mass A = 378 := by
  rcases possibilities h hl with hm | hm
  · exact hm
  have hi (i : V) : hc A i ≤ 6 := by
    have hp := incidence h i
    have := degree h i
    omega
  have t := sum_le_sum (s := univ) fun i _ => hi i
  rw [hc_sum h,high_card h,hm,sum_const,card_univ,Fintype.card_fin] at t
  norm_num at t

theorem nb_count (h : Avoiding 2 13 A) (hm : mass A = 378) (i : V) :
    hc A i = deg A i - 6 := by
  have lo (v : V) : hc A v ≤ deg A v - 6 := by
    have he := degree h v
    have hp := incidence h v
    omega
  have eq : (∑ v, hc A v) = ∑ v, (deg A v - 6) := by
    rw [hc_sum h,high_card h,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
    unfold mass at hm ⊢
    rw [hm]
    norm_num
  exact (sum_eq_sum_iff_of_le (fun j _ => lo j)).mp eq i (mem_univ i)

end LeapsInBounds.Proofs.BookRamseyB3.At33
