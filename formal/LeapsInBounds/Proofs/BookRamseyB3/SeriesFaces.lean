module

public import LeapsInBounds.Proofs.BookRamseyB3.SeriesLedger

@[expose] public section

/-! Transfer pair charges to ordinary triangles and four-cliques. The
extra term cancels on each edge by interchanging its two pages. -/
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (k4_deg)
namespace LeapsInBounds.Proofs.BookRamseyB3.Series

variable (w : Sheet) {A : Cubic.Mat w.order} {i j k : Fin w.order}

def share (w : Sheet) (A : Cubic.Mat w.order) (i j k : Fin w.order) : ℤ :=
  tri A i j k * (2 * sideCost w (deg A i) (deg A j) (common A i j) +
    Faces.shift (fun d => w.slope*d) A i j k)

theorem on_red (h : Avoiding 2 w.cap A) (e : A i j = 1) :
    (∑ k, share w A i j k) =
      common A i j * (2 * sideCost w (deg A i) (deg A j) (common A i j)) := by
  let g := fun k => 2 * sideCost w (deg A i) (deg A j) (common A i j) +
      Faces.shift (fun d => w.slope*d) A i j k
  have eq : (∑ k, share w A i j k) = ∑ k ∈ redCommon A i j, g k := by
    have he : redCommon A i j = univ.filter (fun k => A i k = 1 ∧ A j k = 1) := by
      ext k
      simp
    rw [he,sum_filter]
    refine sum_congr rfl fun k _ => ?_
    unfold share tri
    rw [h.symm k i,e]
    rcases h.binary i k with a|a <;> rcases h.binary j k with b|b <;> simp [a,b,g]
  rw [eq]
  unfold g
  rw [sum_add_distrib,Faces.swap_shift _ h,add_zero,sum_const,nsmul_eq_mul,card_redCommon h]

theorem charge_edge (v : Valid w) (h : Avoiding 2 w.cap A) (d : ∀ i, stop w (deg A i))
    (hn : (w.order:ℤ) = 2*w.cap+6)
    (i j : Fin w.order) : 4 * term w A i j ≤ ∑ k, share w A i j k := by
  by_cases ne : i=j
  · subst j
    simp [term,share,tri,h.loopless]
  unfold term
  rw [ite_eq_right ne]
  rcases h.binary i j with blue|red
  · have le := card_le_card (show redCommon A i j ⊆ redNeighbors A i from inter_subset_left)
    have le' := card_le_card (show redCommon A i j ⊆ redNeighbors A j from inter_subset_right)
    have := card_redNeighbors h i
    have := card_redNeighbors h j
    have := card_redCommon h i j
    have := blue_pair_red_common 2 w.cap i j ne blue
    have := deficit_nonnegative h i j
    have r := v.blue _ _ (common A i j) (d i) (d j) (by omega) (by omega) (by omega) (by omega)
    simp only [blue,share,tri,zero_mul,sum_const_zero]
    omega
  · rw [on_red w h red,red]
    have := h.red_cap i j red
    have := card_redCommon h i j
    have hc : common A i j = 0 ∨ common A i j = 1 ∨ common A i j = 2 := by omega
    have alone := v.alone _ _ (d i) (d j)
    rcases hc with a|a|a <;> rw [a] <;> unfold sideCost <;> norm_num <;> omega

theorem charge_face (v : Valid w) (h : Avoiding 2 w.cap A) (d : ∀ i, stop w (deg A i))
    (hn : (w.order:ℤ) = 2*w.cap+6) (hb : 18 ≤ w.cap)
    (a : A i j = 1) (b : A j k = 1) (c : A k i = 1) :
    share w A i j k + share w A j k i + share w A k i j ≤ 0 := by
  unfold share
  simp only [tri,a,b,c,one_mul]
  let u := fun x => w.slope * x
  by_cases hex : ∃ l, A i l = 1 ∧ A j l = 1 ∧ A k l = 1
  · obtain ⟨l,p,q,r⟩ := hex
    obtain ⟨e1,t1⟩ := Faces.four_side u h a b c p q r
    obtain ⟨e2,t2⟩ := Faces.four_side u h b c a q r p
    obtain ⟨e3,t3⟩ := Faces.four_side u h c a b r p q
    have hk := k4_deg h a ((h.symm i k).trans c) p b q r
    have h1 := v.clique _ _ (d i) (d j)
    have h2 := v.clique _ _ (d j) (d k)
    have h3 := v.clique _ _ (d k) (d i)
    have ub : deg A i + deg A j + deg A k + deg A l ≤ 2*(w.cap+7) := by omega
    have h4 := mul_le_mul_of_nonneg_left ub v.slope
    rw [e1,e2,e3,t1,t2,t3]
    simp only [sideCost,Faces.U,u]
    norm_num at h4 ⊢
    linarith only [h1,h2,h3,h4]
  · push Not at hex
    have f : Face A i j k := ⟨a,b,c,hex⟩
    have t1 := (Faces.plain_side u h a b c hex).2
    have t2 := (Faces.plain_side u h b c a f.rot.empty).2
    have t3 := (Faces.plain_side u h c a b f.rot.rot.empty).2
    have bound := v.plain _ _ _ _ _ _ (d i) (d j) (d k) (f.admissible w h hb hn)
    unfold faceCost at bound
    rw [t1,t2,t3]
    omega

theorem nonpos (v : Valid w) (h : Avoiding 2 w.cap A) (d : ∀ i, stop w (deg A i))
    (hn : (w.order:ℤ) = 2*w.cap+6) (hb : 18 ≤ w.cap) :
    (∑ i, ∑ j, term w A i j) ≤ 0 := by
  have pt (i j k : Fin w.order) : share w A i j k + share w A j k i + share w A k i j ≤ 0 := by
    by_cases hr : A i j = 1 ∧ A j k = 1 ∧ A k i = 1
    · exact charge_face w v h d hn hb hr.1 hr.2.1 hr.2.2
    rcases h.binary i j with x|x <;> rcases h.binary j k with y|y <;>
      rcases h.binary k i with z|z <;> simp [x,y,z,share,tri] at hr ⊢
  have tot := sum_nonpos (s:=univ) fun i _ => sum_nonpos (s:=univ) fun j _ =>
    sum_nonpos (s:=univ) fun k _ => pt i j k
  simp only [sum_add_distrib] at tot
  change tripleSum (share w A) + tripleSum (fun i j k => share w A j k i) +
    tripleSum (fun i j k => share w A k i j) ≤ 0 at tot
  rw [Faces.rotate (fun i j k => share w A j k i),Faces.rotate (share w A)] at tot
  have le := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    charge_edge w v h d hn i j
  simp only [← mul_sum] at le
  change 4 * (∑ i, ∑ j, term w A i j) ≤ tripleSum (share w A) at le
  omega

theorem exclude (v : Valid w) (h : Avoiding 2 w.cap A) (d : ∀ i, stop w (deg A i))
    (hn : (w.order:ℤ) = 2*w.cap+6) (hb : 18 ≤ w.cap)
    (low : w.low ≤ mass A) (high : mass A ≤ w.high) : False := by
  have := negative w v d low high (by omega)
  have := nonpos w v h d hn hb
  have := ledger w h
  omega

end LeapsInBounds.Proofs.BookRamseyB3.Series
