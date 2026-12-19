import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.Ramsey513.Red
import LeapsInBounds.Proofs.Ramsey513.B0
import LeapsInBounds.Proofs.Ramsey513.B1
import LeapsInBounds.Proofs.Ramsey513.B2
import LeapsInBounds.Proofs.Ramsey513.B3

/-!
# LeapsInBounds.Proofs.Ramsey513 — Pure-Kernel Lean 4 Proofs of `R(5, 13) >= 241` & `R(9, 14) >= 961`

1. Proves `LeapsInBounds.Ramsey.LowerBound 5 13 241` by exhibiting the explicit closed-form
   240-vertex algebraic `(5, 13)`-Ramsey graph `adj240` (`Z_3 × F_79` cubic-residue coset
   construction plus 3 block-uniform apexes; identical to `ramsey-5-13-lower-241.g6`, SHA-256
   `e433862d14af2dd95538927ad5180b0e6c1ee44884481f755ce804a027470087`).
   The full verified order-6,162 automorphism group (`powT`, `powR`, `powH`) reduces both
   `K_5`-freeness and blue `K_13`-freeness to 6 red orbits (20 nodes) and 8 blue orbits
   (13,448 nodes, 83,749 peels), checked directly in the Lean 4 kernel by `checkAuto4` over
   4×60-bit unboxed masks (`M4`) across 5 parallel shards (`Red`, `B0`..`B3`).

2. Proves the general Theorem 9 of Xu, Xie, Exoo, and Radziszowski (*Electron. J. Combin.*
   11(1), 2004, #R35):
     `R(2k - 1, l) >= 4 * R(k, l - 1) - 3` for all `k >= 2`, `l >= 5`,
   and instantiates it with `lower` (`k = 5, l = 14, n = 240`) to obtain
   `LeapsInBounds.Ramsey.LowerBound 9 14 961` (`+32` over `929`).

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.Ramsey513

open LeapsInBounds.Proofs.RamseyTwin

/-! ### Part 1: Orbit Reduction & Pure-Kernel Proof of `R(5, 13) >= 241` -/

theorem adj240_symm_irr : IsSymmIrr 240 adj240 :=
  ⟨fun u => adj240Nat_irr u.val, fun u v => adj240Nat_symm u.val v.val⟩

private def findMinIdx : ∀ (n : Nat), (Fin (n + 1) → Nat) → Fin (n + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, key =>
    let prev := findMinIdx n (fun i => key ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)
    let prev' : Fin (n + 2) := ⟨prev.val, Nat.lt_trans prev.isLt (Nat.lt_succ_self _)⟩
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self _⟩
    if key last < key prev' then last else prev'

private theorem findMinIdx_le : ∀ (n : Nat) (key : Fin (n + 1) → Nat) (j : Fin (n + 1)),
    key (findMinIdx n key) ≤ key j
  | 0, _, j => by
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hj; exact Nat.le_refl _
  | n + 1, key, j => by
    unfold findMinIdx
    let k' : Fin (n + 1) → Nat := fun i => key ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
    let prev := findMinIdx n k'
    let prev' : Fin (n + 2) := ⟨prev.val, Nat.lt_trans prev.isLt (Nat.lt_succ_self _)⟩
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self _⟩
    have hprev : ∀ i : Fin (n + 1), key prev' ≤ k' i := findMinIdx_le n k'
    dsimp only
    split
    · next hlt =>
      if hj : j.val = n + 1 then
        have hjeq : j = last := Fin.ext hj
        rw [hjeq]
      else
        have hjlt : j.val < n + 1 := by omega
        have hle := hprev ⟨j.val, hjlt⟩
        have heq : k' ⟨j.val, hjlt⟩ = key j := rfl
        rw [heq] at hle
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hle)
    · next hlt =>
      if hj : j.val = n + 1 then
        have hjeq : j = last := Fin.ext hj
        rw [hjeq]; dsimp only [last, prev'] at hlt ⊢; omega
      else
        exact hprev ⟨j.val, by omega⟩

private def findLt237 {k : Nat} (f : Fin k → Fin 240) : (m : Nat) → m ≤ k → Option (Fin k)
  | 0, _ => none
  | m + 1, hm =>
    if (f ⟨m, hm⟩).val < 237 then some ⟨m, hm⟩
    else findLt237 f m (Nat.le_of_lt hm)

private theorem findLt237_some {k : Nat} (f : Fin k → Fin 240) :
    ∀ (m : Nat) (hm : m ≤ k) (idx : Fin k), findLt237 f m hm = some idx → (f idx).val < 237
  | 0, _, _, h => by cases h
  | m + 1, hm, idx, h => by
    simp only [findLt237] at h
    split at h
    · next hlt => cases h; exact hlt
    · exact findLt237_some f m (Nat.le_of_lt hm) idx h

private theorem findLt237_none {k : Nat} (f : Fin k → Fin 240) :
    ∀ (m : Nat) (hm : m ≤ k), findLt237 f m hm = none → ∀ i : Fin k, i.val < m → 237 ≤ (f i).val
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, hnone, i, hi => by
    simp only [findLt237] at hnone
    split at hnone
    · cases hnone
    · next hge =>
      if him : i.val = m then
        have hieq : i = ⟨m, hm⟩ := Fin.ext him
        subst hieq; omega
      else
        exact findLt237_none f m (Nat.le_of_lt hm) hnone i (by omega)

/-- Any injective clique of size `k ≥ 4` in `Fin 240` contains a base vertex `< 237` (only 3 apexes exist). -/
private theorem exists_base_vertex {k : Nat} (hk : 3 < k) (f : Fin k → Fin 240)
    (hinj : ∀ i j : Fin k, i ≠ j → f i ≠ f j) :
    ∃ i0 : Fin k, (f i0).val < 237 := by
  match hf : findLt237 f k (Nat.le_refl _) with
  | some i0 => exact ⟨i0, findLt237_some f k (Nat.le_refl _) i0 hf⟩
  | none =>
    exfalso
    have hall : ∀ i : Fin k, 237 ≤ (f i).val := fun i => findLt237_none f k (Nat.le_refl _) hf i i.isLt
    let g : Fin k → Fin 3 := fun i => ⟨(f i).val - 237, by have := (f i).isLt; have := hall i; omega⟩
    obtain ⟨i, j, hij, hge⟩ := pigeonhole_lt hk g
    have hveq : (f i).val - 237 = (f j).val - 237 := congrArg Fin.val hge
    have hi := hall i; have hj := hall j
    exact hinj i j hij (Fin.ext (by omega))

theorem baseB_1 : NoCliqueM4 rowB4 11 maskBaseB_1 := by
  have hbd0 : maskBaseB_1.bounded := ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨h0, hbd1⟩ := checkPeelChunk4_sound rowB4 rowR4 rowR4_nonAdj rowB4_symm 10 vsB1_0 maskBaseB_1 hbd0 chk_b1_chunk0
  obtain ⟨h1, hbd2⟩ := checkPeelChunk4_sound rowB4 rowR4 rowR4_nonAdj rowB4_symm 10 vsB1_1 (clearList4 vsB1_0 maskBaseB_1) hbd1 chk_b1_chunk1
  exact h0 (h1 (checkAuto4_sound rowB4 rowR4 rowR4_nonAdj rowB4_symm 11 _ hbd2 chk_b1_tail))

private def baseRedMask (oid : Nat) : M4 :=
  match oid with
  | 0 => maskBaseR_0
  | 3 => maskBaseR_3
  | 5 => maskBaseR_5
  | 7 => maskBaseR_7
  | 10 => maskBaseR_10
  | 11 => maskBaseR_11
  | _ => ⟨0, 0, 0, 0⟩

private def baseBlueMask (oid : Nat) : M4 :=
  match oid with
  | 1 => maskBaseB_1
  | 2 => maskBaseB_2
  | 4 => maskBaseB_4
  | 6 => maskBaseB_6
  | 8 => maskBaseB_8
  | 9 => maskBaseB_9
  | 12 => maskBaseB_12
  | 13 => maskBaseB_13
  | _ => ⟨0, 0, 0, 0⟩

private theorem baseRed_no (oid : Nat) (ho : oid < 14) (hadj : adj240Nat 0 (repOf oid) = true) :
    NoCliqueM4 rowR4 3 (baseRedMask oid) := by
  match oid with
  | 0 => exact baseR_0
  | 1 => exact absurd hadj (by decide)
  | 2 => exact absurd hadj (by decide)
  | 3 => exact baseR_3
  | 4 => exact absurd hadj (by decide)
  | 5 => exact baseR_5
  | 6 => exact absurd hadj (by decide)
  | 7 => exact baseR_7
  | 8 => exact absurd hadj (by decide)
  | 9 => exact absurd hadj (by decide)
  | 10 => exact baseR_10
  | 11 => exact baseR_11
  | 12 => exact absurd hadj (by decide)
  | 13 => exact absurd hadj (by decide)
  | _ + 14 => omega

private theorem baseBlue_no (oid : Nat) (ho : oid < 14) (hadj : adj240Nat 0 (repOf oid) = false) :
    NoCliqueM4 rowB4 11 (baseBlueMask oid) := by
  match oid with
  | 0 => exact absurd hadj (by decide)
  | 1 => exact baseB_1
  | 2 => exact baseB_2
  | 3 => exact absurd hadj (by decide)
  | 4 => exact baseB_4
  | 5 => exact absurd hadj (by decide)
  | 6 => exact baseB_6
  | 7 => exact absurd hadj (by decide)
  | 8 => exact baseB_8
  | 9 => exact baseB_9
  | 10 => exact absurd hadj (by decide)
  | 11 => exact absurd hadj (by decide)
  | 12 => exact baseB_12
  | 13 => exact baseB_13
  | _ + 14 => omega

private theorem baseRed_sub : ∀ oid : Fin 14, adj240Nat 0 (repOf oid.val) = true →
    ∀ v : Fin 240, v.val ≠ 0 → v.val ≠ repOf oid.val → oidOf v.val ≥ oid.val →
    adj240Nat 0 v.val = true → adj240Nat (repOf oid.val) v.val = true →
    (baseRedMask oid.val).testBit v.val = true := by decide

private theorem baseBlue_sub : ∀ oid : Fin 14, adj240Nat 0 (repOf oid.val) = false →
    ∀ v : Fin 240, v.val ≠ 0 → v.val ≠ repOf oid.val → oidOf v.val ≥ oid.val →
    adj240Nat 0 v.val = false → adj240Nat (repOf oid.val) v.val = false →
    (baseBlueMask oid.val).testBit v.val = true := by decide

private theorem adj_row4_eq (val : Bool) (u v : Nat) (hu : u < 240) (hv : v < 240) (hne : u ≠ v)
    (h : adj240Nat u v = val) :
    ((if val then rowR4 else rowB4) (u / 60) (u % 60)).testBit v = true := by
  have hd : u / 60 < 4 := by omega
  have hr : u % 60 < 60 := Nat.mod_lt u (by omega)
  have hu_eq : 60 * (u / 60) + u % 60 = u := by omega
  cases val
  · simp only [Bool.false_eq_true, ite_false]
    rw [rowB4_testBit _ _ v hd hr, hu_eq]; simp [hv, hne, h]
  · simp only [ite_true]
    rw [rowR4_testBit _ _ v hd hr, hu_eq]; simp [hv, h]

private theorem no_mono_via_orbits (m : Nat) (val : Bool) (hm : 1 < m)
    (hNo : ∀ oid : Nat, oid < 14 → adj240Nat 0 (repOf oid) = val →
      NoCliqueM4 (if val then rowR4 else rowB4) m ((if val then baseRedMask else baseBlueMask) oid))
    (hSub : ∀ oid : Fin 14, adj240Nat 0 (repOf oid.val) = val →
      ∀ v : Fin 240, v.val ≠ 0 → v.val ≠ repOf oid.val → oidOf v.val ≥ oid.val →
      adj240Nat 0 v.val = val → adj240Nat (repOf oid.val) v.val = val →
      ((if val then baseRedMask else baseBlueMask) oid.val).testBit v.val = true) :
    ¬ HasMonoClique 240 (m + 2) adj240 val := by
  rintro ⟨f, hinj, hadj⟩
  obtain ⟨i0, hi0_lt⟩ := exists_base_vertex (by omega : 3 < m + 2) f hinj
  let t0 := (79 - (f i0).val % 79) % 79
  let r0 := (3 - (f i0).val / 79) % 3
  let g1 : Fin (m + 2) → Nat := fun i => powR r0 (powT t0 (f i).val)
  have hg1_lt : ∀ i, g1 i < 240 := fun i => powR_lt r0 (powT t0 (f i).val)
  have hg1_inj : ∀ i j, i ≠ j → g1 i ≠ g1 j := fun i j hij heq =>
    hinj i j hij (Fin.ext (powT_inj t0 _ _ (powR_inj r0 _ _ (powT_lt t0 _ (f i).isLt) (powT_lt t0 _ (f j).isLt) heq)))
  have hg1_adj : ∀ i j, i ≠ j → adj240Nat (g1 i) (g1 j) = val := fun i j hij => by
    dsimp only [g1]
    rw [powR_aut r0 _ _ (powT_lt t0 _ (f i).isLt) (powT_lt t0 _ (f j).isLt), powT_aut t0]
    exact hadj i j hij
  have hg1_zero : g1 i0 = 0 := by
    dsimp only [g1, powR, powT, t0, r0]
    have hpt := powT_lt237 ((79 - (f i0).val % 79) % 79) (f i0).val hi0_lt
    unfold powT at hpt
    simp only [hi0_lt, ite_true] at hpt ⊢
    have hmod0 : ((f i0).val % 79 + (79 - (f i0).val % 79) % 79) % 79 = 0 := by omega
    rw [hmod0, Nat.add_zero]
    have hlt2 : (f i0).val / 79 * 79 < 237 := by omega
    simp only [hlt2, ite_true]
    have hdiv : ((f i0).val / 79 * 79) / 79 = (f i0).val / 79 := by omega
    have hrem : ((f i0).val / 79 * 79) % 79 = 0 := by omega
    rw [hdiv, hrem, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
    have hblk0 : ((f i0).val / 79 + (3 - (f i0).val / 79) % 3) % 3 = 0 := by omega
    rw [hblk0, Nat.zero_mul]
  let g2 : Fin (m + 1) → Nat := fun j => g1 (fSkip (m + 1) i0 j)
  have hg2_lt : ∀ j, g2 j < 240 := fun j => hg1_lt _
  have hg2_ne0 : ∀ j, g2 j ≠ 0 := fun j => by
    rw [← hg1_zero]; exact hg1_inj _ _ (fSkip_ne (m + 1) i0 j)
  have hg2_inj : ∀ a b, a ≠ b → g2 a ≠ g2 b := fun a b hab =>
    hg1_inj _ _ (fun heq => hab (fSkip_inj (m + 1) i0 heq))
  have hg2_adj0 : ∀ j, adj240Nat 0 (g2 j) = val := fun j => by
    rw [← hg1_zero]; exact hg1_adj i0 _ (Ne.symm (fSkip_ne (m + 1) i0 j))
  have hg2_adj : ∀ a b, a ≠ b → adj240Nat (g2 a) (g2 b) = val := fun a b hab =>
    hg1_adj _ _ (fun heq => hab (fSkip_inj (m + 1) i0 heq))
  let p := findMinIdx m (fun j => oidOf (g2 j))
  have hp_min : ∀ j : Fin (m + 1), oidOf (g2 p) ≤ oidOf (g2 j) := findMinIdx_le m (fun j => oidOf (g2 j))
  let oid := oidOf (g2 p)
  have hoid_lt : oid < 14 := oidOf_lt14 (g2 p) (hg2_lt p)
  let hh := if g2 p < 237 then opow79 (g2 p % 79) else 0
  have hp_rep : powH hh (g2 p) = repOf oid := powH_hits_repOf (g2 p) (hg2_lt p) (hg2_ne0 p)
  have hrep_adj0 : adj240Nat 0 (repOf oid) = val := by
    rw [← hp_rep, ← powH_zero hh, powH_aut hh]; exact hg2_adj0 p
  let g3 : Fin m → Nat := fun q => powH hh (g2 (fSkip m p q))
  refine hNo oid hoid_lt hrep_adj0 g3 ?_ ?_ ?_
  · intro q
    have hlt := powH_lt hh _ (hg2_lt (fSkip m p q))
    have hne0 : g3 q ≠ 0 := by
      dsimp only [g3]; rw [← powH_zero hh]
      exact fun heq => hg2_ne0 _ (powH_inj hh _ _ heq)
    have hnerep : g3 q ≠ repOf oid := by
      dsimp only [g3]; rw [← hp_rep]
      exact fun heq => hg2_inj _ _ (fSkip_ne m p q) (powH_inj hh _ _ heq)
    have hoid_ge : oidOf (g3 q) ≥ oid := by
      dsimp only [g3]; rw [powH_preserves_oid]; exact hp_min (fSkip m p q)
    have ha0 : adj240Nat 0 (g3 q) = val := by
      dsimp only [g3]; rw [← powH_zero hh, powH_aut hh]; exact hg2_adj0 (fSkip m p q)
    have harep : adj240Nat (repOf oid) (g3 q) = val := by
      dsimp only [g3]; rw [← hp_rep, powH_aut hh]; exact hg2_adj p _ (Ne.symm (fSkip_ne m p q))
    exact hSub ⟨oid, hoid_lt⟩ hrep_adj0 ⟨g3 q, hlt⟩ hne0 hnerep hoid_ge ha0 harep
  · intro a b hab heq
    exact hg2_inj _ _ (fun h => hab (fSkip_inj m p h)) (powH_inj hh _ _ heq)
  · intro a b hab
    have hne : g3 a ≠ g3 b := fun heq =>
      hg2_inj _ _ (fun h => hab (fSkip_inj m p h)) (powH_inj hh _ _ heq)
    have ha : adj240Nat (g3 a) (g3 b) = val := by
      dsimp only [g3]; rw [powH_aut hh]
      exact hg2_adj _ _ (fun h => hab (fSkip_inj m p h))
    exact adj_row4_eq val (g3 a) (g3 b) (powH_lt hh _ (hg2_lt _)) (powH_lt hh _ (hg2_lt _)) hne ha

theorem no_red_K5_240 : ¬ HasMonoClique 240 5 adj240 true :=
  no_mono_via_orbits 3 true (by omega) baseRed_no baseRed_sub

theorem no_blue_K13_240 : ¬ HasMonoClique 240 13 adj240 false :=
  no_mono_via_orbits 11 false (by omega) baseBlue_no baseBlue_sub

/-- **Main Theorem (`R(5, 13) >= 241`):** Classical two-color Ramsey lower bound. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 5 13 241 :=
  lowerBound_of_ramsey adj240 adj240_symm_irr no_red_K5_240 no_blue_K13_240

/-! ### Part 2: Xu–Xie–Exoo–Radziszowski (2004) Theorem 9 & `R(9, 14) >= 961` -/

private theorem card_lt_of_cliqueFree {α : Type*} [DecidableEq α] {G : SimpleGraph α} {m : Nat}
    (hfree : G.CliqueFree m) {s : Finset α} (hcl : G.IsClique (s : Set α)) : s.card < m := by
  by_contra hge
  have hle : m ≤ s.card := Nat.le_of_not_lt hge
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hle
  exact hfree t ⟨fun a ha b hb hab => hcl (htsub ha) (htsub hb) hab, htcard⟩

/-- Four-copy doubling graph of Xu–Xie–Exoo–Radziszowski (2004) Theorem 9 on `Fin (4 * n)`. -/
private def doublingGraph {n : Nat} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (4 * n)) where
  Adj u v :=
    let cu := u.val / n
    let cv := v.val / n
    let xu : Fin n := ⟨u.val % n, Nat.mod_lt _ hn⟩
    let xv : Fin n := ⟨v.val % n, Nat.mod_lt _ hn⟩
    if cu = cv then G.Adj xu xv
    else if cu / 2 = cv / 2 then xu ≠ xv
    else xu = xv ∨ G.Adj xu xv
  symm := ⟨by
    intro u v h
    dsimp only at h ⊢
    if h1 : u.val / n = v.val / n then
      simp only [h1, ite_true] at h
      simp only [h1.symm, ite_true]
      exact G.symm.symm _ _ h
    else
      simp only [h1, ite_false] at h
      simp only [Ne.symm h1, ite_false]
      if h2 : (u.val / n) / 2 = (v.val / n) / 2 then
        simp only [h2, ite_true] at h
        simp only [h2.symm, ite_true]
        exact Ne.symm h
      else
        simp only [h2, ite_false] at h
        simp only [Ne.symm h2, ite_false]
        rcases h with heq | hadj
        · exact Or.inl heq.symm
        · exact Or.inr (G.symm.symm _ _ hadj)⟩
  loopless := ⟨by
    intro u h
    dsimp only at h
    simp only [ite_true] at h
    exact G.loopless.irrefl _ h⟩

private def copySlice {n : Nat} (hn : 0 < n) (t : Finset (Fin (4 * n))) (i : Nat) : Finset (Fin n) :=
  (t.filter (fun u => u.val / n = i)).image (fun u => ⟨u.val % n, Nat.mod_lt _ hn⟩)

private theorem mem_copySlice {n : Nat} (hn : 0 < n) (t : Finset (Fin (4 * n))) (i : Nat) (x : Fin n) :
    x ∈ copySlice hn t i ↔ ∃ u ∈ t, u.val / n = i ∧ (⟨u.val % n, Nat.mod_lt _ hn⟩ : Fin n) = x := by
  simp [copySlice, and_assoc]

private theorem card_copySlice {n : Nat} (hn : 0 < n) (t : Finset (Fin (4 * n))) (i : Nat) :
    (copySlice hn t i).card = (t.filter (fun u => u.val / n = i)).card := by
  unfold copySlice
  refine Finset.card_image_of_injOn ?_
  intro u hu v hv heq
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
  have hmod : u.val % n = v.val % n := by simpa using congrArg Fin.val heq
  have hdiv : u.val / n = v.val / n := hu.2.trans hv.2.symm
  exact Fin.ext (by
    have h1 := Nat.div_add_mod u.val n
    have h2 := Nat.div_add_mod v.val n
    rw [hdiv, hmod] at h1
    omega)

private theorem card_eq_sum_copySlices {n : Nat} (hn : 0 < n) (t : Finset (Fin (4 * n))) :
    t.card = (copySlice hn t 0).card + (copySlice hn t 1).card +
             (copySlice hn t 2).card + (copySlice hn t 3).card := by
  rw [card_copySlice, card_copySlice, card_copySlice, card_copySlice]
  let f0 := t.filter (fun u => u.val / n = 0)
  let f1 := t.filter (fun u => u.val / n = 1)
  let f2 := t.filter (fun u => u.val / n = 2)
  let f3 := t.filter (fun u => u.val / n = 3)
  have hd01 : Disjoint f0 f1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
  have hd012 : Disjoint (f0 ∪ f1) f2 := by
    rw [Finset.disjoint_left]
    intro u hu h2
    simp only [Finset.mem_union, Finset.mem_filter, f0, f1, f2] at hu h2
    rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd0123 : Disjoint (f0 ∪ f1 ∪ f2) f3 := by
    rw [Finset.disjoint_left]
    intro u hu h3
    simp only [Finset.mem_union, Finset.mem_filter, f0, f1, f2, f3] at hu h3
    rcases hu with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
  have hunion : t = f0 ∪ f1 ∪ f2 ∪ f3 := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, f0, f1, f2, f3]
    constructor
    · intro hu
      have hlt : u.val / n < 4 := Nat.div_lt_of_lt_mul (by have := u.isLt; omega)
      match h : u.val / n with
      | 0 => exact Or.inl (Or.inl (Or.inl ⟨hu, rfl⟩))
      | 1 => exact Or.inl (Or.inl (Or.inr ⟨hu, rfl⟩))
      | 2 => exact Or.inl (Or.inr ⟨hu, rfl⟩)
      | 3 => exact Or.inr ⟨hu, rfl⟩
      | _ + 4 => omega
    · intro hu
      rcases hu with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01]

/-- **Theorem 9 of Xu, Xie, Exoo, and Radziszowski (*Electron. J. Combin.* 11(1), 2004, #R35):**
`R(2k - 1, l) >= 4 * R(k, l - 1) - 3` for all `k >= 2` and `l >= 5`. -/
theorem xu_xie_exoo_radziszowski_thm9 (k l n : Nat) (hk : 2 ≤ k) (hl : 5 ≤ l) :
    LeapsInBounds.Ramsey.LowerBound k (l - 1) (n + 1) →
    LeapsInBounds.Ramsey.LowerBound (2 * k - 1) l (4 * n + 1) := by
  rintro ⟨G, hR, hB⟩
  dsimp only [LeapsInBounds.Ramsey.LowerBound, Nat.add_sub_cancel] at hR hB ⊢
  cases n with
  | zero =>
    refine ⟨⊥, ?_, ?_⟩
    · intro t ht; have h0 := Finset.card_le_univ t; rw [Fintype.card_fin] at h0; have := ht.2; omega
    · intro t ht; have h0 := Finset.card_le_univ t; rw [Fintype.card_fin] at h0; have := ht.2; omega
  | succ m =>
    let n := m + 1
    have hn : 0 < n := Nat.succ_pos m
    let H := doublingGraph hn G
    refine ⟨H, ?_, ?_⟩
    · -- No red (2k - 1)-clique in H
      intro t ht
      let S0 := copySlice hn t 0
      let S1 := copySlice hn t 1
      let S2 := copySlice hn t 2
      let S3 := copySlice hn t 3
      have hadj_same : ∀ i, ∀ x ∈ copySlice hn t i, ∀ y ∈ copySlice hn t i, x ≠ y → G.Adj x y := by
        intro i x hx y hy hxy
        obtain ⟨u, hut, hcu, hxu⟩ := (mem_copySlice hn t i x).mp hx
        obtain ⟨v, hvt, hcv, hyv⟩ := (mem_copySlice hn t i y).mp hy
        have huv : u ≠ v := fun heq => hxy (by rw [← hxu, ← hyv, heq])
        have ha := ht.1 hut hvt huv
        dsimp only [H, doublingGraph] at ha
        rw [hcu, hcv] at ha; simp only [ite_true] at ha
        rwa [hxu, hyv] at ha
      have hadj_cross : ∀ i j, i / 2 ≠ j / 2 →
          ∀ x ∈ copySlice hn t i, ∀ y ∈ copySlice hn t j, x ≠ y → G.Adj x y := by
        intro i j hij x hx y hy hxy
        obtain ⟨u, hut, hcu, hxu⟩ := (mem_copySlice hn t i x).mp hx
        obtain ⟨v, hvt, hcv, hyv⟩ := (mem_copySlice hn t j y).mp hy
        have hne_ij : i ≠ j := fun heq => hij (by rw [heq])
        have huv : u ≠ v := fun heq => hne_ij (by rw [← hcu, ← hcv, heq])
        have ha := ht.1 hut hvt huv
        dsimp only [H, doublingGraph] at ha
        rw [hcu, hcv] at ha; simp only [hne_ij, hij, ite_false] at ha
        rw [hxu, hyv] at ha
        rcases ha with heq | hadj
        · exact absurd heq hxy
        · exact hadj
      have hdisj_partner : ∀ i j, i ≠ j → i / 2 = j / 2 →
          Disjoint (copySlice hn t i) (copySlice hn t j) := by
        intro i j hij hhalf
        rw [Finset.disjoint_left]
        intro x hxi hxj
        obtain ⟨u, hut, hcu, hxu⟩ := (mem_copySlice hn t i x).mp hxi
        obtain ⟨v, hvt, hcv, hyv⟩ := (mem_copySlice hn t j x).mp hxj
        have huv : u ≠ v := fun heq => hij (by rw [← hcu, ← hcv, heq])
        have ha := ht.1 hut hvt huv
        dsimp only [H, doublingGraph] at ha
        rw [hcu, hcv] at ha; simp only [hij, hhalf, ite_false, ite_true] at ha
        exact ha (hxu.trans hyv.symm)
      have h01 : Disjoint S0 S1 := hdisj_partner 0 1 (by omega) (by omega)
      have h23 : Disjoint S2 S3 := hdisj_partner 2 3 (by omega) (by omega)
      have hclA : G.IsClique ((S0 ∪ S2 ∪ (S1 ∩ S3) : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_inter] at hx hy
        rcases hx with (hx0 | hx2) | ⟨hx1, hx3⟩ <;> rcases hy with (hy0 | hy2) | ⟨hy1, hy3⟩
        · exact hadj_same 0 x hx0 y hy0 hxy
        · exact hadj_cross 0 2 (by omega) x hx0 y hy2 hxy
        · exact hadj_cross 0 3 (by omega) x hx0 y hy3 hxy
        · exact hadj_cross 2 0 (by omega) x hx2 y hy0 hxy
        · exact hadj_same 2 x hx2 y hy2 hxy
        · exact hadj_cross 2 1 (by omega) x hx2 y hy1 hxy
        · exact hadj_cross 3 0 (by omega) x hx3 y hy0 hxy
        · exact hadj_cross 1 2 (by omega) x hx1 y hy2 hxy
        · exact hadj_same 1 x hx1 y hy1 hxy
      have hclB : G.IsClique ((S1 ∪ S3 ∪ (S0 ∩ S2) : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_inter] at hx hy
        rcases hx with (hx1 | hx3) | ⟨hx0, hx2⟩ <;> rcases hy with (hy1 | hy3) | ⟨hy0, hy2⟩
        · exact hadj_same 1 x hx1 y hy1 hxy
        · exact hadj_cross 1 3 (by omega) x hx1 y hy3 hxy
        · exact hadj_cross 1 2 (by omega) x hx1 y hy2 hxy
        · exact hadj_cross 3 1 (by omega) x hx3 y hy1 hxy
        · exact hadj_same 3 x hx3 y hy3 hxy
        · exact hadj_cross 3 0 (by omega) x hx3 y hy0 hxy
        · exact hadj_cross 2 1 (by omega) x hx2 y hy1 hxy
        · exact hadj_cross 0 3 (by omega) x hx0 y hy3 hxy
        · exact hadj_same 0 x hx0 y hy0 hxy
      have hltA : (S0 ∪ S2 ∪ (S1 ∩ S3)).card < k := card_lt_of_cliqueFree hR hclA
      have hltB : (S1 ∪ S3 ∪ (S0 ∩ S2)).card < k := card_lt_of_cliqueFree hR hclB
      have hdA : Disjoint (S0 ∪ S2) (S1 ∩ S3) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_inter] at hx1 hx2
        rcases hx1 with hx0 | hx2'
        · exact Finset.disjoint_left.mp h01 hx0 hx2.1
        · exact Finset.disjoint_left.mp h23 hx2' hx2.2
      have hdB : Disjoint (S1 ∪ S3) (S0 ∩ S2) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_inter] at hx1 hx2
        rcases hx1 with hx1' | hx3
        · exact Finset.disjoint_left.mp h01 hx2.1 hx1'
        · exact Finset.disjoint_left.mp h23 hx2.2 hx3
      rw [Finset.card_union_of_disjoint hdA] at hltA
      rw [Finset.card_union_of_disjoint hdB] at hltB
      have hu02 := Finset.card_union_add_card_inter S0 S2
      have hu13 := Finset.card_union_add_card_inter S1 S3
      have hsum : t.card = S0.card + S1.card + S2.card + S3.card := card_eq_sum_copySlices hn t
      have htc : t.card = 2 * k - 1 := ht.2
      omega
    · -- No blue l-clique (independent set of size l) in H
      intro t ht
      let T0 := copySlice hn t 0
      let T1 := copySlice hn t 1
      let T2 := copySlice hn t 2
      let T3 := copySlice hn t 3
      have hna_same : ∀ i, ∀ x ∈ copySlice hn t i, ∀ y ∈ copySlice hn t i, x ≠ y → ¬ G.Adj x y := by
        intro i x hx y hy hxy
        obtain ⟨u, hut, hcu, hxu⟩ := (mem_copySlice hn t i x).mp hx
        obtain ⟨v, hvt, hcv, hyv⟩ := (mem_copySlice hn t i y).mp hy
        have huv : u ≠ v := fun heq => hxy (by rw [← hxu, ← hyv, heq])
        have hna := (ht.1 hut hvt huv).2
        dsimp only [H, doublingGraph] at hna
        rw [hcu, hcv] at hna; simp only [ite_true] at hna
        rwa [hxu, hyv] at hna
      have heq_partner : ∀ i j, i ≠ j → i / 2 = j / 2 →
          ∀ x ∈ copySlice hn t i, ∀ y ∈ copySlice hn t j, x = y := by
        intro i j hij hhalf x hx y hy
        obtain ⟨u, hut, hcu, hxu⟩ := (mem_copySlice hn t i x).mp hx
        obtain ⟨v, hvt, hcv, hyv⟩ := (mem_copySlice hn t j y).mp hy
        have huv : u ≠ v := fun heq => hij (by rw [← hcu, ← hcv, heq])
        have hna := (ht.1 hut hvt huv).2
        dsimp only [H, doublingGraph] at hna
        rw [hcu, hcv] at hna; simp only [hij, hhalf, ite_false, ite_true] at hna
        rw [hxu, hyv] at hna
        exact Classical.byContradiction hna
      have hna_cross : ∀ i j, i / 2 ≠ j / 2 →
          ∀ x ∈ copySlice hn t i, ∀ y ∈ copySlice hn t j, x ≠ y ∧ ¬ G.Adj x y := by
        intro i j hij x hx y hy
        obtain ⟨u, hut, hcu, hxu⟩ := (mem_copySlice hn t i x).mp hx
        obtain ⟨v, hvt, hcv, hyv⟩ := (mem_copySlice hn t j y).mp hy
        have hne_ij : i ≠ j := fun heq => hij (by rw [heq])
        have huv : u ≠ v := fun heq => hne_ij (by rw [← hcu, ← hcv, heq])
        have hna := (ht.1 hut hvt huv).2
        dsimp only [H, doublingGraph] at hna
        rw [hcu, hcv] at hna; simp only [hne_ij, hij, ite_false] at hna
        rw [hxu, hyv] at hna
        exact ⟨fun h => hna (Or.inl h), fun h => hna (Or.inr h)⟩
      have h01 : ∀ x ∈ T0, ∀ y ∈ T1, x = y := heq_partner 0 1 (by omega) (by omega)
      have h23 : ∀ x ∈ T2, ∀ y ∈ T3, x = y := heq_partner 2 3 (by omega) (by omega)
      have hd_cross : Disjoint (T0 ∪ T1) (T2 ∪ T3) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union] at hx1 hx2
        rcases hx1 with hx0 | hx1' <;> rcases hx2 with hx2' | hx3
        · exact (hna_cross 0 2 (by omega) x hx0 x hx2').1 rfl
        · exact (hna_cross 0 3 (by omega) x hx0 x hx3).1 rfl
        · exact (hna_cross 1 2 (by omega) x hx1' x hx2').1 rfl
        · exact (hna_cross 1 3 (by omega) x hx1' x hx3).1 rfl
      have hind : Gᶜ.IsClique (((T0 ∪ T1) ∪ (T2 ∪ T3) : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        refine ⟨hxy, ?_⟩
        simp only [Finset.mem_coe, Finset.mem_union] at hx hy
        rcases hx with (hx0 | hx1) | (hx2 | hx3) <;> rcases hy with (hy0 | hy1) | (hy2 | hy3)
        · exact hna_same 0 x hx0 y hy0 hxy
        · exact absurd (h01 x hx0 y hy1) hxy
        · exact (hna_cross 0 2 (by omega) x hx0 y hy2).2
        · exact (hna_cross 0 3 (by omega) x hx0 y hy3).2
        · exact absurd (h01 y hy0 x hx1).symm hxy
        · exact hna_same 1 x hx1 y hy1 hxy
        · exact (hna_cross 1 2 (by omega) x hx1 y hy2).2
        · exact (hna_cross 1 3 (by omega) x hx1 y hy3).2
        · exact (hna_cross 2 0 (by omega) x hx2 y hy0).2
        · exact (hna_cross 2 1 (by omega) x hx2 y hy1).2
        · exact hna_same 2 x hx2 y hy2 hxy
        · exact absurd (h23 x hx2 y hy3) hxy
        · exact (hna_cross 3 0 (by omega) x hx3 y hy0).2
        · exact (hna_cross 3 1 (by omega) x hx3 y hy1).2
        · exact absurd (h23 y hy2 x hx3).symm hxy
        · exact hna_same 3 x hx3 y hy3 hxy
      have hltI : ((T0 ∪ T1) ∪ (T2 ∪ T3)).card < l - 1 := card_lt_of_cliqueFree hB hind
      rw [Finset.card_union_of_disjoint hd_cross] at hltI
      have hu01 := Finset.card_union_add_card_inter T0 T1
      have hu23 := Finset.card_union_add_card_inter T2 T3
      have hsum : t.card = T0.card + T1.card + T2.card + T3.card := card_eq_sum_copySlices hn t
      have htc : t.card = l := ht.2
      have hle01 : (T0 ∩ T1).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        h01 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).2
      have hle23 : (T2 ∩ T3).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        h23 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).2
      if hboth : (T0 ∩ T1).Nonempty ∧ (T2 ∩ T3).Nonempty then
        obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hboth
        have hc0 : T0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          (h01 a ha x (Finset.mem_inter.mp hx).2).trans (h01 b hb x (Finset.mem_inter.mp hx).2).symm
        have hc1 : T1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          (h01 x (Finset.mem_inter.mp hx).1 a ha).symm.trans (h01 x (Finset.mem_inter.mp hx).1 b hb)
        have hc2 : T2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          (h23 a ha y (Finset.mem_inter.mp hy).2).trans (h23 b hb y (Finset.mem_inter.mp hy).2).symm
        have hc3 : T3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          (h23 y (Finset.mem_inter.mp hy).1 a ha).symm.trans (h23 y (Finset.mem_inter.mp hy).1 b hb)
        omega
      else
        have hzero : (T0 ∩ T1).card = 0 ∨ (T2 ∩ T3).card = 0 := by
          by_cases h1 : (T0 ∩ T1).Nonempty
          · right
            have h2 : ¬ (T2 ∩ T3).Nonempty := fun hc => hboth ⟨h1, hc⟩
            exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h2)
          · left
            exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h1)
        omega

/-- **Corollary (`R(9, 14) >= 961`):** Applying Xu–Xie–Exoo–Radziszowski (2004) Theorem 9
to `lower : LowerBound 5 13 241` yields `R(9, 14) >= 4 * 241 - 3 = 961` (`+32` over `929`). -/
theorem lower_9_14 : LeapsInBounds.Ramsey.LowerBound 9 14 961 :=
  xu_xie_exoo_radziszowski_thm9 5 14 240 (by omega) (by omega) lower

end LeapsInBounds.Proofs.Ramsey513
