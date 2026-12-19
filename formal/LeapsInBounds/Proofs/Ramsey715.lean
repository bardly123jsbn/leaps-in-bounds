import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Graph
import LeapsInBounds.Proofs.Ramsey715.Rows
import LeapsInBounds.Proofs.Ramsey715.RowBridge
import LeapsInBounds.Proofs.Ramsey715.Red
import LeapsInBounds.Proofs.Ramsey715.BlueA0
import LeapsInBounds.Proofs.Ramsey715.BlueA1
import LeapsInBounds.Proofs.Ramsey715.BlueB0
import LeapsInBounds.Proofs.Ramsey715.BlueB1
import LeapsInBounds.Proofs.Ramsey715.BlueB2
import LeapsInBounds.Proofs.Ramsey715.BlueB3
import LeapsInBounds.Proofs.Ramsey715.BlueB4
import LeapsInBounds.Proofs.Ramsey715.BlueB5
import LeapsInBounds.Proofs.Ramsey715.BlueB6
import LeapsInBounds.Proofs.Ramsey715.BlueB7

/-!
# LeapsInBounds.Proofs.Ramsey715 — Pure-Kernel Proof of `R(7, 15) >= 611` on `G_610`

Combines the closed-form 244-regular 610-vertex algebraic graph `G_610` on
`(Z_5 × F_121) ∪ {∞_0, …, ∞_4}`, its verified automorphism families (`|Aut| ≥ 29,040`),
5-block pigeonhole reduction, and the 11 `checkAuto10` pure-kernel shards (`131,895` peels
total) to prove:
  `IsSymmIrr 610 adj610 ∧ ¬ HasMonoClique 610 7 adj610 true ∧ ¬ HasMonoClique 610 15 adj610 false`.

All 20 helper/shard modules import zero Mathlib; only this top-level module bridges to `LeapsInBounds.Ramsey.LowerBound 7 15 611` via `LeapsInBounds.Proofs.RamseyTwin.CertCore`. Zero `sorry`, zero `native_decide`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.Ramsey715

open LeapsInBounds.Proofs.RamseyTwin LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Graph LeapsInBounds.Proofs.Ramsey715.Rows LeapsInBounds.Proofs.Ramsey715.RowBridge

/-! ### Generic Clique Predicate & Automorphism Transport -/

def IsMonoNat (k : Nat) (val : Bool) (g : Fin k → Nat) : Prop :=
  (∀ i : Fin k, g i < 610) ∧
  (∀ i j : Fin k, i ≠ j → g i ≠ g j) ∧
  (∀ i j : Fin k, i ≠ j → adj610Nat (g i) (g j) = val)

private theorem of_hasMonoClique {k : Nat} {val : Bool} (h : HasMonoClique 610 k adj610 val) :
    ∃ g : Fin k → Nat, IsMonoNat k val g := by
  obtain ⟨f, hinj, hadj⟩ := h
  refine ⟨fun i => (f i).val, fun i => (f i).isLt, ?_, hadj⟩
  intro i j hij heq
  exact hinj i j hij (Fin.ext heq)

private theorem lift_aut {k : Nat} {val : Bool} (φ : Nat → Nat)
    (hlt : ∀ u, u < 610 → φ u < 610)
    (hinj : ∀ u v, u < 610 → v < 610 → φ u = φ v → u = v)
    (haut : ∀ u v, u < 610 → v < 610 → adj610Nat (φ u) (φ v) = adj610Nat u v)
    {g : Fin k → Nat} (hg : IsMonoNat k val g) :
    IsMonoNat k val (fun i => φ (g i)) := by
  rcases hg with ⟨hglt, hginj, hgadj⟩
  refine ⟨fun i => hlt _ (hglt i), ?_, ?_⟩
  · intro i j hij heq; exact hginj i j hij (hinj _ _ (hglt i) (hglt j) heq)
  · intro i j hij; rw [haut _ _ (hglt i) (hglt j)]; exact hgadj i j hij

private theorem drop_vertex {k : Nat} {val : Bool} {g : Fin (k + 1) → Nat}
    (hg : IsMonoNat (k + 1) val g) (pivot : Fin (k + 1)) :
    IsMonoNat k val (fun i => g (fSkip k pivot i)) := by
  rcases hg with ⟨hlt, hinj, hadj⟩
  refine ⟨fun i => hlt _, ?_, ?_⟩
  · intro a b hab heq
    exact hab (fSkip_inj k pivot (Decidable.byContradiction fun h => hinj _ _ h heq))
  · intro a b hab
    exact hadj _ _ (fun h => hab (fSkip_inj k pivot h))

private theorem noCliqueM10_red_false {k : Nat} {m : M10}
    (hno : NoCliqueM10 rowR10 k m) {g : Fin k → Nat} (hg : IsMonoNat k true g)
    (hmem : ∀ i : Fin k, m.testBit (g i) = true) : False := by
  rcases hg with ⟨hlt, hinj, hadj⟩
  refine hno g hmem hinj ?_
  intro i j hij
  have hi := hlt i; have hj := hlt j
  rw [rowR10_testBit (g i / 61) (g i % 61) (g j) (by omega) (Nat.mod_lt _ (by omega))]
  have heq : 61 * (g i / 61) + g i % 61 = g i := by omega
  rw [heq]; simp only [hj, ite_true]; exact hadj i j hij

private theorem noCliqueM10_blue_false {k : Nat} {m : M10}
    (hno : NoCliqueM10 rowB10 k m) {g : Fin k → Nat} (hg : IsMonoNat k false g)
    (hmem : ∀ i : Fin k, m.testBit (g i) = true) : False := by
  rcases hg with ⟨hlt, hinj, hadj⟩
  refine hno g hmem hinj ?_
  intro i j hij
  have hi := hlt i; have hj := hlt j
  rw [rowB10_testBit (g i / 61) (g i % 61) (g j) (by omega) (Nat.mod_lt _ (by omega))]
  have heq : 61 * (g i / 61) + g i % 61 = g i := by omega
  rw [heq]; simp only [hj, ite_true, decide_eq_true (hinj i j hij), Bool.true_and, hadj i j hij]; rfl

private theorem exists_min_key : ∀ (k : Nat) (key : Fin (k + 1) → Nat),
    ∃ i0 : Fin (k + 1), ∀ j : Fin (k + 1), key i0 ≤ key j
  | 0, _ => ⟨⟨0, Nat.zero_lt_succ 0⟩, fun j => by
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hj; exact Nat.le_refl _⟩
  | k + 1, key => by
    obtain ⟨i0, hi0⟩ := exists_min_key k (fun i => key ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)
    let last : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self _⟩
    let prev : Fin (k + 2) := ⟨i0.val, Nat.lt_trans i0.isLt (Nat.lt_succ_self _)⟩
    if hle : key prev ≤ key last then
      refine ⟨prev, fun j => ?_⟩
      if hj : j.val < k + 1 then exact hi0 ⟨j.val, hj⟩
      else
        have hjeq : j = last := Fin.ext (by have := j.isLt; dsimp only [last]; omega)
        subst hjeq; exact hle
    else
      refine ⟨last, fun j => ?_⟩
      if hj : j.val < k + 1 then
        have hgt : key last ≤ key prev := by omega
        exact Nat.le_trans hgt (hi0 ⟨j.val, hj⟩)
      else
        have hjeq : j = last := Fin.ext (by have := j.isLt; dsimp only [last]; omega)
        subst hjeq; exact Nat.le_refl _

/-! ### Orbit Tables & Verified Bridges (`decide` over `Fin 610` / `Fin 121`) -/

private def redOid (v : Nat) : Nat := (0x1bfffd8afffeb52ffffa96bffffffffff5ad7ffa95f52bfffffff57ffffabeb5297f5ffff5fd7fffd7f5a94bfabffffd5fffffffa95f52bff5afffffffffffeb5affffad4bfffea57d5f5ffebfabfffa11f4fd3f423e94a3fffffff42529ffffffffffffd1f47ffffffe84ffe9fa51f427e947d09fa7ff4fffffffff47d1f47fffffffffa53f47ffffffe84a52847d3f4fd08fffff427ff4a3ff3fca537fff314bfffca6f98df317fff9bfff9bfff9be5f97e6ffcdf2fffffffe5f97fff97e5ffffffffff37fe6f97e5f97fff9bfff9bff314df31be62ffff294dfffcc52fffff97e637cbff93fff8ffff8ffffffff1886310fffffc62ffc7ff8862f8bff18843fffffffc5ff8bff17fe2ffc5ffffe2f8c421ffe2f8be2ffc7ff887ff8fe310c621fffffffe3fffe3fffff17fff18ffff8be1fffff0fffff87ffffc1ff83fffffff0043f0841f07c1f0fc00f87ff087e0ffc1ff83ff07fe0f843f007e007c3f07c1f0043f0841fffffff83ff07ffffffffffc3ffffe10803fffffff841f >>> (5 * v)) &&& 31
private def redToH (v : Nat) : Nat := (0x5000169380004e45000000000098ea002e8083400000007800002417128202000040280002006d9cb0540000060000000048045c004bc00000000001131c00008ca0001138180600000000002020b01c0b9012288000000054c750000000000000c08800000007b8001012a01a01478130034005800000000282409800000000025e0b00000000e898f058040501b40000063000000000010118000adc80000540356082800044000180001c060440e002c0380000001500c0003c090000000000500020141204c0004800014009d880b84087000082d20001eda00000300c000000000000c000540000000a25ab7c00000236000c0038e105c007111600000002200180038012000a00001302a901000b0340200240028a004c041dc3540000000090000f00000600006000000005000009000004c000012003c0000000b2e80835c0082e0780880240012811000c001c0090005059c09d41480060581a01048045d400000000c00a800000000000c0000113b1800000000000 >>> (5 * v)) &&& 31
private def redRep (i : Nat) : Nat := [1, 2, 122, 126, 242, 245, 247, 363, 366, 367, 486, 488, 605, 609].getD i 0

private def a2Oid (v : Nat) : Nat := (0x3fffffe5fffe629bfff94c6ffc9ff93ff318df214bf2949f27c9f2fc84f97e6294c437c9f310df27cc4314a6217e427cbf27c9f214bf2949f31bfff93ff27fe631bfff98a6fffe5290bf37fe6f94830043f1005f08402107fffffff08842ffc00f801fffc3f083ffffc0110002f883f08be20fc22f880017c1ffffe00fc3f0fc00f801ff885f0fffffffe1108410fc4017c21003e008bff1041ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff >>> (5 * v)) &&& 31
private def a2ToH (v : Nat) : Nat := (0x5000169380004e450012003c0098ea0b2e80835c0082e0780880241712831200c041e80902056d9cb9d41480060581a01048045d404bc0000c00a801131c00008ca000113b18060000000002a020b49c0b9272288000000054c7500174041a0000c08bc0000127b8941012a01a01478130036ce582a0000032824098024022e0025e0b00000000e898f058046501b489c0c630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (5 * v)) &&& 31
private def a2Rep (i : Nat) : Nat := [365, 366, 367, 484, 485, 486, 488].getD i 0

private def a1Oid (v : Nat) : Nat := (0x3fffffe7423e93a7e841d2947ffffffe84a53ff9cff39ffffa3e83fffff9d0939d3f4a3e84fd28fa13f49ce9f9fffffce8fa3e8f9cff39fff4a7e8fffffffd094a508fa4e9fa1073fce84ffe941ffff90862fca6213e5290df31be6214a537fff37fff37c9f27cdff9be42ffe5f949f217e527c85f97ff2ffe6ffcdf27c9f27fff37fff314a621be637cc4294a4218bf29884fffff214c6293ff1fc2117fff1043fffc2200840107fff881ff8bff00801007e20005f0fffff83e1007e0f8401f83ffffc1f10002f84010041ff8bff00bff10440108020ffff0845fffc410ffe0f87e217c3f07fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff >>> (5 * v)) &&& 31
private def a1ToH (v : Nat) : Nat := (0x5404169381724e45100000000a98ea002e80834000181178000024f712820254034028f026006d9cb0540000065048130048045c004bc1600000001d131e0b008ca036913818c600000000002023b01d5b901228a806ac1054c758800030000380c0881c005807b8001012a01a01478130034005800a000402824098000900002a5f3b10170810e898f05a44053db40000063180000000010118000adc80000544b56f82800046c00180071c26bc40e222c0380000441530c0703e49014000026055202015726cc4004800514009d883b86a87000082d20001eda000c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (5 * v)) &&& 31
private def a1Rep (i : Nat) : Nat := [243, 245, 247, 363, 366, 367, 368, 486, 487, 488].getD i 0

private theorem red_orbit_specs :
    (∀ v : Fin 610, adj610Nat 0 v.val = true →
      redOid v.val < 14 ∧ redToH v.val < 24 ∧
      powH (redToH v.val) v.val = redRep (redOid v.val) ∧
      redRep (redOid v.val) ≤ v.val ∧
      redOid (stabH1 v.val) = redOid v.val) := by decide

private theorem red_mask_bridge :
    ∀ (idx : Fin 14) (v : Fin 610),
      adj610Nat 0 v.val = true → adj610Nat (redRep idx.val) v.val = true →
      redOid v.val ≥ idx.val → v.val ≠ redRep idx.val →
      (maskRed idx.val).testBit v.val = true := by decide

private theorem a2_b4_bridge :
    ∀ v : Fin 610, 484 ≤ v.val → v.val < 605 → v.val ≠ 484 →
      adj610Nat 484 v.val = false → maskA2_b4.testBit v.val = true := by decide

private theorem a2_orbit_specs :
    (∀ v : Fin 610, 363 ≤ v.val → v.val < 605 → v.val ≠ 363 → adj610Nat 363 v.val = false →
      a2Oid v.val < 7 ∧ a2ToH v.val < 24 ∧
      powH (a2ToH v.val) v.val = a2Rep (a2Oid v.val) ∧
      a2Rep (a2Oid v.val) ≤ v.val ∧
      a2Oid (stabH1 v.val) = a2Oid v.val) := by decide

private theorem a2_mask_bridge :
    ∀ (idx : Fin 7) (v : Fin 610),
      363 ≤ v.val → v.val < 605 → v.val ≠ 363 →
      adj610Nat 363 v.val = false → adj610Nat (a2Rep idx.val) v.val = false →
      a2Oid v.val ≥ idx.val → v.val ≠ a2Rep idx.val →
      (maskA2 idx.val).testBit v.val = true := by decide

private theorem a1_orbit_specs :
    (∀ v : Fin 610, 242 ≤ v.val → v.val < 605 → v.val ≠ 242 → adj610Nat 242 v.val = false →
      a1Oid v.val < 10 ∧ a1ToH v.val < 24 ∧
      powH (a1ToH v.val) v.val = a1Rep (a1Oid v.val) ∧
      a1Rep (a1Oid v.val) ≤ v.val ∧
      a1Oid (stabH1 v.val) = a1Oid v.val) := by decide

private theorem a1_mask_bridge :
    ∀ (idx : Fin 10) (v : Fin 610),
      242 ≤ v.val → v.val < 605 → v.val ≠ 242 →
      adj610Nat 242 v.val = false → adj610Nat (a1Rep idx.val) v.val = false →
      a1Oid v.val ≥ idx.val → v.val ≠ a1Rep idx.val →
      (maskA1 idx.val).testBit v.val = true := by decide

private theorem powH_preserves_oid (oid : Nat → Nat) (P : Nat → Prop)
    (hP : ∀ v, P v → P (stabH1 v))
    (hstep : ∀ v, P v → oid (stabH1 v) = oid v) :
    ∀ (h v : Nat), P v → oid (powH h v) = oid v
  | 0, _, _ => rfl
  | h + 1, v, hv => by
    unfold powH
    have hPm : ∀ m u, P u → P (powH m u) := by
      intro m; induction m with
      | zero => intro u hu; exact hu
      | succ m ih => intro u hu; exact hP _ (ih u hu)
    rw [hstep _ (hPm h v hv), powH_preserves_oid oid P hP hstep h v hv]

private theorem powH_fix_zero : ∀ h : Nat, powH h 0 = 0
  | 0 => rfl
  | h + 1 => by unfold powH; rw [powH_fix_zero h]; rfl

private theorem powH_fix_242 : ∀ h : Nat, powH h 242 = 242
  | 0 => rfl
  | h + 1 => by unfold powH; rw [powH_fix_242 h]; rfl

private theorem powH_fix_363 : ∀ h : Nat, powH h 363 = 363
  | 0 => rfl
  | h + 1 => by unfold powH; rw [powH_fix_363 h]; rfl

private theorem powH_preserves_block (h u : Nat) (hu : u < 605) :
    powH h u < 605 ∧ (powH h u) / 121 = u / 121 := by
  rw [powH_base h u hu]
  have hm : mul85Iter h (u % 121) < 121 := by
    cases h with
    | zero => exact Nat.mod_lt _ (by omega)
    | succ _ => exact fqMul_lt _ _
  omega

private theorem transT_preserves_block (t u : Nat) (hu : u < 605) :
    transT t u < 605 ∧ (transT t u) / 121 = u / 121 := by
  unfold transT mkAut; simp only [hu, ite_true]
  have hm := fqAdd_lt (u % 121) t
  omega

private theorem transT_to_zero (u : Nat) (hu : u < 605) :
    transT (fqNeg (u % 121)) u = 121 * (u / 121) := by
  unfold transT mkAut; simp only [hu, ite_true]
  have hz : fqAdd (u % 121) (fqNeg (u % 121)) = 0 := by
    have hm : u % 121 < 121 := Nat.mod_lt _ (by omega)
    unfold fqAdd fqNeg fqSub; omega
  rw [hz]; omega

private theorem powR_block_zero : ∀ (r b : Nat), b < 5 → powR r (121 * b) = 121 * ((b + r) % 5)
  | 0, b, hb => by simp [powR, Nat.mod_eq_of_lt hb]
  | r + 1, b, hb => by
    unfold powR; rw [powR_block_zero r b hb]
    unfold shiftR1 mkAut
    have hlt : 121 * ((b + r) % 5) < 605 := by omega
    simp only [hlt, ite_true]
    have hd : (121 * ((b + r) % 5)) / 121 = (b + r) % 5 := by omega
    have hm : (121 * ((b + r) % 5)) % 121 = 0 := by omega
    rw [hd, hm]
    have hz : fqMul 62 0 = 0 := rfl
    rw [hz]
    have hmod : ((b + r) % 5 + 1) % 5 = (b + (r + 1)) % 5 := by omega
    rw [hmod]; omega

private theorem powR_apex : ∀ (r a : Nat), a < 5 → powR r (605 + a) = 605 + (a + r) % 5
  | 0, a, ha => by simp [powR, Nat.mod_eq_of_lt ha]
  | r + 1, a, ha => by
    unfold powR; rw [powR_apex r a ha]
    unfold shiftR1 mkAut
    have hge : ¬ (605 + (a + r) % 5 < 605) := by omega
    simp only [hge, ite_false]
    have hmod : (605 + (a + r) % 5 - 605 + 1) % 5 = (a + (r + 1)) % 5 := by omega
    rw [hmod]

private theorem powR_base_block : ∀ (r u : Nat), u < 605 →
    powR r u < 605 ∧ (powR r u) / 121 = (u / 121 + r) % 5
  | 0, u, hu => by simp [powR]; omega
  | r + 1, u, hu => by
    obtain ⟨h1, h2⟩ := powR_base_block r u hu
    unfold powR shiftR1 mkAut
    simp only [h1, ite_true]
    have hm := fqMul_lt 62 (powR r u % 121)
    rw [h2]; omega

/-! ### Part 1: Proof of No Red `K_7` (`¬ HasMonoClique 610 7 adj610 true`) -/

theorem no_red_k7 : ¬ HasMonoClique 610 7 adj610 true := by
  intro hclq
  obtain ⟨g0, hg0⟩ := of_hasMonoClique hclq
  -- Pigeonhole: at least one vertex is base (< 605) since only 5 apexes exist (5 < 7)
  have hex_base : ∃ i0 : Fin 7, g0 i0 < 605 := by
    exact Decidable.byContradiction fun hno => by
      have hall : ∀ i : Fin 7, 605 ≤ g0 i := fun i => Decidable.byContradiction fun hlt => hno ⟨i, by omega⟩
      let f : Fin 7 → Fin 5 := fun i => ⟨g0 i - 605, by have := hg0.1 i; have := hall i; omega⟩
      obtain ⟨i, j, hij, heq⟩ := pigeonhole_lt (by omega : 5 < 7) f
      have hv : g0 i - 605 = g0 j - 605 := congrArg Fin.val heq
      have hi := hall i; have hj := hall j
      exact hg0.2.1 i j hij (by omega)
  obtain ⟨i0, hi0_base⟩ := hex_base
  -- Map g0 i0 to 0 via powR (5 - block) ∘ transT (fqNeg x)
  let t := fqNeg (g0 i0 % 121)
  let g1 : Fin 7 → Nat := fun i => transT t (g0 i)
  have hg1 : IsMonoNat 7 true g1 :=
    lift_aut (transT t) (fun u _ => transT_lt t u) (transT_inj t) (transT_aut t) hg0
  have hg1_i0 : g1 i0 = 121 * (g0 i0 / 121) := transT_to_zero (g0 i0) hi0_base
  let r := 5 - g0 i0 / 121
  let g2 : Fin 7 → Nat := fun i => powR r (g1 i)
  have hg2 : IsMonoNat 7 true g2 :=
    lift_aut (powR r) (powR_lt r) (powR_inj r) (powR_aut r) hg1
  have hg2_i0 : g2 i0 = 0 := by
    change powR r (g1 i0) = 0
    rw [hg1_i0, powR_block_zero r (g0 i0 / 121) (by omega)]
    have h0 : (g0 i0 / 121 + (5 - g0 i0 / 121)) % 5 = 0 := by omega
    rw [h0]
  -- Drop i0 -> 6 red neighbors of 0
  let g3 : Fin 6 → Nat := fun i => g2 (fSkip 6 i0 i)
  have hg3 : IsMonoNat 6 true g3 := drop_vertex hg2 i0
  have hg3_adj0 : ∀ i : Fin 6, adj610Nat 0 (g3 i) = true := fun i => by
    rw [← hg2_i0]; exact hg2.2.2 i0 (fSkip 6 i0 i) (fSkip_ne 6 i0 i).symm
  -- Pick i1 minimizing redOid (g3 i1), map g3 i1 to redRep idx via powH
  obtain ⟨i1, hi1_min⟩ := exists_min_key 5 (fun i => redOid (g3 i))
  let idx := redOid (g3 i1)
  have hspec1 := red_orbit_specs ⟨g3 i1, hg3.1 i1⟩ (hg3_adj0 i1)
  have hidx_lt : idx < 14 := hspec1.1
  let h := redToH (g3 i1)
  let g4 : Fin 6 → Nat := fun i => powH h (g3 i)
  have hg4 : IsMonoNat 6 true g4 := lift_aut (powH h) (powH_lt h) (powH_inj h) (powH_aut h) hg3
  have hg4_i1 : g4 i1 = redRep idx := hspec1.2.2.1
  have hg4_adj0 : ∀ i : Fin 6, adj610Nat 0 (g4 i) = true := fun i => by
    change adj610Nat 0 (powH h (g3 i)) = true
    rw [← powH_fix_zero h, powH_aut h 0 (g3 i) (by omega) (hg3.1 i)]
    exact hg3_adj0 i
  have hg4_oid : ∀ i : Fin 6, redOid (g4 i) ≥ idx := fun i => by
    have hpres := powH_preserves_oid redOid (fun v => v < 610 ∧ adj610Nat 0 v = true)
      (fun v ⟨hv, hadj⟩ => ⟨stabH1_lt v, by change adj610Nat (stabH1 0) (stabH1 v) = true; rw [stabH1_aut 0 v (by omega) hv]; exact hadj⟩)
      (fun v ⟨hv, hadj⟩ => (red_orbit_specs ⟨v, hv⟩ hadj).2.2.2.2)
      h (g3 i) ⟨hg3.1 i, hg3_adj0 i⟩
    change redOid (powH h (g3 i)) ≥ idx
    rw [hpres]; exact hi1_min i
  -- Drop i1 -> 5 vertices inside maskRed idx!
  let g5 : Fin 5 → Nat := fun i => g4 (fSkip 5 i1 i)
  have hg5 : IsMonoNat 5 true g5 := drop_vertex hg4 i1
  refine noCliqueM10_red_false (LeapsInBounds.Proofs.Ramsey715.Red.red_orbit_no_k5 idx hidx_lt) hg5 ?_
  intro j
  have hne : g5 j ≠ redRep idx := by
    rw [← hg4_i1]; exact hg4.2.1 _ _ (fSkip_ne 5 i1 j)
  have hadj_rep : adj610Nat (redRep idx) (g5 j) = true := by
    rw [← hg4_i1]; exact hg4.2.2 i1 _ (fSkip_ne 5 i1 j).symm
  exact red_mask_bridge ⟨idx, hidx_lt⟩ ⟨g5 j, hg5.1 j⟩ (hg4_adj0 _) hadj_rep (hg4_oid _) hne

/-! ### Part 2: Proof of No Blue `K_15` (`¬ HasMonoClique 610 15 adj610 false`) -/

private theorem apex_no_blue_k3 :
    ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      adj610Nat (605 + a.val) (605 + b.val) = false →
      adj610Nat (605 + a.val) (605 + c.val) = false →
      adj610Nat (605 + b.val) (605 + c.val) = false → False := by decide

private theorem apex_blue_pair_diff :
    ∀ a b : Fin 5, a ≠ b → adj610Nat (605 + a.val) (605 + b.val) = false →
      (b.val + 5 - a.val) % 5 = 1 ∨ (a.val + 5 - b.val) % 5 = 1 := by decide

private theorem apex605_blue_base :
    ∀ v : Fin 605, adj610Nat 605 v.val = false → 242 ≤ v.val := by decide

private theorem apex605_606_blue_base :
    ∀ v : Fin 605, adj610Nat 605 v.val = false → adj610Nat 606 v.val = false →
      363 ≤ v.val := by decide

/-- No blue `K_13` exists inside blocks `{3, 4}` (`363 ≤ v < 605`). -/
private theorem no_blue_k13_in_34 (g0 : Fin 13 → Nat) (hg0 : IsMonoNat 13 false g0)
    (h34 : ∀ i : Fin 13, 363 ≤ g0 i ∧ g0 i < 605) : False := by
  by_cases hex3 : ∃ i0 : Fin 13, g0 i0 < 484
  · obtain ⟨i0, hi0_lt⟩ := hex3
    have hi0_blk : g0 i0 / 121 = 3 := by have := h34 i0; omega
    let t := fqNeg (g0 i0 % 121)
    let g1 : Fin 13 → Nat := fun i => transT t (g0 i)
    have hg1 : IsMonoNat 13 false g1 :=
      lift_aut (transT t) (fun u _ => transT_lt t u) (transT_inj t) (transT_aut t) hg0
    have hg1_34 : ∀ i : Fin 13, 363 ≤ g1 i ∧ g1 i < 605 := fun i => by
      have ⟨hlo, hhi⟩ := h34 i
      obtain ⟨hlt, hblk⟩ := transT_preserves_block t (g0 i) hhi
      dsimp only [g1]; omega
    have hg1_i0 : g1 i0 = 363 := by
      change transT t (g0 i0) = 363
      rw [transT_to_zero (g0 i0) (h34 i0).2, hi0_blk]
    let g2 : Fin 12 → Nat := fun i => g1 (fSkip 12 i0 i)
    have hg2 : IsMonoNat 12 false g2 := drop_vertex hg1 i0
    have hg2_34 : ∀ i : Fin 12, 363 ≤ g2 i ∧ g2 i < 605 := fun i => hg1_34 _
    have hg2_ne : ∀ i : Fin 12, g2 i ≠ 363 := fun i => by
      rw [← hg1_i0]; exact hg1.2.1 _ _ (fSkip_ne 12 i0 i)
    have hg2_adj : ∀ i : Fin 12, adj610Nat 363 (g2 i) = false := fun i => by
      rw [← hg1_i0]; exact hg1.2.2 i0 _ (fSkip_ne 12 i0 i).symm
    obtain ⟨i1, hi1_min⟩ := exists_min_key 11 (fun i => a2Oid (g2 i))
    let idx := a2Oid (g2 i1)
    have hsp := a2_orbit_specs ⟨g2 i1, hg2.1 i1⟩ (hg2_34 i1).1 (hg2_34 i1).2 (hg2_ne i1) (hg2_adj i1)
    let h := a2ToH (g2 i1)
    let g3 : Fin 12 → Nat := fun i => powH h (g2 i)
    have hg3 : IsMonoNat 12 false g3 := lift_aut (powH h) (powH_lt h) (powH_inj h) (powH_aut h) hg2
    have hg3_i1 : g3 i1 = a2Rep idx := hsp.2.2.1
    have hg3_34 : ∀ i : Fin 12, 363 ≤ g3 i ∧ g3 i < 605 := fun i => by
      have ⟨hlo, hhi⟩ := hg2_34 i
      obtain ⟨hlt, hblk⟩ := powH_preserves_block h (g2 i) hhi
      dsimp only [g3]; omega
    have hg3_ne : ∀ i : Fin 12, g3 i ≠ 363 := fun i => by
      intro heq; rw [← powH_fix_363 h] at heq
      exact hg2_ne i (powH_inj h (g2 i) 363 (hg2.1 i) (by omega) heq)
    have hg3_adj : ∀ i : Fin 12, adj610Nat 363 (g3 i) = false := fun i => by
      change adj610Nat 363 (powH h (g2 i)) = false
      rw [← powH_fix_363 h, powH_aut h 363 (g2 i) (by omega) (hg2.1 i)]
      exact hg2_adj i
    have hg3_oid : ∀ i : Fin 12, a2Oid (g3 i) ≥ idx := fun i => by
      have hpres := powH_preserves_oid a2Oid
        (fun v => 363 ≤ v ∧ v < 605 ∧ v ≠ 363 ∧ adj610Nat 363 v = false)
        (fun v ⟨hlo, hhi, hne, hadj⟩ => by
          obtain ⟨hlt, hblk⟩ := powH_preserves_block 1 v hhi
          have hst : stabH1 v = powH 1 v := rfl
          refine ⟨by rw [hst]; omega, hlt, ?_, ?_⟩
          · intro heq; rw [← powH_fix_363 1] at heq; exact hne (powH_inj 1 v 363 (by omega) (by omega) heq)
          · change adj610Nat 363 (powH 1 v) = false
            rw [← powH_fix_363 1, powH_aut 1 363 v (by omega) (by omega)]; exact hadj)
        (fun v ⟨hlo, hhi, hne, hadj⟩ => (a2_orbit_specs ⟨v, by omega⟩ hlo hhi hne hadj).2.2.2.2)
        h (g2 i) ⟨(hg2_34 i).1, (hg2_34 i).2, hg2_ne i, hg2_adj i⟩
      change a2Oid (powH h (g2 i)) ≥ idx
      rw [hpres]; exact hi1_min i
    let g4 : Fin 11 → Nat := fun i => g3 (fSkip 11 i1 i)
    have hg4 : IsMonoNat 11 false g4 := drop_vertex hg3 i1
    refine noCliqueM10_blue_false (LeapsInBounds.Proofs.Ramsey715.BlueA0.a2_orbit_no_k11 idx hsp.1) hg4 ?_
    intro j
    have hne : g4 j ≠ a2Rep idx := by rw [← hg3_i1]; exact hg3.2.1 _ _ (fSkip_ne 11 i1 j)
    have hadj_rep : adj610Nat (a2Rep idx) (g4 j) = false := by
      rw [← hg3_i1]; exact hg3.2.2 i1 _ (fSkip_ne 11 i1 j).symm
    exact a2_mask_bridge ⟨idx, hsp.1⟩ ⟨g4 j, hg4.1 j⟩ (hg3_34 _).1 (hg3_34 _).2 (hg3_ne _)
      (hg3_adj _) hadj_rep (hg3_oid _) hne
  · -- All 13 vertices lie in block 4 (484 ≤ g0 i < 605)
    have hall4 : ∀ i : Fin 13, 484 ≤ g0 i ∧ g0 i < 605 := fun i =>
      ⟨Decidable.byContradiction fun hlt => hex3 ⟨i, by omega⟩, (h34 i).2⟩
    let i0 : Fin 13 := ⟨0, by omega⟩
    let t := fqNeg (g0 i0 % 121)
    let g1 : Fin 13 → Nat := fun i => transT t (g0 i)
    have hg1 : IsMonoNat 13 false g1 :=
      lift_aut (transT t) (fun u _ => transT_lt t u) (transT_inj t) (transT_aut t) hg0
    have hg1_i0 : g1 i0 = 484 := by
      have hb : g0 i0 / 121 = 4 := by have := hall4 i0; omega
      change transT t (g0 i0) = 484
      rw [transT_to_zero (g0 i0) (hall4 i0).2, hb]
    let g2 : Fin 12 → Nat := fun i => g1 (fSkip 12 i0 i)
    have hg2 : IsMonoNat 12 false g2 := drop_vertex hg1 i0
    refine noCliqueM10_blue_false LeapsInBounds.Proofs.Ramsey715.BlueA0.a2_b4_no_k12 hg2 ?_
    intro j
    have ⟨hlo, hhi⟩ := hall4 (fSkip 12 i0 j)
    obtain ⟨hlt, hblk⟩ := transT_preserves_block t (g0 (fSkip 12 i0 j)) hhi
    have hne : g2 j ≠ 484 := by rw [← hg1_i0]; exact hg1.2.1 _ _ (fSkip_ne 12 i0 j)
    have hadj : adj610Nat 484 (g2 j) = false := by
      rw [← hg1_i0]; exact hg1.2.2 i0 _ (fSkip_ne 12 i0 j).symm
    exact a2_b4_bridge ⟨g2 j, hg2.1 j⟩ (by dsimp only [g2, g1]; omega) hlt hne hadj

/-- No blue `K_14` exists inside blocks `{2, 3, 4}` (`242 ≤ v < 605`). -/
private theorem no_blue_k14_in_234 (g0 : Fin 14 → Nat) (hg0 : IsMonoNat 14 false g0)
    (h234 : ∀ i : Fin 14, 242 ≤ g0 i ∧ g0 i < 605) : False := by
  by_cases hex2 : ∃ i0 : Fin 14, g0 i0 < 363
  · obtain ⟨i0, hi0_lt⟩ := hex2
    have hi0_blk : g0 i0 / 121 = 2 := by have := h234 i0; omega
    let t := fqNeg (g0 i0 % 121)
    let g1 : Fin 14 → Nat := fun i => transT t (g0 i)
    have hg1 : IsMonoNat 14 false g1 :=
      lift_aut (transT t) (fun u _ => transT_lt t u) (transT_inj t) (transT_aut t) hg0
    have hg1_234 : ∀ i : Fin 14, 242 ≤ g1 i ∧ g1 i < 605 := fun i => by
      have ⟨hlo, hhi⟩ := h234 i
      obtain ⟨hlt, hblk⟩ := transT_preserves_block t (g0 i) hhi
      dsimp only [g1]; omega
    have hg1_i0 : g1 i0 = 242 := by
      change transT t (g0 i0) = 242
      rw [transT_to_zero (g0 i0) (h234 i0).2, hi0_blk]
    let g2 : Fin 13 → Nat := fun i => g1 (fSkip 13 i0 i)
    have hg2 : IsMonoNat 13 false g2 := drop_vertex hg1 i0
    have hg2_234 : ∀ i : Fin 13, 242 ≤ g2 i ∧ g2 i < 605 := fun i => hg1_234 _
    have hg2_ne : ∀ i : Fin 13, g2 i ≠ 242 := fun i => by
      rw [← hg1_i0]; exact hg1.2.1 _ _ (fSkip_ne 13 i0 i)
    have hg2_adj : ∀ i : Fin 13, adj610Nat 242 (g2 i) = false := fun i => by
      rw [← hg1_i0]; exact hg1.2.2 i0 _ (fSkip_ne 13 i0 i).symm
    obtain ⟨i1, hi1_min⟩ := exists_min_key 12 (fun i => a1Oid (g2 i))
    let idx := a1Oid (g2 i1)
    have hsp := a1_orbit_specs ⟨g2 i1, hg2.1 i1⟩ (hg2_234 i1).1 (hg2_234 i1).2 (hg2_ne i1) (hg2_adj i1)
    let h := a1ToH (g2 i1)
    let g3 : Fin 13 → Nat := fun i => powH h (g2 i)
    have hg3 : IsMonoNat 13 false g3 := lift_aut (powH h) (powH_lt h) (powH_inj h) (powH_aut h) hg2
    have hg3_i1 : g3 i1 = a1Rep idx := hsp.2.2.1
    have hg3_234 : ∀ i : Fin 13, 242 ≤ g3 i ∧ g3 i < 605 := fun i => by
      have ⟨hlo, hhi⟩ := hg2_234 i
      obtain ⟨hlt, hblk⟩ := powH_preserves_block h (g2 i) hhi
      dsimp only [g3]; omega
    have hg3_ne : ∀ i : Fin 13, g3 i ≠ 242 := fun i => by
      intro heq; rw [← powH_fix_242 h] at heq
      exact hg2_ne i (powH_inj h (g2 i) 242 (hg2.1 i) (by omega) heq)
    have hg3_adj : ∀ i : Fin 13, adj610Nat 242 (g3 i) = false := fun i => by
      change adj610Nat 242 (powH h (g2 i)) = false
      rw [← powH_fix_242 h, powH_aut h 242 (g2 i) (by omega) (hg2.1 i)]
      exact hg2_adj i
    have hg3_oid : ∀ i : Fin 13, a1Oid (g3 i) ≥ idx := fun i => by
      have hpres := powH_preserves_oid a1Oid
        (fun v => 242 ≤ v ∧ v < 605 ∧ v ≠ 242 ∧ adj610Nat 242 v = false)
        (fun v ⟨hlo, hhi, hne, hadj⟩ => by
          obtain ⟨hlt, hblk⟩ := powH_preserves_block 1 v hhi
          have hst : stabH1 v = powH 1 v := rfl
          refine ⟨by rw [hst]; omega, hlt, ?_, ?_⟩
          · intro heq; rw [← powH_fix_242 1] at heq; exact hne (powH_inj 1 v 242 (by omega) (by omega) heq)
          · change adj610Nat 242 (powH 1 v) = false
            rw [← powH_fix_242 1, powH_aut 1 242 v (by omega) (by omega)]; exact hadj)
        (fun v ⟨hlo, hhi, hne, hadj⟩ => (a1_orbit_specs ⟨v, by omega⟩ hlo hhi hne hadj).2.2.2.2)
        h (g2 i) ⟨(hg2_234 i).1, (hg2_234 i).2, hg2_ne i, hg2_adj i⟩
      change a1Oid (powH h (g2 i)) ≥ idx
      rw [hpres]; exact hi1_min i
    let g4 : Fin 12 → Nat := fun i => g3 (fSkip 12 i1 i)
    have hg4 : IsMonoNat 12 false g4 := drop_vertex hg3 i1
    have hno_a1 : NoCliqueM10 rowB10 12 (maskA1 idx) := by
      if hlt1 : idx < 1 then
        exact LeapsInBounds.Proofs.Ramsey715.BlueA0.a1_orbit_no_k12_part0 idx hlt1
      else
        exact LeapsInBounds.Proofs.Ramsey715.BlueA1.a1_orbit_no_k12_part1 idx (by omega) hsp.1
    refine noCliqueM10_blue_false hno_a1 hg4 ?_
    intro j
    have hne : g4 j ≠ a1Rep idx := by rw [← hg3_i1]; exact hg3.2.1 _ _ (fSkip_ne 12 i1 j)
    have hadj_rep : adj610Nat (a1Rep idx) (g4 j) = false := by
      rw [← hg3_i1]; exact hg3.2.2 i1 _ (fSkip_ne 12 i1 j).symm
    exact a1_mask_bridge ⟨idx, hsp.1⟩ ⟨g4 j, hg4.1 j⟩ (hg3_234 _).1 (hg3_234 _).2 (hg3_ne _)
      (hg3_adj _) hadj_rep (hg3_oid _) hne
  · -- All 14 vertices lie in blocks 3..4 -> drop one to get 13 in blocks 3..4
    let g1 : Fin 13 → Nat := fun i => g0 (fSkip 13 ⟨0, by omega⟩ i)
    refine no_blue_k13_in_34 g1 (drop_vertex hg0 ⟨0, by omega⟩) ?_
    intro i
    exact ⟨Decidable.byContradiction fun hlt => hex2 ⟨fSkip 13 ⟨0, by omega⟩ i, by dsimp only [g1] at hlt; omega⟩, (h234 _).2⟩

/-! ### Part 2d: Pure Base (0 Apexes) — 5-Block Pigeonhole + Sym4 Reduction -/

private theorem baseNoK12 (gidx : Nat) (h : gidx < 20) : NoCliqueM10 rowB10 12 (maskBase gidx) :=
  match gidx with
  | 0 => LeapsInBounds.Proofs.Ramsey715.BlueB0.base_no_k12_0
  | 1 => LeapsInBounds.Proofs.Ramsey715.BlueB1.base_no_k12_1
  | 2 => LeapsInBounds.Proofs.Ramsey715.BlueB2.base_no_k12_2
  | 3 => LeapsInBounds.Proofs.Ramsey715.BlueB2.base_no_k12_3
  | 4 => LeapsInBounds.Proofs.Ramsey715.BlueB3.base_no_k12_4
  | 5 => LeapsInBounds.Proofs.Ramsey715.BlueB3.base_no_k12_5
  | 6 => LeapsInBounds.Proofs.Ramsey715.BlueB4.base_no_k12_6
  | 7 => LeapsInBounds.Proofs.Ramsey715.BlueB4.base_no_k12_7
  | 8 => LeapsInBounds.Proofs.Ramsey715.BlueB0.base_no_k12_8
  | 9 => LeapsInBounds.Proofs.Ramsey715.BlueB4.base_no_k12_9
  | 10 => LeapsInBounds.Proofs.Ramsey715.BlueB5.base_no_k12_10
  | 11 => LeapsInBounds.Proofs.Ramsey715.BlueB5.base_no_k12_11
  | 12 => LeapsInBounds.Proofs.Ramsey715.BlueB5.base_no_k12_12
  | 13 => LeapsInBounds.Proofs.Ramsey715.BlueB5.base_no_k12_13
  | 14 => LeapsInBounds.Proofs.Ramsey715.BlueB6.base_no_k12_14
  | 15 => LeapsInBounds.Proofs.Ramsey715.BlueB6.base_no_k12_15
  | 16 => LeapsInBounds.Proofs.Ramsey715.BlueB6.base_no_k12_16
  | 17 => LeapsInBounds.Proofs.Ramsey715.BlueB7.base_no_k12_17
  | 18 => LeapsInBounds.Proofs.Ramsey715.BlueB7.base_no_k12_18
  | 19 => LeapsInBounds.Proofs.Ramsey715.BlueB7.base_no_k12_19
  | _ + 20 => absurd h (by omega)

private def b0Cid (x : Nat) : Nat :=
  match coset121 x with
  | 3 => 0  -- rep = 3
  | 2 => 1  -- rep = 4
  | 4 => 2  -- rep = 5
  | _ => 3

private def b0Rep (ci : Nat) : Nat :=
  match ci with
  | 0 => 3 | 1 => 4 | _ => 5

private def baseOffset (ci : Nat) : Nat :=
  match ci with
  | 0 => 0 | 1 => 14 | _ => 19

private def wOid (ci w : Nat) : Nat :=
  match ci with
  | 0 => (0x1f1fc84f8fff17cbf3a3e83fca637fffffffffffe9ffffffabfffffecffd7f6b7ebffdadfafff67febffd5fffffffffffffffffffe9fffe747d07f94c62fc7f213e3ffc5ffffe0083fffffff >>> (5 * w)) &&& 31
  | 1 => (0x1fffc1fffffffffe1fffff0fc5f17fe3fffe3fffffffffffffffffffffffff27fffffc9fffffffffffffffffffffffffffffe3fffffffc7ffffe1f8be2f87ff07fffffffffffffffffffffff >>> (5 * w)) &&& 31
  | _ => (0x1fffffffffffffffff83ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffffffff >>> (5 * w)) &&& 31

private def wCode (ci w : Nat) : Nat :=
  match ci with
  | 0 => (0x891044a14a40000100100104920c3000000000000003c03c0cc000020000 >>> (2 * w)) &&& 3
  | 1 => (0x40001008841020000000000400000000000000300000330000000000000 >>> (2 * w)) &&& 3
  | _ => (0x100000000000000000000000000000000000000000000000000000 >>> (2 * w)) &&& 3

private def wRep (ci idx : Nat) : Nat :=
  match ci with
  | 0 => [6, 7, 13, 16, 18, 23, 24, 28, 29, 36, 53, 56, 59, 64].getD idx 0
  | 1 => [19, 22, 24, 33, 65].getD idx 0
  | _ => [31].getD idx 0

private def sym4 (rep code u : Nat) : Nat :=
  match code with
  | 0 => u
  | 1 => frob u
  | 2 => swapBase rep u
  | _ => frob (swapBase rep u)

private theorem sym4_lt (rep code u : Nat) (hu : u < 610) : sym4 rep code u < 610 := by
  unfold sym4
  split
  · exact hu
  · exact frob_lt u
  · exact swapBase_lt rep u
  · exact frob_lt (swapBase rep u)

private theorem sym4_inj (rep code u v : Nat) (hu : u < 610) (hv : v < 610)
    (heq : sym4 rep code u = sym4 rep code v) : u = v := by
  unfold sym4 at heq
  split at heq
  · exact heq
  · exact frob_inj u v hu hv heq
  · exact swapBase_inj rep u v hu hv heq
  · exact swapBase_inj rep u v hu hv (frob_inj _ _ (swapBase_lt rep u) (swapBase_lt rep v) heq)

private theorem sym4_aut (rep code u v : Nat) (hu : u < 610) (hv : v < 610) :
    adj610Nat (sym4 rep code u) (sym4 rep code v) = adj610Nat u v := by
  unfold sym4
  split
  · rfl
  · exact frob_aut u v hu hv
  · exact swapBase_aut rep u v hu hv
  · rw [frob_aut _ _ (swapBase_lt rep u) (swapBase_lt rep v), swapBase_aut rep u v hu hv]

private theorem sym4_base_block (rep code u : Nat) (hu : u < 605) :
    sym4 rep code u < 605 ∧ (sym4 rep code u) / 121 = u / 121 := by
  have hfrob : ∀ x, x < 605 → frob x < 605 ∧ frob x / 121 = x / 121 := fun x hx => by
    unfold frob mkAut; simp only [hx, ite_true]; have := fqPow11_lt (x % 121); omega
  have hswap : ∀ x, x < 605 → swapBase rep x < 605 ∧ swapBase rep x / 121 = x / 121 := fun x hx => by
    unfold swapBase mkAut; simp only [hx, ite_true]; have := fqSub_lt rep (x % 121); omega
  unfold sym4
  split
  · exact ⟨hu, rfl⟩
  · exact hfrob u hu
  · exact hswap u hu
  · obtain ⟨h1, h2⟩ := hswap u hu
    obtain ⟨h3, h4⟩ := hfrob _ h1
    exact ⟨h3, h4.trans h2⟩

private theorem b0Cid_blue_lt3 :
    ∀ x : Fin 121, x.val ≠ 0 → adj610Nat 0 x.val = false → b0Cid x.val < 3 := by decide

private theorem b0Cid_neg :
    ∀ d : Fin 121, b0Cid (fqNeg d.val) = b0Cid d.val := by decide

private theorem b0Cid_mul85 :
    ∀ d : Fin 121, d.val ≠ 0 → b0Cid (fqMul 85 d.val) = b0Cid d.val := by decide

private theorem b0Cid_mul85Iter : ∀ (h d : Nat), d < 121 → d ≠ 0 →
    b0Cid (mul85Iter h d) = b0Cid d
  | 0, _, _, _ => rfl
  | h + 1, d, hd, hne => by
    unfold mul85Iter
    have hprev_lt : mul85Iter h d < 121 := by
      cases h with
      | zero => exact hd
      | succ _ => exact fqMul_lt _ _
    have hprev_ne : mul85Iter h d ≠ 0 := by
      clear hprev_lt
      induction h with
      | zero => exact hne
      | succ h' ih =>
        unfold mul85Iter
        have hlt' : mul85Iter h' d < 121 := by
          cases h' with | zero => exact hd | succ _ => exact fqMul_lt _ _
        intro h0
        exact ih ((fqMul_85_zero ⟨mul85Iter h' d, hlt'⟩).mp h0)
    rw [b0Cid_mul85 ⟨mul85Iter h d, hprev_lt⟩ hprev_ne]
    exact b0Cid_mul85Iter h d hd hne

private theorem b0_opow_to_rep :
    ∀ x : Fin 121, x.val ≠ 0 → b0Cid x.val < 3 →
      mul85Iter (opow121 x.val) x.val = b0Rep (b0Cid x.val) := by decide

private theorem sym4_preserves_pair :
    ∀ (ci : Fin 3) (code : Fin 4),
      (sym4 (b0Rep ci.val) code.val 0 = 0 ∧ sym4 (b0Rep ci.val) code.val (b0Rep ci.val) = b0Rep ci.val) ∨
      (sym4 (b0Rep ci.val) code.val 0 = b0Rep ci.val ∧ sym4 (b0Rep ci.val) code.val (b0Rep ci.val) = 0) := by
  decide

private theorem w_orbit_specs :
    ∀ (ci : Fin 3) (w : Fin 121),
      w.val ≠ 0 → w.val ≠ b0Rep ci.val →
      adj610Nat 0 w.val = false → adj610Nat (b0Rep ci.val) w.val = false →
      b0Cid w.val ≥ ci.val → b0Cid (fqSub w.val (b0Rep ci.val)) ≥ ci.val →
      baseOffset ci.val + wOid ci.val w.val < 20 ∧
      wCode ci.val w.val < 4 ∧
      sym4 (b0Rep ci.val) (wCode ci.val w.val) w.val = wRep ci.val (wOid ci.val w.val) ∧
      wRep ci.val (wOid ci.val w.val) ≤ w.val ∧
      (∀ c : Fin 4, wOid ci.val (sym4 (b0Rep ci.val) c.val w.val) = wOid ci.val w.val) := by
  decide

private theorem base_mask_bridge :
    ∀ (ci : Fin 3) (idx : Fin 14) (v : Fin 605),
      baseOffset ci.val + idx.val < 20 →
      (ci.val = 0 → idx.val < 14) →
      (ci.val = 1 → idx.val < 5) →
      (ci.val = 2 → idx.val < 1) →
      v.val ≠ 0 → v.val ≠ b0Rep ci.val → v.val ≠ wRep ci.val idx.val →
      adj610Nat 0 v.val = false → adj610Nat (b0Rep ci.val) v.val = false →
      adj610Nat (wRep ci.val idx.val) v.val = false →
      (v.val < 121 → b0Cid v.val ≥ ci.val ∧ b0Cid (fqSub v.val (b0Rep ci.val)) ≥ ci.val ∧ wOid ci.val v.val ≥ idx.val) →
      (maskBase (baseOffset ci.val + idx.val)).testBit v.val = true := by
  decide

/-- 5-block pigeonhole on 15 vertices: some block `b < 5` contains 3 distinct indices. -/
private def countBlk (blk : Nat) (f : Fin 15 → Nat) : Nat :=
  (List.finRange 15).countP (fun i => f i == blk)

private theorem sum_countBlk (f : Fin 15 → Nat) (hf : ∀ i, f i < 5) :
    countBlk 0 f + countBlk 1 f + countBlk 2 f + countBlk 3 f + countBlk 4 f = 15 := by
  have hgen : ∀ (l : List (Fin 15)),
      l.countP (fun i => f i == 0) + l.countP (fun i => f i == 1) +
      l.countP (fun i => f i == 2) + l.countP (fun i => f i == 3) +
      l.countP (fun i => f i == 4) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      have hx := hf x
      match hx0 : f x with
      | 0 | 1 | 2 | 3 | 4 => simp; omega
      | _ + 5 => omega
  have hlen : (List.finRange 15).length = 15 := List.length_finRange
  exact (hgen (List.finRange 15)).trans hlen

private theorem exists_three_of_countP {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup → 3 ≤ l.countP p →
      ∃ a b c, a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p a = true ∧ p b = true ∧ p c = true
  | [], _, h => by simp at h
  | x :: xs, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons] at h
    cases hpx : p x with
    | false =>
      simp only [hpx, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, pa, pb, pc⟩ := exists_three_of_countP p xs hnd.2 h
      exact ⟨a, b, c, List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, List.mem_cons_of_mem x hc,
        hab, hac, hbc, pa, pb, pc⟩
    | true =>
      simp only [hpx, ite_true] at h
      have h2 : 2 ≤ xs.countP p := by omega
      have hex2 : ∀ (ys : List α), ys.Nodup → 2 ≤ ys.countP p →
          ∃ b c, b ∈ ys ∧ c ∈ ys ∧ b ≠ c ∧ p b = true ∧ p c = true := by
        intro ys
        induction ys with
        | nil => intro _ hc; simp at hc
        | cons y yt ihy =>
          intro hynd hyc
          rw [List.nodup_cons] at hynd
          simp only [List.countP_cons] at hyc
          cases hpy : p y with
          | false =>
            simp only [hpy, Bool.false_eq_true, ite_false, Nat.add_zero] at hyc
            obtain ⟨b, c, hb, hc, hbc, pb, pc⟩ := ihy hynd.2 hyc
            exact ⟨b, c, List.mem_cons_of_mem y hb, List.mem_cons_of_mem y hc, hbc, pb, pc⟩
          | true =>
            simp only [hpy, ite_true] at hyc
            have h1 : 0 < yt.countP p := by omega
            obtain ⟨c, hc, pc⟩ := List.countP_pos_iff.mp h1
            exact ⟨y, c, List.mem_cons_self .., List.mem_cons_of_mem y hc,
              fun heq => hynd.1 (heq ▸ hc), hpy, pc⟩
      obtain ⟨b, c, hb, hc, hbc, pb, pc⟩ := hex2 xs hnd.2 h2
      exact ⟨x, b, c, List.mem_cons_self .., List.mem_cons_of_mem x hb, List.mem_cons_of_mem x hc,
        fun heq => hnd.1 (heq ▸ hb), fun heq => hnd.1 (heq ▸ hc), hbc, hpx, pb, pc⟩

private theorem no_blue_k15_pure_base (g0 : Fin 15 → Nat) (hg0 : IsMonoNat 15 false g0)
    (hbase : ∀ i : Fin 15, g0 i < 605) : False := by
  -- 5-block pigeonhole: some block b < 5 has >= 3 vertices
  let blkOf : Fin 15 → Nat := fun i => g0 i / 121
  have hsum := sum_countBlk blkOf (fun i => by have := hbase i; dsimp only [blkOf]; omega)
  have hex_b : ∃ b : Nat, b < 5 ∧ 3 ≤ countBlk b blkOf := by
    by_cases h0 : 3 ≤ countBlk 0 blkOf
    · exact ⟨0, by omega, h0⟩
    by_cases h1 : 3 ≤ countBlk 1 blkOf
    · exact ⟨1, by omega, h1⟩
    by_cases h2 : 3 ≤ countBlk 2 blkOf
    · exact ⟨2, by omega, h2⟩
    by_cases h3 : 3 ≤ countBlk 3 blkOf
    · exact ⟨3, by omega, h3⟩
    exact ⟨4, by omega, by omega⟩
  obtain ⟨b, hb_lt, hb_cnt⟩ := hex_b
  obtain ⟨ia, ib, ic, _, _, _, hab, hac, hbc, hpa, hpb, hpc⟩ :=
    exists_three_of_countP (fun i => blkOf i == b) (List.finRange 15) (List.nodup_finRange 15) hb_cnt
  -- Shift block b to block 0 via powR (5 - b)
  let r := 5 - b
  let g1 : Fin 15 → Nat := fun i => powR r (g0 i)
  have hg1 : IsMonoNat 15 false g1 := lift_aut (powR r) (powR_lt r) (powR_inj r) (powR_aut r) hg0
  have hg1_base : ∀ i : Fin 15, g1 i < 605 := fun i => (powR_base_block r (g0 i) (hbase i)).1
  have hblk0 : ∀ i : Fin 15, blkOf i = b → g1 i < 121 := fun i hbi => by
    obtain ⟨hlt, hdv⟩ := powR_base_block r (g0 i) (hbase i)
    have h0 : (g0 i / 121 + (5 - b)) % 5 = 0 := by
      have : g0 i / 121 = b := hbi
      omega
    rw [h0] at hdv; dsimp only [g1]; omega
  have hia0 : g1 ia < 121 := hblk0 ia (eq_of_beq hpa)
  have hib0 : g1 ib < 121 := hblk0 ib (eq_of_beq hpb)
  have hic0 : g1 ic < 121 := hblk0 ic (eq_of_beq hpc)
  -- Pick ordered pair (i0, i1) in block 0 minimizing b0Cid (fqSub (g1 j) (g1 i))
  let pairKey : Fin 225 → Nat := fun p =>
    let i : Fin 15 := ⟨p.val / 15, by omega⟩
    let j : Fin 15 := ⟨p.val % 15, Nat.mod_lt _ (by omega)⟩
    if i ≠ j ∧ g1 i < 121 ∧ g1 j < 121 then b0Cid (fqSub (g1 j) (g1 i)) else 10
  obtain ⟨pmin, hpmin⟩ := exists_min_key 224 pairKey
  let i0 : Fin 15 := ⟨pmin.val / 15, by omega⟩
  let i1 : Fin 15 := ⟨pmin.val % 15, Nat.mod_lt _ (by omega)⟩
  have hpab_lt : pairKey ⟨15 * ia.val + ib.val, by omega⟩ < 3 := by
    have hd : (15 * ia.val + ib.val) / 15 = ia.val := by omega
    have hm : (15 * ia.val + ib.val) % 15 = ib.val := by omega
    dsimp only [pairKey]
    have hif : (⟨(15 * ia.val + ib.val) / 15, by omega⟩ : Fin 15) ≠ ⟨(15 * ia.val + ib.val) % 15, Nat.mod_lt _ (by omega)⟩ ∧
        g1 ⟨(15 * ia.val + ib.val) / 15, by omega⟩ < 121 ∧ g1 ⟨(15 * ia.val + ib.val) % 15, Nat.mod_lt _ (by omega)⟩ < 121 := by
      refine ⟨fun heq => hab (Fin.ext (by have hval := congrArg Fin.val heq; dsimp only at hval; omega)), ?_, ?_⟩
      · simpa [hd] using hia0
      · simpa [hm] using hib0
    rw [ite_eq_left_of_eq_true _ _ (eq_true hif)]
    have hdiff_ne : fqSub (g1 ib) (g1 ia) ≠ 0 := by
      intro h0; exact hg1.2.1 ia ib hab ((fqSub_eq_zero_iff (g1 ib) (g1 ia) hib0 hia0).mp h0).symm
    have hadj_diff : adj610Nat 0 (fqSub (g1 ib) (g1 ia)) = false := by
      have htr := transT_aut (fqNeg (g1 ia)) (g1 ia) (g1 ib) (hg1.1 ia) (hg1.1 ib)
      have hta : transT (fqNeg (g1 ia)) (g1 ia) = 0 := by
        have := transT_to_zero (g1 ia) (hg1_base ia)
        have hdiv : g1 ia / 121 = 0 := by omega
        have hmod : g1 ia % 121 = g1 ia := Nat.mod_eq_of_lt hia0
        rw [hdiv, hmod] at this; exact this
      have htb : transT (fqNeg (g1 ia)) (g1 ib) = fqSub (g1 ib) (g1 ia) := by
        unfold transT mkAut; simp only [hg1_base ib, ite_true]
        have hd2 : g1 ib / 121 = 0 := by omega
        have hm2 : g1 ib % 121 = g1 ib := Nat.mod_eq_of_lt hib0
        rw [hd2, hm2]; unfold fqAdd fqNeg fqSub; omega
      rw [hta, htb] at htr; rw [htr]; exact hg1.2.2 ia ib hab
    have hres := b0Cid_blue_lt3 ⟨fqSub (g1 ib) (g1 ia), fqSub_lt _ _⟩ hdiff_ne hadj_diff
    simpa [hd, hm] using hres
  have hpmin_lt3 : pairKey pmin < 3 := Nat.lt_of_le_of_lt (hpmin ⟨15 * ia.val + ib.val, by omega⟩) hpab_lt
  have hcond : i0 ≠ i1 ∧ g1 i0 < 121 ∧ g1 i1 < 121 := by
    exact Decidable.byContradiction fun hn => by
      have : pairKey pmin = 10 := by dsimp only [pairKey]; exact ite_eq_right_of_eq_false _ _ (eq_false hn)
      omega
  obtain ⟨hi01, hi0_lt, hi1_lt⟩ := hcond
  let ci := b0Cid (fqSub (g1 i1) (g1 i0))
  have hci_lt3 : ci < 3 := by
    have : pairKey pmin = ci := by dsimp only [pairKey]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hi01, hi0_lt, hi1_lt⟩)
    omega
  have hmin_pair : ∀ i j : Fin 15, i ≠ j → g1 i < 121 → g1 j < 121 →
      ci ≤ b0Cid (fqSub (g1 j) (g1 i)) := fun i j hij hi hj => by
    have hle := hpmin ⟨15 * i.val + j.val, by omega⟩
    have hp1 : pairKey pmin = ci := by dsimp only [pairKey]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hi01, hi0_lt, hi1_lt⟩)
    have hd : (15 * i.val + j.val) / 15 = i.val := by omega
    have hm : (15 * i.val + j.val) % 15 = j.val := by omega
    have hp2 : pairKey ⟨15 * i.val + j.val, by omega⟩ = b0Cid (fqSub (g1 j) (g1 i)) := by
      dsimp only [pairKey]
      have hif : (⟨(15 * i.val + j.val) / 15, by omega⟩ : Fin 15) ≠ ⟨(15 * i.val + j.val) % 15, Nat.mod_lt _ (by omega)⟩ ∧
          g1 ⟨(15 * i.val + j.val) / 15, by omega⟩ < 121 ∧ g1 ⟨(15 * i.val + j.val) % 15, Nat.mod_lt _ (by omega)⟩ < 121 := by
        refine ⟨fun heq => hij (Fin.ext (by have hval := congrArg Fin.val heq; dsimp only at hval; omega)), ?_, ?_⟩
        · simpa [hd] using hi
        · simpa [hm] using hj
      rw [ite_eq_left_of_eq_true _ _ (eq_true hif)]
      simp only [hd, hm]
    omega
  -- Map (g1 i0, g1 i1) -> (0, b0Rep ci) via powH (opow121 diff) ∘ transT (fqNeg (g1 i0))!
  let t := fqNeg (g1 i0)
  let g2 : Fin 15 → Nat := fun i => transT t (g1 i)
  have hg2 : IsMonoNat 15 false g2 := lift_aut (transT t) (fun u _ => transT_lt t u) (transT_inj t) (transT_aut t) hg1
  have hg2_base : ∀ i : Fin 15, g2 i < 605 := fun i => (transT_preserves_block t (g1 i) (hg1_base i)).1
  have hg2_b0 : ∀ i : Fin 15, g1 i < 121 ↔ g2 i < 121 := fun i => by
    obtain ⟨hlt, hdv⟩ := transT_preserves_block t (g1 i) (hg1_base i)
    dsimp only [g2]; omega
  have hg2_i0 : g2 i0 = 0 := by
    have := transT_to_zero (g1 i0) (hg1_base i0)
    have hd : g1 i0 / 121 = 0 := by omega
    have hm : g1 i0 % 121 = g1 i0 := Nat.mod_eq_of_lt hi0_lt
    rw [hd, hm] at this; exact this
  have hg2_i1 : g2 i1 = fqSub (g1 i1) (g1 i0) := by
    unfold g2 transT mkAut; simp only [hg1_base i1, ite_true]
    have hd : g1 i1 / 121 = 0 := by omega
    have hm : g1 i1 % 121 = g1 i1 := Nat.mod_eq_of_lt hi1_lt
    rw [hd, hm]; unfold t fqAdd fqNeg fqSub; omega
  let h := opow121 (g2 i1)
  let g3 : Fin 15 → Nat := fun i => powH h (g2 i)
  have hg3 : IsMonoNat 15 false g3 := lift_aut (powH h) (powH_lt h) (powH_inj h) (powH_aut h) hg2
  have hg3_base : ∀ i : Fin 15, g3 i < 605 := fun i => (powH_preserves_block h (g2 i) (hg2_base i)).1
  have hg3_b0 : ∀ i : Fin 15, g2 i < 121 ↔ g3 i < 121 := fun i => by
    obtain ⟨hlt, hdv⟩ := powH_preserves_block h (g2 i) (hg2_base i)
    dsimp only [g3]; omega
  have hg3_i0 : g3 i0 = 0 := by change powH h (g2 i0) = 0; rw [hg2_i0, powH_fix_zero h]
  have hg3_i1 : g3 i1 = b0Rep ci := by
    have hlt2 : g2 i1 < 121 := by rw [hg2_i1]; exact fqSub_lt _ _
    have hne2 : g2 i1 ≠ 0 := by
      rw [hg2_i1]; intro h0; exact hg1.2.1 i0 i1 hi01 ((fqSub_eq_zero_iff (g1 i1) (g1 i0) hi1_lt hi0_lt).mp h0).symm
    change powH h (g2 i1) = b0Rep ci
    rw [powH_base h (g2 i1) (by omega)]
    have hd : g2 i1 / 121 = 0 := by omega
    have hm : g2 i1 % 121 = g2 i1 := Nat.mod_eq_of_lt hlt2
    rw [hd, hm, Nat.mul_zero, Nat.zero_add]
    have hspec := b0_opow_to_rep ⟨g2 i1, hlt2⟩ hne2 (by dsimp only; rw [hg2_i1]; exact hci_lt3)
    simpa [h, hg2_i1, ci] using hspec
  -- Every block-0 vertex j ∉ {i0, i1} in g3 satisfies b0Cid(g3 j) >= ci AND b0Cid(fqSub (g3 j) (b0Rep ci)) >= ci!
  have hg3_cid : ∀ j : Fin 15, g3 j < 121 → j ≠ i0 → j ≠ i1 →
      ci ≤ b0Cid (g3 j) ∧ ci ≤ b0Cid (fqSub (g3 j) (b0Rep ci)) := by
    intro j hj3 hj0 hj1
    have hj2 : g2 j < 121 := (hg3_b0 j).mpr hj3
    have hj1_lt : g1 j < 121 := (hg2_b0 j).mpr hj2
    have hg2j_eq : g2 j = fqSub (g1 j) (g1 i0) := by
      unfold g2 transT mkAut; simp only [hg1_base j, ite_true]
      have hd : g1 j / 121 = 0 := by omega
      have hm : g1 j % 121 = g1 j := Nat.mod_eq_of_lt hj1_lt
      rw [hd, hm]; unfold t fqAdd fqNeg fqSub; omega
    have hg3j_eq : g3 j = mul85Iter h (g2 j) := by
      change powH h (g2 j) = _
      rw [powH_base h (g2 j) (by omega)]
      have hd : g2 j / 121 = 0 := by omega
      have hm : g2 j % 121 = g2 j := Nat.mod_eq_of_lt hj2
      rw [hd, hm, Nat.mul_zero, Nat.zero_add]
    have hsub_eq : fqSub (g3 j) (b0Rep ci) = mul85Iter h (fqSub (g2 j) (g2 i1)) := by
      rw [← hg3_i1, hg3j_eq]
      have hg3i1_eq : g3 i1 = mul85Iter h (g2 i1) := by
        have hlt2 : g2 i1 < 121 := by rw [hg2_i1]; exact fqSub_lt _ _
        change powH h (g2 i1) = _
        rw [powH_base h (g2 i1) (by omega)]
        have hd : g2 i1 / 121 = 0 := by omega
        have hm : g2 i1 % 121 = g2 i1 := Nat.mod_eq_of_lt hlt2
        rw [hd, hm, Nat.mul_zero, Nat.zero_add]
      rw [hg3i1_eq]
      have hlin : ∀ (m a b : Nat), a < 121 → b < 121 →
          fqSub (mul85Iter m a) (mul85Iter m b) = mul85Iter m (fqSub a b) := by
        intro m; induction m with
        | zero => intro a b _ _; rfl
        | succ m ih =>
          intro a b ha hb
          unfold mul85Iter
          have ha' : mul85Iter m a < 121 := by cases m with | zero => exact ha | succ _ => exact fqMul_lt _ _
          have hb' : mul85Iter m b < 121 := by cases m with | zero => exact hb | succ _ => exact fqMul_lt _ _
          rw [fqSub_mul85 _ _ hb' ha', ih a b ha hb]
      exact hlin h (g2 j) (g2 i1) hj2 (by rw [hg2_i1]; exact fqSub_lt _ _)
    have hdiff2 : fqSub (g2 j) (g2 i1) = fqSub (g1 j) (g1 i1) := by
      rw [hg2j_eq, hg2_i1]
      -- fqSub (fqSub (g1 j) (g1 i0)) (fqSub (g1 i1) (g1 i0)) = fqSub (g1 j) (g1 i1)
      have h1 : g2 j = fqAdd (g1 j) t := by
        unfold g2 transT mkAut; simp only [hg1_base j, ite_true]
        have hd : g1 j / 121 = 0 := by omega
        have hm : g1 j % 121 = g1 j := Nat.mod_eq_of_lt hj1_lt
        rw [hd, hm]; omega
      have h2 : g2 i1 = fqAdd (g1 i1) t := by
        unfold g2 transT mkAut; simp only [hg1_base i1, ite_true]
        have hd : g1 i1 / 121 = 0 := by omega
        have hm : g1 i1 % 121 = g1 i1 := Nat.mod_eq_of_lt hi1_lt
        rw [hd, hm]; omega
      rw [← hg2j_eq, ← hg2_i1, h1, h2]
      exact fqSub_add (g1 i1) (g1 j) t hi1_lt hj1_lt
    have hne_a : g2 j ≠ 0 := by
      rw [← hg2_i0]; exact hg2.2.1 j i0 hj0
    have hne_b : fqSub (g2 j) (g2 i1) ≠ 0 := by
      intro h0; exact hg2.2.1 j i1 hj1 ((fqSub_eq_zero_iff (g2 j) (g2 i1) hj2 (by rw [hg2_i1]; exact fqSub_lt _ _)).mp h0)
    constructor
    · rw [hg3j_eq, b0Cid_mul85Iter h (g2 j) hj2 hne_a, hg2j_eq]
      exact hmin_pair i0 j hj0.symm hi0_lt hj1_lt
    · rw [hsub_eq, b0Cid_mul85Iter h _ (fqSub_lt _ _) hne_b, hdiff2]
      exact hmin_pair i1 j hj1.symm hi1_lt hj1_lt
  -- At least one of ia, ib, ic is distinct from both i0 and i1, and lies in block 0!
  have hex3 : ∃ j : Fin 15, j ≠ i0 ∧ j ≠ i1 ∧ g3 j < 121 := by
    have hia3 : g3 ia < 121 := (hg3_b0 ia).mp ((hg2_b0 ia).mp hia0)
    have hib3 : g3 ib < 121 := (hg3_b0 ib).mp ((hg2_b0 ib).mp hib0)
    have hic3 : g3 ic < 121 := (hg3_b0 ic).mp ((hg2_b0 ic).mp hic0)
    if h1 : ia ≠ i0 ∧ ia ≠ i1 then exact ⟨ia, h1.1, h1.2, hia3⟩
    else if h2 : ib ≠ i0 ∧ ib ≠ i1 then exact ⟨ib, h2.1, h2.2, hib3⟩
    else
      refine ⟨ic, ?_, ?_, hic3⟩
      · intro hci0
        have hia_i1 : ia = i1 := by
          by_cases h' : ia = i0
          · exact absurd (h'.trans hci0.symm) hac
          · by_cases h'' : ia = i1
            · exact h''
            · exact absurd ⟨h', h''⟩ h1
        have hib_i1 : ib = i1 := by
          by_cases h' : ib = i0
          · exact absurd (h'.trans hci0.symm) hbc
          · by_cases h'' : ib = i1
            · exact h''
            · exact absurd ⟨h', h''⟩ h2
        exact hab (hia_i1.trans hib_i1.symm)
      · intro hci1
        have hia_i0 : ia = i0 := by
          by_cases h' : ia = i0
          · exact h'
          · by_cases h'' : ia = i1
            · exact absurd (h''.trans hci1.symm) hac
            · exact absurd ⟨h', h''⟩ h1
        have hib_i0 : ib = i0 := by
          by_cases h' : ib = i0
          · exact h'
          · by_cases h'' : ib = i1
            · exact absurd (h''.trans hci1.symm) hbc
            · exact absurd ⟨h', h''⟩ h2
        exact hab (hia_i0.trans hib_i0.symm)
  -- Pick i2 ∉ {i0, i1} with g3 i2 < 121 minimizing wOid ci (g3 i2)!
  let wKey : Fin 15 → Nat := fun j =>
    if j ≠ i0 ∧ j ≠ i1 ∧ g3 j < 121 then wOid ci (g3 j) else 100
  obtain ⟨i2, hi2_min⟩ := exists_min_key 14 wKey
  obtain ⟨jw, hjw0, hjw1, hjw_b0⟩ := hex3
  have hwsp_jw := w_orbit_specs ⟨ci, hci_lt3⟩ ⟨g3 jw, hjw_b0⟩
    (by rw [← hg3_i0]; exact hg3.2.1 jw i0 hjw0)
    (by rw [← hg3_i1]; exact hg3.2.1 jw i1 hjw1)
    (by rw [← hg3_i0]; exact hg3.2.2 i0 jw hjw0.symm)
    (by rw [← hg3_i1]; exact hg3.2.2 i1 jw hjw1.symm)
    (hg3_cid jw hjw_b0 hjw0 hjw1).1 (hg3_cid jw hjw_b0 hjw0 hjw1).2
  have hi2_lt20 : wKey i2 < 20 := by
    have hle := hi2_min jw
    have hkw : wKey jw = wOid ci (g3 jw) := by dsimp only [wKey]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hjw0, hjw1, hjw_b0⟩)
    have hlt20 : baseOffset ci + wOid ci (g3 jw) < 20 := hwsp_jw.1
    omega
  have hi2_cond : i2 ≠ i0 ∧ i2 ≠ i1 ∧ g3 i2 < 121 := by
    exact Decidable.byContradiction fun hn => by
      have : wKey i2 = 100 := by dsimp only [wKey]; exact ite_eq_right_of_eq_false _ _ (eq_false hn)
      omega
  obtain ⟨hi20, hi21, hi2_b0⟩ := hi2_cond
  let idx := wOid ci (g3 i2)
  have hwsp := w_orbit_specs ⟨ci, hci_lt3⟩ ⟨g3 i2, hi2_b0⟩
    (by rw [← hg3_i0]; exact hg3.2.1 i2 i0 hi20)
    (by rw [← hg3_i1]; exact hg3.2.1 i2 i1 hi21)
    (by rw [← hg3_i0]; exact hg3.2.2 i0 i2 hi20.symm)
    (by rw [← hg3_i1]; exact hg3.2.2 i1 i2 hi21.symm)
    (hg3_cid i2 hi2_b0 hi20 hi21).1 (hg3_cid i2 hi2_b0 hi20 hi21).2
  -- Apply sym4 (b0Rep ci) (wCode ci (g3 i2)) to map g3 i2 -> wRep ci idx while preserving {0, b0Rep ci}!
  let code := wCode ci (g3 i2)
  let g4 : Fin 15 → Nat := fun i => sym4 (b0Rep ci) code (g3 i)
  have hg4 : IsMonoNat 15 false g4 :=
    lift_aut (sym4 (b0Rep ci) code) (sym4_lt _ _) (sym4_inj _ _) (sym4_aut _ _) hg3
  have hg4_base : ∀ i : Fin 15, g4 i < 605 := fun i => (sym4_base_block (b0Rep ci) code (g3 i) (hg3_base i)).1
  have hg4_i2 : g4 i2 = wRep ci idx := hwsp.2.2.1
  have hpair := sym4_preserves_pair ⟨ci, hci_lt3⟩ ⟨code, hwsp.2.1⟩
  have hg4_pair : (g4 i0 = 0 ∧ g4 i1 = b0Rep ci) ∨ (g4 i0 = b0Rep ci ∧ g4 i1 = 0) := by
    change (sym4 (b0Rep ci) code (g3 i0) = 0 ∧ sym4 (b0Rep ci) code (g3 i1) = b0Rep ci) ∨
           (sym4 (b0Rep ci) code (g3 i0) = b0Rep ci ∧ sym4 (b0Rep ci) code (g3 i1) = 0)
    rw [hg3_i0, hg3_i1]; exact hpair
  -- Drop i0, i1, i2 to get 12 remaining vertices in maskBase (baseOffset ci + idx)!
  -- Easiest way to drop 3 distinct indices from Fin 15 -> Fin 12:
  let gA : Fin 14 → Nat := fun j => g4 (fSkip 14 i0 j)
  have hgA : IsMonoNat 14 false gA := drop_vertex hg4 i0
  have hex_i1A : ∃ j1 : Fin 14, fSkip 14 i0 j1 = i1 := by
    if h : i1.val < i0.val then
      refine ⟨⟨i1.val, by omega⟩, ?_⟩
      apply Fin.ext; unfold fSkip; simp [h]
    else
      refine ⟨⟨i1.val - 1, by omega⟩, ?_⟩
      apply Fin.ext; unfold fSkip
      have hne : i1.val ≠ i0.val := fun heq => hi01 (Fin.ext heq.symm)
      have hnot : ¬ (i1.val - 1 < i0.val) := by omega
      simp [hnot]; omega
  obtain ⟨j1, hj1_eq⟩ := hex_i1A
  let gB : Fin 13 → Nat := fun j => gA (fSkip 13 j1 j)
  have hgB : IsMonoNat 13 false gB := drop_vertex hgA j1
  have hex_i2B : ∃ j2 : Fin 13, fSkip 14 i0 (fSkip 13 j1 j2) = i2 := by
    have hex_i2A : ∃ k2 : Fin 14, fSkip 14 i0 k2 = i2 := by
      if h : i2.val < i0.val then
        refine ⟨⟨i2.val, by omega⟩, ?_⟩; apply Fin.ext; unfold fSkip; simp [h]
      else
        refine ⟨⟨i2.val - 1, by omega⟩, ?_⟩; apply Fin.ext; unfold fSkip
        have hne : i2.val ≠ i0.val := fun heq => hi20 (Fin.ext heq)
        have hnot : ¬ (i2.val - 1 < i0.val) := by omega
        simp [hnot]; omega
    obtain ⟨k2, hk2_eq⟩ := hex_i2A
    have hk2_ne : k2 ≠ j1 := fun heq => hi21 (by rw [← hk2_eq, heq, hj1_eq])
    if h : k2.val < j1.val then
      refine ⟨⟨k2.val, by omega⟩, ?_⟩
      have hsk : fSkip 13 j1 ⟨k2.val, by omega⟩ = k2 := by apply Fin.ext; unfold fSkip; simp [h]
      rw [hsk, hk2_eq]
    else
      refine ⟨⟨k2.val - 1, by omega⟩, ?_⟩
      have hsk : fSkip 13 j1 ⟨k2.val - 1, by omega⟩ = k2 := by
        apply Fin.ext; unfold fSkip
        have hne : k2.val ≠ j1.val := fun heq => hk2_ne (Fin.ext heq)
        have hnot : ¬ (k2.val - 1 < j1.val) := by omega
        simp [hnot]; omega
      rw [hsk, hk2_eq]
  obtain ⟨j2, hj2_eq⟩ := hex_i2B
  let g5 : Fin 12 → Nat := fun j => gB (fSkip 12 j2 j)
  have hg5 : IsMonoNat 12 false g5 := drop_vertex hgB j2
  refine noCliqueM10_blue_false (baseNoK12 (baseOffset ci + idx) hwsp.1) hg5 ?_
  intro j
  let orig : Fin 15 := fSkip 14 i0 (fSkip 13 j1 (fSkip 12 j2 j))
  have ho0 : orig ≠ i0 := fSkip_ne 14 i0 _
  have ho1 : orig ≠ i1 := by rw [← hj1_eq]; intro heq; exact fSkip_ne 13 j1 _ (fSkip_inj 14 i0 heq)
  have ho2 : orig ≠ i2 := by rw [← hj2_eq]; intro heq; exact fSkip_ne 12 j2 _ (fSkip_inj 13 j1 (fSkip_inj 14 i0 heq))
  have hv_eq : g5 j = g4 orig := rfl
  rw [hv_eq]
  have hv_ne0 : g4 orig ≠ 0 := by
    rcases hg4_pair with ⟨h0, _⟩ | ⟨_, h1⟩
    · rw [← h0]; exact hg4.2.1 orig i0 ho0
    · rw [← h1]; exact hg4.2.1 orig i1 ho1
  have hv_neR : g4 orig ≠ b0Rep ci := by
    rcases hg4_pair with ⟨_, h1⟩ | ⟨h0, _⟩
    · rw [← h1]; exact hg4.2.1 orig i1 ho1
    · rw [← h0]; exact hg4.2.1 orig i0 ho0
  have hv_neW : g4 orig ≠ wRep ci idx := by rw [← hg4_i2]; exact hg4.2.1 orig i2 ho2
  have hadj0 : adj610Nat 0 (g4 orig) = false := by
    rcases hg4_pair with ⟨h0, _⟩ | ⟨_, h1⟩
    · rw [← h0]; exact hg4.2.2 i0 orig ho0.symm
    · rw [← h1]; exact hg4.2.2 i1 orig ho1.symm
  have hadjR : adj610Nat (b0Rep ci) (g4 orig) = false := by
    rcases hg4_pair with ⟨_, h1⟩ | ⟨h0, _⟩
    · rw [← h1]; exact hg4.2.2 i1 orig ho1.symm
    · rw [← h0]; exact hg4.2.2 i0 orig ho0.symm
  have hadjW : adj610Nat (wRep ci idx) (g4 orig) = false := by
    rw [← hg4_i2]; exact hg4.2.2 i2 orig ho2.symm
  have hidx_bounds : idx < 14 ∧ (ci = 0 → idx < 14) ∧
      (ci = 1 → idx < 5) ∧ (ci = 2 → idx < 1) := by
    have hlt_ci : ci = 0 ∨ ci = 1 ∨ ci = 2 := by omega
    rcases hlt_ci with hci | hci | hci
    · have h14 : idx < 14 := by
        have hcheck : ∀ w : Fin 121, w.val ≠ 0 → w.val ≠ b0Rep 0 →
            adj610Nat 0 w.val = false → adj610Nat (b0Rep 0) w.val = false →
            b0Cid w.val ≥ 0 → b0Cid (fqSub w.val (b0Rep 0)) ≥ 0 → wOid 0 w.val < 14 := by decide
        have hr := hcheck ⟨g3 i2, hi2_b0⟩ (by rw [← hg3_i0]; exact hg3.2.1 i2 i0 hi20)
          (by rw [← hci, ← hg3_i1]; exact hg3.2.1 i2 i1 hi21)
          (by rw [← hg3_i0]; exact hg3.2.2 i0 i2 hi20.symm)
          (by rw [← hci, ← hg3_i1]; exact hg3.2.2 i1 i2 hi21.symm)
          (by have := (hg3_cid i2 hi2_b0 hi20 hi21).1; omega)
          (by have := (hg3_cid i2 hi2_b0 hi20 hi21).2; rw [hci] at this; exact this)
        change wOid ci (g3 i2) < 14; rw [hci]; exact hr
      exact ⟨by omega, fun _ => h14, fun h => by omega, fun h => by omega⟩
    · have h5 : idx < 5 := by
        have hcheck : ∀ w : Fin 121, w.val ≠ 0 → w.val ≠ b0Rep 1 →
            adj610Nat 0 w.val = false → adj610Nat (b0Rep 1) w.val = false →
            b0Cid w.val ≥ 1 → b0Cid (fqSub w.val (b0Rep 1)) ≥ 1 → wOid 1 w.val < 5 := by decide
        have hr := hcheck ⟨g3 i2, hi2_b0⟩ (by rw [← hg3_i0]; exact hg3.2.1 i2 i0 hi20)
          (by rw [← hci, ← hg3_i1]; exact hg3.2.1 i2 i1 hi21)
          (by rw [← hg3_i0]; exact hg3.2.2 i0 i2 hi20.symm)
          (by rw [← hci, ← hg3_i1]; exact hg3.2.2 i1 i2 hi21.symm)
          (by have := (hg3_cid i2 hi2_b0 hi20 hi21).1; rw [hci] at this; exact this)
          (by have := (hg3_cid i2 hi2_b0 hi20 hi21).2; rw [hci] at this; exact this)
        change wOid ci (g3 i2) < 5; rw [hci]; exact hr
      exact ⟨by omega, fun h => by omega, fun _ => h5, fun h => by omega⟩
    · have h1 : idx < 1 := by
        have hcheck : ∀ w : Fin 121, w.val ≠ 0 → w.val ≠ b0Rep 2 →
            adj610Nat 0 w.val = false → adj610Nat (b0Rep 2) w.val = false →
            b0Cid w.val ≥ 2 → b0Cid (fqSub w.val (b0Rep 2)) ≥ 2 → wOid 2 w.val < 1 := by decide
        have hr := hcheck ⟨g3 i2, hi2_b0⟩ (by rw [← hg3_i0]; exact hg3.2.1 i2 i0 hi20)
          (by rw [← hci, ← hg3_i1]; exact hg3.2.1 i2 i1 hi21)
          (by rw [← hg3_i0]; exact hg3.2.2 i0 i2 hi20.symm)
          (by rw [← hci, ← hg3_i1]; exact hg3.2.2 i1 i2 hi21.symm)
          (by have := (hg3_cid i2 hi2_b0 hi20 hi21).1; rw [hci] at this; exact this)
          (by have := (hg3_cid i2 hi2_b0 hi20 hi21).2; rw [hci] at this; exact this)
        change wOid ci (g3 i2) < 1; rw [hci]; exact hr
      exact ⟨by omega, fun h => by omega, fun h => by omega, fun _ => h1⟩
  refine base_mask_bridge ⟨ci, hci_lt3⟩ ⟨idx, hidx_bounds.1⟩ ⟨g4 orig, hg4_base orig⟩
    hwsp.1 hidx_bounds.2.1 hidx_bounds.2.2.1 hidx_bounds.2.2.2
    hv_ne0 hv_neR hv_neW hadj0 hadjR hadjW ?_
  intro hb0_4
  obtain ⟨_, hdv4⟩ := sym4_base_block (b0Rep ci) code (g3 orig) (hg3_base orig)
  have hb0_3 : g3 orig < 121 := by dsimp only [g4] at hb0_4; omega
  have hcid3 := hg3_cid orig hb0_3 ho0 ho1
  have hoid_pres : wOid ci (g4 orig) = wOid ci (g3 orig) := by
    have hsp_o := w_orbit_specs ⟨ci, hci_lt3⟩ ⟨g3 orig, hb0_3⟩
      (by rw [← hg3_i0]; exact hg3.2.1 orig i0 ho0)
      (by rw [← hg3_i1]; exact hg3.2.1 orig i1 ho1)
      (by rw [← hg3_i0]; exact hg3.2.2 i0 orig ho0.symm)
      (by rw [← hg3_i1]; exact hg3.2.2 i1 orig ho1.symm)
      hcid3.1 hcid3.2
    exact hsp_o.2.2.2.2 ⟨code, hwsp.2.1⟩
  have hcid_pres : b0Cid (g4 orig) ≥ ci ∧ b0Cid (fqSub (g4 orig) (b0Rep ci)) ≥ ci := by
    have hcheck : ∀ (c0 : Fin 3) (cd : Fin 4) (x : Fin 121),
        b0Cid x.val ≥ c0.val → b0Cid (fqSub x.val (b0Rep c0.val)) ≥ c0.val →
        b0Cid (sym4 (b0Rep c0.val) cd.val x.val) ≥ c0.val ∧
        b0Cid (fqSub (sym4 (b0Rep c0.val) cd.val x.val) (b0Rep c0.val)) ≥ c0.val := by decide
    exact hcheck ⟨ci, hci_lt3⟩ ⟨code, hwsp.2.1⟩ ⟨g3 orig, hb0_3⟩ hcid3.1 hcid3.2
  have hoid_ge : wOid ci (g4 orig) ≥ idx := by
    rw [hoid_pres]
    have hle := hi2_min orig
    have hk1 : wKey i2 = idx := by dsimp only [wKey]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hi20, hi21, hi2_b0⟩)
    have hk2 : wKey orig = wOid ci (g3 orig) := by dsimp only [wKey]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨ho0, ho1, hb0_3⟩)
    omega
  exact ⟨hcid_pres.1, hcid_pres.2, hoid_ge⟩

theorem no_blue_k15 : ¬ HasMonoClique 610 15 adj610 false := by
  intro hclq
  obtain ⟨g0, hg0⟩ := of_hasMonoClique hclq
  by_cases hex1 : ∃ a1 : Fin 15, 605 ≤ g0 a1
  · obtain ⟨a1, ha1⟩ := hex1
    by_cases hex2 : ∃ a2 : Fin 15, a2 ≠ a1 ∧ 605 ≤ g0 a2
    · obtain ⟨a2, ha2_ne, ha2⟩ := hex2
      -- Check if a 3rd apex exists (impossible since C_5 has no blue K_3!)
      by_cases hex3 : ∃ a3 : Fin 15, a3 ≠ a1 ∧ a3 ≠ a2 ∧ 605 ≤ g0 a3
      · obtain ⟨a3, ha31, ha32, ha3⟩ := hex3
        have h1 : g0 a1 = 605 + (g0 a1 - 605) := by omega
        have h2 : g0 a2 = 605 + (g0 a2 - 605) := by omega
        have h3 : g0 a3 = 605 + (g0 a3 - 605) := by omega
        refine apex_no_blue_k3
          ⟨g0 a1 - 605, by have := hg0.1 a1; omega⟩
          ⟨g0 a2 - 605, by have := hg0.1 a2; omega⟩
          ⟨g0 a3 - 605, by have := hg0.1 a3; omega⟩
          (fun heq => hg0.2.1 a1 a2 ha2_ne.symm (by have hv := congrArg Fin.val heq; dsimp only at hv; omega))
          (fun heq => hg0.2.1 a1 a3 ha31.symm (by have hv := congrArg Fin.val heq; dsimp only at hv; omega))
          (fun heq => hg0.2.1 a2 a3 ha32.symm (by have hv := congrArg Fin.val heq; dsimp only at hv; omega))
          ?_ ?_ ?_
        · rw [← h1, ← h2]; exact hg0.2.2 a1 a2 ha2_ne.symm
        · rw [← h1, ← h3]; exact hg0.2.2 a1 a3 ha31.symm
        · rw [← h2, ← h3]; exact hg0.2.2 a2 a3 ha32.symm
      · -- Exactly 2 apexes a1, a2: map them to {605, 606} via powR!
        have hdiff := apex_blue_pair_diff
          ⟨g0 a1 - 605, by have := hg0.1 a1; omega⟩
          ⟨g0 a2 - 605, by have := hg0.1 a2; omega⟩
          (fun heq => hg0.2.1 a1 a2 ha2_ne.symm (by have hv := congrArg Fin.val heq; dsimp only at hv; omega))
          (by
            have h1 : 605 + (g0 a1 - 605) = g0 a1 := by omega
            have h2 : 605 + (g0 a2 - 605) = g0 a2 := by omega
            rw [h1, h2]; exact hg0.2.2 a1 a2 ha2_ne.symm)
        have hpair_map : ∃ (p1 p2 : Fin 15), p1 ≠ p2 ∧ 605 ≤ g0 p1 ∧ 605 ≤ g0 p2 ∧
            (g0 p2 - 605 + 5 - (g0 p1 - 605)) % 5 = 1 ∧
            (∀ j : Fin 15, j ≠ p1 → j ≠ p2 → g0 j < 605) := by
          rcases hdiff with hd | hd
          · refine ⟨a1, a2, ha2_ne.symm, ha1, ha2, hd, fun j hj1 hj2 => ?_⟩
            exact Decidable.byContradiction fun hge => hex3 ⟨j, hj1, hj2, by omega⟩
          · refine ⟨a2, a1, ha2_ne, ha2, ha1, hd, fun j hj1 hj2 => ?_⟩
            exact Decidable.byContradiction fun hge => hex3 ⟨j, hj2, hj1, by omega⟩
        obtain ⟨p1, p2, hp12, hp1, hp2, hstep1, hrest_base⟩ := hpair_map
        let r := 5 - (g0 p1 - 605)
        let g1 : Fin 15 → Nat := fun i => powR r (g0 i)
        have hg1 : IsMonoNat 15 false g1 := lift_aut (powR r) (powR_lt r) (powR_inj r) (powR_aut r) hg0
        have hg1_p1 : g1 p1 = 605 := by
          have hp1_lt : g0 p1 < 610 := hg0.1 p1
          have heq : g0 p1 = 605 + (g0 p1 - 605) := by omega
          change powR r (g0 p1) = 605
          rw [heq, powR_apex r (g0 p1 - 605) (by omega)]
          have h0 : (g0 p1 - 605 + r) % 5 = 0 := by omega
          rw [h0]
        have hg1_p2 : g1 p2 = 606 := by
          have hp1_lt : g0 p1 < 610 := hg0.1 p1
          have hp2_lt : g0 p2 < 610 := hg0.1 p2
          have heq : g0 p2 = 605 + (g0 p2 - 605) := by omega
          change powR r (g0 p2) = 606
          rw [heq, powR_apex r (g0 p2 - 605) (by omega)]
          have h1 : (g0 p2 - 605 + r) % 5 = 1 := by omega
          rw [h1]
        -- Drop p1 and p2 -> 13 vertices in blocks 3..4
        let gA : Fin 14 → Nat := fun j => g1 (fSkip 14 p1 j)
        have hgA : IsMonoNat 14 false gA := drop_vertex hg1 p1
        have hex_p2 : ∃ j2 : Fin 14, fSkip 14 p1 j2 = p2 := by
          if h : p2.val < p1.val then
            refine ⟨⟨p2.val, by omega⟩, ?_⟩; apply Fin.ext; unfold fSkip; simp [h]
          else
            refine ⟨⟨p2.val - 1, by omega⟩, ?_⟩; apply Fin.ext; unfold fSkip
            have hne : p2.val ≠ p1.val := fun heq => hp12 (Fin.ext heq.symm)
            have hnot : ¬ (p2.val - 1 < p1.val) := by omega
            simp [hnot]; omega
        obtain ⟨j2, hj2⟩ := hex_p2
        let gB : Fin 13 → Nat := fun j => gA (fSkip 13 j2 j)
        refine no_blue_k13_in_34 gB (drop_vertex hgA j2) ?_
        intro j
        let orig := fSkip 14 p1 (fSkip 13 j2 j)
        have ho1 : orig ≠ p1 := fSkip_ne 14 p1 _
        have ho2 : orig ≠ p2 := by rw [← hj2]; intro heq; exact fSkip_ne 13 j2 _ (fSkip_inj 14 p1 heq)
        have hb0 : g0 orig < 605 := hrest_base orig ho1 ho2
        have hb1 : g1 orig < 605 := (powR_base_block r (g0 orig) hb0).1
        have ha605 : adj610Nat 605 (g1 orig) = false := by rw [← hg1_p1]; exact hg1.2.2 p1 orig ho1.symm
        have ha606 : adj610Nat 606 (g1 orig) = false := by rw [← hg1_p2]; exact hg1.2.2 p2 orig ho2.symm
        exact ⟨apex605_606_blue_base ⟨g1 orig, hb1⟩ ha605 ha606, hb1⟩
    · -- Exactly 1 apex a1: map a1 -> 605 via powR!
      let r := 5 - (g0 a1 - 605)
      let g1 : Fin 15 → Nat := fun i => powR r (g0 i)
      have hg1 : IsMonoNat 15 false g1 := lift_aut (powR r) (powR_lt r) (powR_inj r) (powR_aut r) hg0
      have hg1_a1 : g1 a1 = 605 := by
        have ha1_lt : g0 a1 < 610 := hg0.1 a1
        have heq : g0 a1 = 605 + (g0 a1 - 605) := by omega
        change powR r (g0 a1) = 605
        rw [heq, powR_apex r (g0 a1 - 605) (by omega)]
        have h0 : (g0 a1 - 605 + r) % 5 = 0 := by omega
        rw [h0]
      let g2 : Fin 14 → Nat := fun i => g1 (fSkip 14 a1 i)
      refine no_blue_k14_in_234 g2 (drop_vertex hg1 a1) ?_
      intro j
      let orig := fSkip 14 a1 j
      have ho1 : orig ≠ a1 := fSkip_ne 14 a1 j
      have hb0 : g0 orig < 605 := Decidable.byContradiction fun hge => hex2 ⟨orig, ho1, by omega⟩
      have hb1 : g1 orig < 605 := (powR_base_block r (g0 orig) hb0).1
      have ha605 : adj610Nat 605 (g1 orig) = false := by rw [← hg1_a1]; exact hg1.2.2 a1 orig ho1.symm
      exact ⟨apex605_blue_base ⟨g1 orig, hb1⟩ ha605, hb1⟩
  · -- 0 apexes: pure base
    exact no_blue_k15_pure_base g0 hg0 (fun i => Decidable.byContradiction fun hge => hex1 ⟨i, by omega⟩)

/-! ### Main Theorem: `R(7, 15) >= 611` -/

theorem adj610_symm_irr : IsSymmIrr 610 adj610 :=
  ⟨fun u => adj610Nat_irr u.val, fun u v => adj610Nat_symm u.val v.val u.isLt v.isLt⟩

theorem R_7_15_ge_611 :
    IsSymmIrr 610 adj610 ∧
    ¬ HasMonoClique 610 7 adj610 true ∧
    ¬ HasMonoClique 610 15 adj610 false :=
  ⟨adj610_symm_irr, no_red_k7, no_blue_k15⟩

/-- **Main Theorem (`R(7, 15) >= 611`):** Classical two-color Ramsey lower bound. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 7 15 611 :=
  lowerBound_of_ramsey adj610 adj610_symm_irr no_red_k7 no_blue_k15

end LeapsInBounds.Proofs.Ramsey715
