/-!
# Ramsey68.Core — Pure-Kernel 3×45-Bit Zero-Certificate Clique Checker (`checkAuto3`)

Proves soundness of the zero-certificate greedy-coloring branch-and-bound checker `checkAuto3`
over 3×45-bit block-aligned masks (`M3`, where every 45-bit word is an unboxed scalar in Lean 4),
together with constructive minimum-vertex reduction (`noCliqueM3_full`) and range checking
(`checkRange_sound`). Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace LeapsInBounds.Proofs.Ramsey68

set_option exponentiation.threshold 1024

/-! ### Finite-Index Skip Helper -/

def fSkip (m : Nat) (pivot : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if h : i.val < pivot.val then ⟨i.val, Nat.lt_trans h pivot.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem fSkip_ne (m : Nat) (pivot : Fin (m + 1)) (i : Fin m) : fSkip m pivot i ≠ pivot := by
  unfold fSkip; split
  · intro heq; have hv : i.val = pivot.val := congrArg Fin.val heq; omega
  · intro heq; have hv : i.val + 1 = pivot.val := congrArg Fin.val heq; omega

theorem fSkip_inj (m : Nat) (pivot : Fin (m + 1)) {i j : Fin m}
    (h : fSkip m pivot i = fSkip m pivot j) : i = j := by
  unfold fSkip at h; split at h <;> split at h
  · exact Fin.ext (Fin.mk.inj h)
  · have hv : i.val = j.val + 1 := congrArg Fin.val h; omega
  · have hv : i.val + 1 = j.val := congrArg Fin.val h; omega
  · have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)

/-! ### Bitwise Helper Lemmas -/

theorem testBit_one_shl (k v : Nat) : (Nat.shiftLeft 1 k).testBit v = decide (v = k) := by
  change (1 <<< k).testBit v = decide (v = k)
  rw [Nat.testBit_shiftLeft]
  by_cases h : v ≥ k
  · by_cases hvk : v = k
    · subst hvk; simp
    · have hne : v - k ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp only [h, decide_true, Bool.true_and, hvk, decide_false, hm]
      simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow]
      have hle : 1 / 2 ^ m ≤ 1 := Nat.div_le_self 1 (2 ^ m)
      have hdiv : (1 / 2 ^ m) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
  · have hne : v ≠ k := by omega
    simp [h, hne]

theorem testBit_clearBit (mask v x : Nat) (hv : mask.testBit v = true) :
    (mask ^^^ Nat.shiftLeft 1 v).testBit x = (mask.testBit x && decide (x ≠ v)) := by
  rw [Nat.testBit_xor, testBit_one_shl]
  by_cases hxv : x = v
  · subst hxv; simp [hv]
  · simp [hxv]

theorem clearBit_lt_two_pow (n mask v : Nat) (hm : mask < 2 ^ n) (hv : mask.testBit v = true) :
    mask ^^^ Nat.shiftLeft 1 v < 2 ^ n := by
  have hvlt : v < n := by
    exact Decidable.byContradiction fun hge => by
      have h1 : 2 ^ n ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : mask < 2 ^ v := Nat.lt_of_lt_of_le hm h1
      rw [Nat.testBit_lt_two_pow hlt] at hv
      cases hv
  have hsh : Nat.shiftLeft 1 v < 2 ^ n := by
    change 1 <<< v < 2 ^ n
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by omega) hvlt
  exact Nat.xor_lt_two_pow hm hsh

/-! ### 3×45-Bit Block-Aligned Bitmasks (`M3`) -/

/-- Three 45-bit words representing a 135-bit vertex subset (`v = 45*blk + b`). -/
structure M3 where
  b0 : Nat
  b1 : Nat
  b2 : Nat

def mask45 : Nat := 0x1fffffffffff
def full135 : Nat := 0x7fffffffffffffffffffffffffffffffff
def full3 : M3 := ⟨mask45, mask45, mask45⟩

theorem mask45_eq : mask45 = 2 ^ 45 - 1 := by rfl
theorem mask45_lt : mask45 < 2 ^ 45 := by decide

theorem mask45_testBit (k : Nat) : mask45.testBit k = decide (k < 45) := by
  rw [mask45_eq]; exact Nat.testBit_two_pow_sub_one 45 k

theorem full135_eq : full135 = 2 ^ 135 - 1 := by rfl

theorem full135_testBit (k : Nat) : full135.testBit k = decide (k < 135) := by
  rw [full135_eq]; exact Nat.testBit_two_pow_sub_one 135 k

@[inline] def forceN {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn n (f 0) (fun n' => f (Nat.succ n'))

theorem forceN_eq {α : Type} (n : Nat) (f : Nat → α) : forceN n f = f n := by
  cases n <;> rfl

def M3.ofNat (n : Nat) : M3 :=
  ⟨Nat.land n mask45,
   Nat.land (Nat.shiftRight n 45) mask45,
   Nat.land (Nat.shiftRight n 90) mask45⟩

def M3.toNat (m : M3) : Nat :=
  m.b0 ||| (m.b1 <<< 45) ||| (m.b2 <<< 90)

def M3.testBit (m : M3) (v : Nat) : Bool :=
  match v / 45 with
  | 0 => m.b0.testBit (v % 45)
  | 1 => m.b1.testBit (v % 45)
  | 2 => m.b2.testBit (v % 45)
  | _ => false

def M3.bounded (m : M3) : Prop :=
  m.b0 < 2 ^ 45 ∧ m.b1 < 2 ^ 45 ∧ m.b2 < 2 ^ 45

def M3.land (a b : M3) : M3 :=
  ⟨Nat.land a.b0 b.b0, Nat.land a.b1 b.b1, Nat.land a.b2 b.b2⟩

def M3.isZero (a : M3) : Bool :=
  M3.casesOn a fun b0 b1 b2 =>
    Nat.casesOn b2
      (Nat.casesOn b1 (Nat.casesOn b0 true fun _ => false) fun _ => false)
      fun _ => false

def M3.force {α : Type} (m : M3) (f : M3 → α) : α :=
  M3.casesOn m fun b0 b1 b2 =>
    forceN b0 fun v0 => forceN b1 fun v1 => forceN b2 fun v2 =>
      f ⟨v0, v1, v2⟩

theorem M3.force_eq {α : Type} (m : M3) (f : M3 → α) : M3.force m f = f m := by
  cases m with
  | mk b0 b1 b2 => simp only [M3.force, forceN_eq]

theorem M3.ofNat_bounded (n : Nat) : (M3.ofNat n).bounded := by
  refine ⟨?_, ?_, ?_⟩ <;> exact Nat.lt_of_le_of_lt Nat.and_le_right mask45_lt

theorem M3.ofNat_testBit (n v : Nat) :
    (M3.ofNat n).testBit v = if v < 135 then n.testBit v else false := by
  unfold M3.testBit M3.ofNat
  have hmlt : v % 45 < 45 := Nat.mod_lt v (by omega)
  if h0 : v / 45 = 0 then
    have hv : v < 135 := by omega
    have hv45 : v < 45 := by omega
    have hveq : v % 45 = v := by omega
    rw [h0]; simp only [hv, ite_true]
    change (n &&& mask45).testBit (v % 45) = n.testBit v
    rw [Nat.testBit_and, mask45_testBit, hveq]; simp [hv45]
  else if h1 : v / 45 = 1 then
    have hv : v < 135 := by omega
    rw [h1]; simp only [hv, ite_true]
    change ((n >>> 45) &&& mask45).testBit (v % 45) = n.testBit v
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mask45_testBit]
    simp [hmlt, show 45 + v % 45 = v by omega]
  else if h2 : v / 45 = 2 then
    have hv : v < 135 := by omega
    rw [h2]; simp only [hv, ite_true]
    change ((n >>> 90) &&& mask45).testBit (v % 45) = n.testBit v
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mask45_testBit]
    simp [hmlt, show 90 + v % 45 = v by omega]
  else
    have hv : ¬ (v < 135) := by omega
    simp only [hv, ite_false]

theorem M3.testBit_lt135 (m : M3) (v : Nat) (h : m.testBit v = true) : v < 135 := by
  unfold M3.testBit at h
  split at h <;> first | omega | cases h

theorem M3.land_testBit (a b : M3) (v : Nat) :
    (M3.land a b).testBit v = (a.testBit v && b.testBit v) := by
  unfold M3.testBit M3.land
  split <;> first | exact Nat.testBit_and _ _ _ | rfl

theorem M3.land_bounded_left (a b : M3) (ha : a.bounded) : (M3.land a b).bounded := by
  rcases ha with ⟨h0, h1, h2⟩
  exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left h0,
         Nat.lt_of_le_of_lt Nat.and_le_left h1,
         Nat.lt_of_le_of_lt Nat.and_le_left h2⟩

theorem M3.isZero_iff (m : M3) :
    m.isZero = true ↔ (m.b0 = 0 ∧ m.b1 = 0 ∧ m.b2 = 0) := by
  cases m with
  | mk b0 b1 b2 =>
    unfold M3.isZero
    cases b2 <;> cases b1 <;> cases b0 <;>
      first
      | exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
      | exact ⟨fun h => (by cases h), fun ⟨h0, h1, h2⟩ => by dsimp only at h0 h1 h2; omega⟩

theorem M3.isZero_testBit (m : M3) (h : m.isZero = true) (v : Nat) : m.testBit v = false := by
  rcases (M3.isZero_iff m).mp h with ⟨h0, h1, h2⟩
  unfold M3.testBit
  split <;> simp [h0, h1, h2, Nat.zero_testBit]

theorem full3_testBit (v : Nat) : full3.testBit v = decide (v < 135) := by
  unfold full3 M3.testBit
  have hmlt : v % 45 < 45 := Nat.mod_lt v (by omega)
  if h0 : v / 45 = 0 then rw [h0, mask45_testBit]; simp [hmlt, show v < 135 by omega]
  else if h1 : v / 45 = 1 then rw [h1, mask45_testBit]; simp [hmlt, show v < 135 by omega]
  else if h2 : v / 45 = 2 then rw [h2, mask45_testBit]; simp [hmlt, show v < 135 by omega]
  else
    have hge : ¬ (v < 135) := by omega
    simp only [hge, decide_false]

/-- Mask of all vertices `x` strictly greater than `v` (`v < x < 135`). -/
def gtMask3 (v : Nat) : M3 :=
  M3.ofNat (Nat.xor full135 (Nat.sub (Nat.shiftLeft 1 (Nat.add v 1)) 1))

theorem gtMask3_bounded (v : Nat) : (gtMask3 v).bounded := M3.ofNat_bounded _

theorem gtMask3_testBit (v x : Nat) :
    (gtMask3 v).testBit x = decide (v < x ∧ x < 135) := by
  unfold gtMask3
  rw [M3.ofNat_testBit]
  if hx : x < 135 then
    simp only [hx, ite_true, and_true]
    change (full135 ^^^ ((1 <<< (v + 1)) - 1)).testBit x = decide (v < x)
    rw [Nat.testBit_xor, full135_testBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    simp only [hx, decide_true, Bool.true_xor]
    by_cases hlt : v < x
    · have hnot : ¬ (x < v + 1) := by omega
      simp [hlt, hnot]
    · have hle : x < v + 1 := by omega
      simp [hlt, hle]
  else
    simp [hx]

/-- No `k`-clique exists inside `m : M3` with respect to block-indexed adjacency `adj3`. -/
def NoCliqueM3 (adj3 : Nat → Nat → M3) (k : Nat) (m : M3) : Prop :=
  ∀ f : Fin k → Nat,
    (∀ i : Fin k, m.testBit (f i) = true) →
    (∀ i j : Fin k, i ≠ j → f i ≠ f j) →
    (∀ i j : Fin k, i ≠ j → (adj3 (f i / 45) (f i % 45)).testBit (f j) = true) →
    False

/-! ### Fast 45-Bit `fl45` (Pure `Nat.casesOn`, Zero `HAdd`) -/

def fl1 (_ : Nat) : Nat := 0

def fl4 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 2)
    (Nat.casesOn (Nat.shiftRight m 1) 0 (fun _ => 1))
    (fun q => Nat.casesOn (Nat.shiftRight (Nat.succ q) 1) 2 (fun _ => 3))

def fl8 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 4) (fl4 m) (fun q => Nat.add 4 (fl4 (Nat.succ q)))

def fl12 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 8) (fl8 m) (fun q => Nat.add 8 (fl4 (Nat.succ q)))

def fl13 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 12) (fl12 m) (fun q => Nat.add 12 (fl1 (Nat.succ q)))

def fl16 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 8) (fl8 m) (fun q => Nat.add 8 (fl8 (Nat.succ q)))

def fl32 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 16) (fl16 m) (fun q => Nat.add 16 (fl16 (Nat.succ q)))

def fl45 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 32) (fl32 m) (fun q => Nat.add 32 (fl13 (Nat.succ q)))

private theorem fl4_spec : ∀ m : Fin 16, 0 < m.val → m.val.testBit (fl4 m.val) = true ∧ fl4 m.val < 4 := by
  decide

private theorem fl_step (w1 w2 : Nat) (f1 f2 : Nat → Nat)
    (hf1 : ∀ x, 0 < x → x < 2 ^ w1 → x.testBit (f1 x) = true ∧ f1 x < w1)
    (hf2 : ∀ x, 0 < x → x < 2 ^ w2 → x.testBit (f2 x) = true ∧ f2 x < w2)
    (m : Nat) (hm0 : 0 < m) (hm : m < 2 ^ (w1 + w2)) :
    let r := Nat.casesOn (Nat.shiftRight m w1) (f1 m) (fun q => Nat.add w1 (f2 (Nat.succ q)))
    m.testBit r = true ∧ r < w1 + w2 := by
  dsimp only
  have hdiv : Nat.shiftRight m w1 = m / 2 ^ w1 := Nat.shiftRight_eq_div_pow m w1
  cases hq : Nat.shiftRight m w1 with
  | zero =>
    have hlt : m < 2 ^ w1 := by
      have h0 : m / 2 ^ w1 = 0 := by rw [← hdiv, hq]
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos w1)).mp h0
    have ⟨htb, hfl⟩ := hf1 m hm0 hlt
    exact ⟨htb, Nat.lt_of_lt_of_le hfl (Nat.le_add_right w1 w2)⟩
  | succ q =>
    have hq_eq : q + 1 = m / 2 ^ w1 := by rw [← hdiv, hq]
    have hq_lt : q + 1 < 2 ^ w2 := by
      rw [hq_eq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w1)]
      rw [Nat.mul_comm, ← Nat.pow_add]
      exact hm
    have ⟨htb, hfl⟩ := hf2 (q + 1) (Nat.succ_pos q) hq_lt
    have hshift : (Nat.shiftRight m w1).testBit (f2 (q + 1)) = m.testBit (w1 + f2 (q + 1)) := by
      change (m >>> w1).testBit _ = _; rw [Nat.testBit_shiftRight]
    change m.testBit (w1 + f2 (q + 1)) = true ∧ w1 + f2 (q + 1) < w1 + w2
    rw [← hshift, hq]
    exact ⟨htb, Nat.add_lt_add_left hfl w1⟩

theorem fl45_spec (m : Nat) (hm0 : 0 < m) (hm : m < 2 ^ 45) :
    m.testBit (fl45 m) = true ∧ fl45 m < 45 := by
  have h1 : ∀ x, 0 < x → x < 2 ^ 1 → x.testBit (fl1 x) = true ∧ fl1 x < 1 := by
    intro x hx0 hx; have hx1 : x = 1 := by omega
    subst hx1; exact ⟨by decide, by decide⟩
  have h4 : ∀ x, 0 < x → x < 2 ^ 4 → x.testBit (fl4 x) = true ∧ fl4 x < 4 :=
    fun x hx0 hx => fl4_spec ⟨x, hx⟩ hx0
  have h8 : ∀ x, 0 < x → x < 2 ^ 8 → x.testBit (fl8 x) = true ∧ fl8 x < 8 :=
    fun x hx0 hx => fl_step 4 4 fl4 fl4 h4 h4 x hx0 hx
  have h12 : ∀ x, 0 < x → x < 2 ^ 12 → x.testBit (fl12 x) = true ∧ fl12 x < 12 :=
    fun x hx0 hx => fl_step 8 4 fl8 fl4 h8 h4 x hx0 hx
  have h13 : ∀ x, 0 < x → x < 2 ^ 13 → x.testBit (fl13 x) = true ∧ fl13 x < 13 :=
    fun x hx0 hx => fl_step 12 1 fl12 fl1 h12 h1 x hx0 hx
  have h16 : ∀ x, 0 < x → x < 2 ^ 16 → x.testBit (fl16 x) = true ∧ fl16 x < 16 :=
    fun x hx0 hx => fl_step 8 8 fl8 fl8 h8 h8 x hx0 hx
  have h32 : ∀ x, 0 < x → x < 2 ^ 32 → x.testBit (fl32 x) = true ∧ fl32 x < 32 :=
    fun x hx0 hx => fl_step 16 16 fl16 fl16 h16 h16 x hx0 hx
  exact fl_step 32 13 fl32 fl13 h32 h13 m hm0 hm

/-! ### Zero-Certificate Pure-Kernel Checker `checkAuto3` Over `M3` -/

/-- Peel one independent set out of `r` using block-indexed non-adjacency `nonAdj`. -/
def peel3 (nonAdj : Nat → Nat → M3) : Nat → M3 → M3 → M3
  | 0, _, r => r
  | fuel + 1, a, r =>
    M3.casesOn a fun a0 a1 a2 =>
    M3.casesOn r fun r0 r1 r2 =>
      Nat.casesOn a2
        (Nat.casesOn a1
          (Nat.casesOn a0 ⟨r0, r1, r2⟩ fun w' =>
            forceN (fl45 (Nat.succ w')) fun b =>
              M3.casesOn (nonAdj 0 b) fun n0 _ _ =>
                peel3 nonAdj fuel ⟨Nat.land (Nat.succ w') n0, 0, 0⟩
                  ⟨Nat.xor r0 (Nat.shiftLeft 1 b), r1, r2⟩)
          fun w' =>
            forceN (fl45 (Nat.succ w')) fun b =>
              M3.casesOn (nonAdj 1 b) fun n0 n1 _ =>
                peel3 nonAdj fuel ⟨Nat.land a0 n0, Nat.land (Nat.succ w') n1, 0⟩
                  ⟨r0, Nat.xor r1 (Nat.shiftLeft 1 b), r2⟩)
        fun w' =>
          forceN (fl45 (Nat.succ w')) fun b =>
            M3.casesOn (nonAdj 2 b) fun n0 n1 n2 =>
              peel3 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land (Nat.succ w') n2⟩
                ⟨r0, r1, Nat.xor r2 (Nat.shiftLeft 1 b)⟩

/-- Peel up to `c` independent sets from `rem`. -/
def greedy3 (nonAdj : Nat → Nat → M3) : Nat → M3 → M3
  | 0, rem => rem
  | c + 1, rem =>
    M3.force (peel3 nonAdj 16 rem rem) fun r2 =>
      Bool.casesOn r2.isZero (greedy3 nonAdj c r2) ⟨0, 0, 0⟩

/-- Branch over every vertex remaining in `rem`, removing it from `m` and checking `sub` on its neighborhood. -/
def branchLoop3 (adj : Nat → Nat → M3) (sub : M3 → Bool) : Nat → M3 → M3 → Bool
  | 0, _, rem => rem.isZero
  | n + 1, m, rem =>
    M3.force m fun mf =>
    M3.force rem fun rf =>
    M3.casesOn rf fun g0 g1 g2 =>
    M3.casesOn mf fun m0 m1 m2 =>
      Nat.casesOn g2
        (Nat.casesOn g1
          (Nat.casesOn g0 true fun w' =>
            forceN (fl45 (Nat.succ w')) fun b =>
              let bit := Nat.shiftLeft 1 b
              let m' : M3 := ⟨Nat.xor m0 bit, m1, m2⟩
              Bool.casesOn (sub (M3.land m' (adj 0 b))) false
                (branchLoop3 adj sub n m' ⟨Nat.xor (Nat.succ w') bit, 0, 0⟩))
          fun w' =>
            forceN (fl45 (Nat.succ w')) fun b =>
              let bit := Nat.shiftLeft 1 b
              let m' : M3 := ⟨m0, Nat.xor m1 bit, m2⟩
              Bool.casesOn (sub (M3.land m' (adj 1 b))) false
                (branchLoop3 adj sub n m' ⟨g0, Nat.xor (Nat.succ w') bit, 0⟩))
        fun w' =>
          forceN (fl45 (Nat.succ w')) fun b =>
            let bit := Nat.shiftLeft 1 b
            let m' : M3 := ⟨m0, m1, Nat.xor m2 bit⟩
            Bool.casesOn (sub (M3.land m' (adj 2 b))) false
              (branchLoop3 adj sub n m' ⟨g0, g1, Nat.xor (Nat.succ w') bit⟩)

/-- Zero-certificate pure-kernel Tomita color-class checker proving `NoCliqueM3 adj3 k m`. -/
def checkAuto3 (adj nonAdj : Nat → Nat → M3) : Nat → M3 → Bool
  | 0, _ => false
  | 1, m => m.isZero
  | k'' + 2, m =>
    M3.force m fun mf =>
      Bool.casesOn mf.isZero
        (branchLoop3 adj (checkAuto3 adj nonAdj (Nat.succ k'')) 135 mf
          (greedy3 nonAdj (Nat.succ k'') mf))
        true

/-! ### Soundness Proofs for `peel3`, `greedy3`, and `checkAuto3` -/

private def M3.clearAt (m : M3) (blk b : Nat) : M3 :=
  match blk with
  | 0 => ⟨Nat.xor m.b0 (Nat.shiftLeft 1 b), m.b1, m.b2⟩
  | 1 => ⟨m.b0, Nat.xor m.b1 (Nat.shiftLeft 1 b), m.b2⟩
  | _ => ⟨m.b0, m.b1, Nat.xor m.b2 (Nat.shiftLeft 1 b)⟩

private theorem M3.clearAt_bounded (m : M3) (blk b : Nat) (hm : m.bounded)
    (hblk : blk < 3) (hv : m.testBit (45 * blk + b) = true) (hb : b < 45) :
    (m.clearAt blk b).bounded := by
  rcases hm with ⟨h0, h1, h2⟩
  unfold M3.testBit at hv
  have hd : (45 * blk + b) / 45 = blk := by omega
  have hr : (45 * blk + b) % 45 = b := by omega
  rw [hd, hr] at hv
  match blk with
  | 0 => exact ⟨clearBit_lt_two_pow 45 _ _ h0 hv, h1, h2⟩
  | 1 => exact ⟨h0, clearBit_lt_two_pow 45 _ _ h1 hv, h2⟩
  | 2 => exact ⟨h0, h1, clearBit_lt_two_pow 45 _ _ h2 hv⟩
  | _ + 3 => omega

private theorem M3.clearAt_testBit (m : M3) (blk b x : Nat)
    (hblk : blk < 3) (hb : b < 45) (hv : m.testBit (45 * blk + b) = true) :
    (m.clearAt blk b).testBit x = (m.testBit x && decide (x ≠ 45 * blk + b)) := by
  unfold M3.testBit at hv ⊢
  have hd : (45 * blk + b) / 45 = blk := by omega
  have hr : (45 * blk + b) % 45 = b := by omega
  rw [hd, hr] at hv
  if hxblk : x / 45 = blk then
    have hiff : x ≠ 45 * blk + b ↔ x % 45 ≠ b := by omega
    have hdec : decide (x ≠ 45 * blk + b) = decide (x % 45 ≠ b) := by
      by_cases h : x % 45 ≠ b
      · simp [h, hiff.mpr h]
      · simp [h, show ¬ (x ≠ 45 * blk + b) from fun hc => h (hiff.mp hc)]
    rw [hxblk, hdec]
    match blk with
    | 0 => exact testBit_clearBit m.b0 b (x % 45) hv
    | 1 => exact testBit_clearBit m.b1 b (x % 45) hv
    | 2 => exact testBit_clearBit m.b2 b (x % 45) hv
    | _ + 3 => omega
  else
    have hne : x ≠ 45 * blk + b := by omega
    rw [decide_eq_true hne, Bool.and_true]
    match blk with
    | 0 => unfold M3.clearAt; split <;> first | rfl | omega
    | 1 => unfold M3.clearAt; split <;> first | rfl | omega
    | 2 => unfold M3.clearAt; split <;> first | rfl | omega
    | _ + 3 => omega

private theorem peel3_step_spec (adj3 nonAdj3 : Nat → Nat → M3)
    (hnon : ∀ a b w, a < 3 → b < 45 → (nonAdj3 a b).testBit w = true →
      45 * a + b ≠ w ∧ (adj3 a b).testBit w = false)
    (hsym : ∀ u w, u < 135 → w < 135 →
      (adj3 (u / 45) (u % 45)).testBit w = (adj3 (w / 45) (w % 45)).testBit u)
    (fuel : Nat) (a r : M3) (blk b : Nat)
    (ha_bd : a.bounded) (hr_bd : r.bounded)
    (hsub : ∀ x, a.testBit x = true → r.testBit x = true)
    (hblk : blk < 3) (hb : b < 45) (hv_av : a.testBit (45 * blk + b) = true)
    (ih : ∀ a' r', a'.bounded → r'.bounded → (∀ x, a'.testBit x = true → r'.testBit x = true) →
      let r2 := peel3 nonAdj3 fuel a' r'
      r2.bounded ∧
      (∀ x, r2.testBit x = true → r'.testBit x = true) ∧
      (∀ x, r'.testBit x = true → r2.testBit x = false → a'.testBit x = true) ∧
      (∀ u w, u ≠ w → r'.testBit u = true → r2.testBit u = false →
        r'.testBit w = true → r2.testBit w = false → (adj3 (u / 45) (u % 45)).testBit w = false)) :
    let a1 := M3.land a (nonAdj3 blk b)
    let r1 := r.clearAt blk b
    let res := peel3 nonAdj3 fuel a1 r1
    res.bounded ∧
    (∀ x, res.testBit x = true → r.testBit x = true) ∧
    (∀ x, r.testBit x = true → res.testBit x = false → a.testBit x = true) ∧
    (∀ u w, u ≠ w → r.testBit u = true → res.testBit u = false →
      r.testBit w = true → res.testBit w = false → (adj3 (u / 45) (u % 45)).testBit w = false) := by
  intro a1 r1 res
  let v := 45 * blk + b
  have hv_r : r.testBit v = true := hsub v hv_av
  have hr1_bd : r1.bounded := M3.clearAt_bounded r blk b hr_bd hblk hv_r hb
  have ha1_bd : a1.bounded := M3.land_bounded_left a (nonAdj3 blk b) ha_bd
  have hr1_tb : ∀ x, r1.testBit x = (r.testBit x && decide (x ≠ v)) :=
    fun x => M3.clearAt_testBit r blk b x hblk hb hv_r
  have ha1_sub : ∀ x, a1.testBit x = true → r1.testBit x = true := by
    intro x hx
    rw [M3.land_testBit, Bool.and_eq_true] at hx
    rw [hr1_tb, Bool.and_eq_true]
    exact ⟨hsub x hx.1, decide_eq_true (hnon blk b x hblk hb hx.2).1.symm⟩
  obtain ⟨hbd', hsub', hin', hind'⟩ := ih a1 r1 ha1_bd hr1_bd ha1_sub
  refine ⟨hbd', ?_, ?_, ?_⟩
  · intro x hx
    have h1 := hsub' x hx; rw [hr1_tb] at h1
    exact (Bool.and_eq_true _ _ |>.mp h1).1
  · intro x hrx hnx
    by_cases hxv : x = v
    · subst hxv; exact hv_av
    · have hr1x : r1.testBit x = true := by rw [hr1_tb]; simp [hrx, hxv]
      have ha1x := hin' x hr1x hnx
      rw [M3.land_testBit, Bool.and_eq_true] at ha1x
      exact ha1x.1
  · intro u w huw hru hnu hrw hnw
    have hvd : v / 45 = blk := by omega
    have hvr : v % 45 = b := by omega
    by_cases huv : u = v
    · subst huv
      have hr1w : r1.testBit w = true := by rw [hr1_tb]; simp [hrw, Ne.symm huw]
      have ha1w := hin' w hr1w hnw
      rw [M3.land_testBit, Bool.and_eq_true] at ha1w
      rw [hvd, hvr]
      exact (hnon blk b w hblk hb ha1w.2).2
    · by_cases hwv : w = v
      · subst hwv
        have hr1u : r1.testBit u = true := by rw [hr1_tb]; simp [hru, huv]
        have ha1u := hin' u hr1u hnu
        rw [M3.land_testBit, Bool.and_eq_true] at ha1u
        rw [hsym u v (M3.testBit_lt135 r u hru) (by omega), hvd, hvr]
        exact (hnon blk b u hblk hb ha1u.2).2
      · have hr1u : r1.testBit u = true := by rw [hr1_tb]; simp [hru, huv]
        have hr1w : r1.testBit w = true := by rw [hr1_tb]; simp [hrw, hwv]
        exact hind' u w huw hr1u hnu hr1w hnw

theorem peel3_sound (adj3 nonAdj3 : Nat → Nat → M3)
    (hnon : ∀ a b w, a < 3 → b < 45 → (nonAdj3 a b).testBit w = true →
      45 * a + b ≠ w ∧ (adj3 a b).testBit w = false)
    (hsym : ∀ u w, u < 135 → w < 135 →
      (adj3 (u / 45) (u % 45)).testBit w = (adj3 (w / 45) (w % 45)).testBit u) :
    ∀ (fuel : Nat) (a r : M3),
      a.bounded → r.bounded →
      (∀ x, a.testBit x = true → r.testBit x = true) →
      let r' := peel3 nonAdj3 fuel a r
      r'.bounded ∧
      (∀ x, r'.testBit x = true → r.testBit x = true) ∧
      (∀ x, r.testBit x = true → r'.testBit x = false → a.testBit x = true) ∧
      (∀ u w, u ≠ w → r.testBit u = true → r'.testBit u = false →
        r.testBit w = true → r'.testBit w = false → (adj3 (u / 45) (u % 45)).testBit w = false)
  | 0, _, r, _, hr_bd, _ =>
    ⟨hr_bd, fun _ hx => hx, fun _ h1 h2 => (by simp only [peel3] at h2; rw [h1] at h2; cases h2),
      fun _ _ _ h1 h2 _ _ => (by simp only [peel3] at h2; rw [h1] at h2; cases h2)⟩
  | fuel + 1, ⟨a0, a1, a2⟩, ⟨r0, r1, r2⟩, ha_bd, hr_bd, hsub => by
    have ih := peel3_sound adj3 nonAdj3 hnon hsym fuel
    rcases ha_bd with ⟨ha0, ha1, ha2⟩
    have ha_bd' : M3.bounded ⟨a0, a1, a2⟩ := ⟨ha0, ha1, ha2⟩
    cases a2 with
    | succ w' =>
      obtain ⟨htb, hblt⟩ := fl45_spec (w' + 1) (Nat.succ_pos w') ha2
      have hv : (M3.mk a0 a1 (w' + 1)).testBit (45 * 2 + fl45 (w' + 1)) = true := by
        unfold M3.testBit; rw [show (45 * 2 + fl45 (w' + 1)) / 45 = 2 by omega,
                               show (45 * 2 + fl45 (w' + 1)) % 45 = fl45 (w' + 1) by omega]; exact htb
      have hsp := peel3_step_spec adj3 nonAdj3 hnon hsym fuel _ _ 2 (fl45 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
      have hpe : peel3 nonAdj3 (fuel + 1) ⟨a0, a1, w' + 1⟩ ⟨r0, r1, r2⟩ =
          peel3 nonAdj3 fuel (M3.land ⟨a0, a1, w' + 1⟩ (nonAdj3 2 (fl45 (w' + 1))))
            (M3.clearAt ⟨r0, r1, r2⟩ 2 (fl45 (w' + 1))) := by
        simp only [peel3, forceN_eq, M3.land, M3.clearAt]
      rw [hpe]; exact hsp
    | zero => cases a1 with
      | succ w' =>
        obtain ⟨htb, hblt⟩ := fl45_spec (w' + 1) (Nat.succ_pos w') ha1
        have hv : (M3.mk a0 (w' + 1) 0).testBit (45 * 1 + fl45 (w' + 1)) = true := by
          unfold M3.testBit; rw [show (45 * 1 + fl45 (w' + 1)) / 45 = 1 by omega,
                                 show (45 * 1 + fl45 (w' + 1)) % 45 = fl45 (w' + 1) by omega]; exact htb
        have hsp := peel3_step_spec adj3 nonAdj3 hnon hsym fuel _ _ 1 (fl45 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
        have hpe : peel3 nonAdj3 (fuel + 1) ⟨a0, w' + 1, 0⟩ ⟨r0, r1, r2⟩ =
            peel3 nonAdj3 fuel (M3.land ⟨a0, w' + 1, 0⟩ (nonAdj3 1 (fl45 (w' + 1))))
              (M3.clearAt ⟨r0, r1, r2⟩ 1 (fl45 (w' + 1))) := by
          simp only [peel3, forceN_eq, M3.land, M3.clearAt, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
          rfl
        rw [hpe]; exact hsp
      | zero => cases a0 with
        | succ w' =>
          obtain ⟨htb, hblt⟩ := fl45_spec (w' + 1) (Nat.succ_pos w') ha0
          have hv : (M3.mk (w' + 1) 0 0).testBit (45 * 0 + fl45 (w' + 1)) = true := by
            unfold M3.testBit; rw [show (45 * 0 + fl45 (w' + 1)) / 45 = 0 by omega,
                                   show (45 * 0 + fl45 (w' + 1)) % 45 = fl45 (w' + 1) by omega]; exact htb
          have hsp := peel3_step_spec adj3 nonAdj3 hnon hsym fuel _ _ 0 (fl45 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
          have hpe : peel3 nonAdj3 (fuel + 1) ⟨w' + 1, 0, 0⟩ ⟨r0, r1, r2⟩ =
              peel3 nonAdj3 fuel (M3.land ⟨w' + 1, 0, 0⟩ (nonAdj3 0 (fl45 (w' + 1))))
                (M3.clearAt ⟨r0, r1, r2⟩ 0 (fl45 (w' + 1))) := by
            simp only [peel3, forceN_eq, M3.land, M3.clearAt, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
            rfl
          rw [hpe]; exact hsp
        | zero =>
          have hpeel : peel3 nonAdj3 (fuel + 1) ⟨0, 0, 0⟩ ⟨r0, r1, r2⟩ = ⟨r0, r1, r2⟩ := rfl
          rw [hpeel]
          exact ⟨hr_bd, fun _ hx => hx, fun _ h1 h2 => (by rw [h1] at h2; cases h2),
            fun _ _ _ h1 h2 _ _ => (by rw [h1] at h2; cases h2)⟩

theorem greedy3_props (adj3 nonAdj3 : Nat → Nat → M3)
    (hnon : ∀ a b w, a < 3 → b < 45 → (nonAdj3 a b).testBit w = true →
      45 * a + b ≠ w ∧ (adj3 a b).testBit w = false)
    (hsym : ∀ u w, u < 135 → w < 135 →
      (adj3 (u / 45) (u % 45)).testBit w = (adj3 (w / 45) (w % 45)).testBit u) :
    ∀ (c : Nat) (rem : M3), rem.bounded →
      (greedy3 nonAdj3 c rem).bounded ∧
      (∀ x, (greedy3 nonAdj3 c rem).testBit x = true → rem.testBit x = true) ∧
      (∀ f : Fin (c + 1) → Nat,
        (∀ i, rem.testBit (f i) = true) →
        (∀ i, (greedy3 nonAdj3 c rem).testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj3 (f i / 45) (f i % 45)).testBit (f j) = true) →
        False)
  | 0, rem, hbd => by
    refine ⟨hbd, fun _ hx => hx, fun f hf hnot _ _ => ?_⟩
    simp only [greedy3] at hnot
    have h1 := hf ⟨0, Nat.zero_lt_succ 0⟩
    have h2 := hnot ⟨0, Nat.zero_lt_succ 0⟩
    rw [h1] at h2; cases h2
  | c + 1, rem, hbd => by
    obtain ⟨hp_bd, hp_sub, _, hp_ind⟩ := peel3_sound adj3 nonAdj3 hnon hsym 16 rem rem hbd hbd (fun _ hx => hx)
    simp only [greedy3, M3.force_eq]
    cases hz : (peel3 nonAdj3 16 rem rem).isZero with
    | true =>
      have hz_bd : M3.bounded ⟨0, 0, 0⟩ := ⟨Nat.two_pow_pos 45, Nat.two_pow_pos 45, Nat.two_pow_pos 45⟩
      refine ⟨hz_bd, fun x hx => (by rw [M3.isZero_testBit _ rfl] at hx; cases hx), ?_⟩
      intro f hf _ hinj hadj
      let i0 : Fin (c + 2) := ⟨0, Nat.zero_lt_succ _⟩
      let i1 : Fin (c + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
      have hne : i0 ≠ i1 := fun h => by have hv := congrArg Fin.val h; simp [i0, i1] at hv
      have h1 := hadj i0 i1 hne
      have h0 := hp_ind (f i0) (f i1) (hinj i0 i1 hne) (hf i0) (M3.isZero_testBit _ hz _)
        (hf i1) (M3.isZero_testBit _ hz _)
      rw [h0] at h1; cases h1
    | false =>
      obtain ⟨hg_bd, hg_sub, hg_no⟩ := greedy3_props adj3 nonAdj3 hnon hsym c (peel3 nonAdj3 16 rem rem) hp_bd
      refine ⟨hg_bd, fun x hx => hp_sub x (hg_sub x hx), fun f hf hnot hinj hadj => ?_⟩
      by_cases hex : ∃ i0 : Fin (c + 2), (peel3 nonAdj3 16 rem rem).testBit (f i0) = false
      · obtain ⟨i0, hi0⟩ := hex
        refine hg_no (fun j => f (fSkip (c + 1) i0 j)) ?_ (fun j => hnot (fSkip (c + 1) i0 j)) ?_ ?_
        · intro j
          cases htb : (peel3 nonAdj3 16 rem rem).testBit (f (fSkip (c + 1) i0 j)) with
          | true => rfl
          | false =>
            exfalso
            have hne := fSkip_ne (c + 1) i0 j
            have h1 := hadj i0 (fSkip (c + 1) i0 j) hne.symm
            have h2 := hp_ind (f i0) (f (fSkip (c + 1) i0 j)) (hinj _ _ hne.symm) (hf i0) hi0 (hf _) htb
            rw [h2] at h1; cases h1
        · intro a b hab heq
          exact hab (fSkip_inj (c + 1) i0 (Decidable.byContradiction fun h => hinj _ _ h heq))
        · intro a b hab
          exact hadj _ _ (fun h => hab (fSkip_inj (c + 1) i0 h))
      · refine hg_no (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) ?_
          (fun j => hnot ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) ?_ ?_
        · intro j
          cases htb : (peel3 nonAdj3 16 rem rem).testBit (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) with
          | true => rfl
          | false => exact absurd ⟨_, htb⟩ hex
        · intro a b hab heq
          exact hinj _ _ (fun h => hab (Fin.ext (Fin.mk.inj h))) heq
        · intro a b hab
          exact hadj _ _ (fun h => hab (Fin.ext (Fin.mk.inj h)))

private theorem noCliqueM3_branch (adj3 : Nat → Nat → M3) (k blk b : Nat) (m : M3)
    (hblk : blk < 3) (hb : b < 45) (hv : m.testBit (45 * blk + b) = true)
    (h1 : NoCliqueM3 adj3 k (M3.land (m.clearAt blk b) (adj3 blk b)))
    (h2 : NoCliqueM3 adj3 (k + 1) (m.clearAt blk b)) :
    NoCliqueM3 adj3 (k + 1) m := by
  intro f hf hinj hadj
  by_cases hex : ∃ i0 : Fin (k + 1), f i0 = 45 * blk + b
  · obtain ⟨i0, hi0⟩ := hex
    refine h1 (fun j => f (fSkip k i0 j)) ?_ ?_ ?_
    · intro j
      have hne := fSkip_ne k i0 j
      have hfv : f (fSkip k i0 j) ≠ 45 * blk + b := by rw [← hi0]; exact hinj _ _ hne
      rw [M3.land_testBit, M3.clearAt_testBit m blk b _ hblk hb hv]
      have hja : (adj3 blk b).testBit (f (fSkip k i0 j)) = true := by
        have ha := hadj i0 (fSkip k i0 j) hne.symm
        rw [hi0, show (45 * blk + b) / 45 = blk by omega, show (45 * blk + b) % 45 = b by omega] at ha
        exact ha
      simp [hf _, hfv, hja]
    · intro a b hab heq
      exact hab (fSkip_inj k i0 (Decidable.byContradiction fun h => hinj _ _ h heq))
    · intro a b hab
      exact hadj _ _ (fun h => hab (fSkip_inj k i0 h))
  · refine h2 f ?_ hinj hadj
    intro i
    have hne : f i ≠ 45 * blk + b := fun heq => hex ⟨i, heq⟩
    rw [M3.clearAt_testBit m blk b _ hblk hb hv]
    simp [hf i, hne]

private theorem branchLoop3_step (adj3 : Nat → Nat → M3) (sub : M3 → Bool) (k n blk b : Nat) (m rem : M3)
    (hm_bd : m.bounded) (hr_bd : rem.bounded)
    (hblk : blk < 3) (hb : b < 45)
    (hvr : rem.testBit (45 * blk + b) = true)
    (hsub_m : ∀ x, rem.testBit x = true → m.testBit x = true)
    (hbase : ∀ f : Fin (k + 1) → Nat,
      (∀ i, m.testBit (f i) = true) → (∀ i, rem.testBit (f i) = false) →
      (∀ i j, i ≠ j → f i ≠ f j) →
      (∀ i j, i ≠ j → (adj3 (f i / 45) (f i % 45)).testBit (f j) = true) → False)
    (hsub_ok : ∀ m', m'.bounded → sub m' = true → NoCliqueM3 adj3 k m')
    (ih : ∀ m' rem', m'.bounded → rem'.bounded →
      (∀ x, rem'.testBit x = true → m'.testBit x = true) →
      (∀ f : Fin (k + 1) → Nat,
        (∀ i, m'.testBit (f i) = true) → (∀ i, rem'.testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj3 (f i / 45) (f i % 45)).testBit (f j) = true) → False) →
      branchLoop3 adj3 sub n m' rem' = true → NoCliqueM3 adj3 (k + 1) m')
    (h : Bool.casesOn (sub (M3.land (m.clearAt blk b) (adj3 blk b))) false
          (branchLoop3 adj3 sub n (m.clearAt blk b) (rem.clearAt blk b)) = true) :
    NoCliqueM3 adj3 (k + 1) m := by
  have hvm : m.testBit (45 * blk + b) = true := hsub_m _ hvr
  have hm'_bd : (m.clearAt blk b).bounded := M3.clearAt_bounded m blk b hm_bd hblk hvm hb
  have hr'_bd : (rem.clearAt blk b).bounded := M3.clearAt_bounded rem blk b hr_bd hblk hvr hb
  cases h1 : sub (M3.land (m.clearAt blk b) (adj3 blk b)) with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    have hno1 := hsub_ok _ (M3.land_bounded_left _ _ hm'_bd) h1
    have hsub' : ∀ x, (rem.clearAt blk b).testBit x = true → (m.clearAt blk b).testBit x = true := by
      intro x hx
      rw [M3.clearAt_testBit rem blk b x hblk hb hvr, Bool.and_eq_true] at hx
      rw [M3.clearAt_testBit m blk b x hblk hb hvm, Bool.and_eq_true]
      exact ⟨hsub_m x hx.1, hx.2⟩
    have hbase' : ∀ f : Fin (k + 1) → Nat,
        (∀ i, (m.clearAt blk b).testBit (f i) = true) →
        (∀ i, (rem.clearAt blk b).testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj3 (f i / 45) (f i % 45)).testBit (f j) = true) → False := by
      intro f hf hnot hinj hadj
      refine hbase f ?_ ?_ hinj hadj
      · intro i
        have hi := hf i
        rw [M3.clearAt_testBit m blk b _ hblk hb hvm, Bool.and_eq_true] at hi
        exact hi.1
      · intro i
        have hi := hf i
        rw [M3.clearAt_testBit m blk b _ hblk hb hvm, Bool.and_eq_true] at hi
        have hni := hnot i
        rw [M3.clearAt_testBit rem blk b _ hblk hb hvr, hi.2, Bool.and_true] at hni
        exact hni
    have hno2 := ih _ _ hm'_bd hr'_bd hsub' hbase' h
    exact noCliqueM3_branch adj3 k blk b m hblk hb hvm hno1 hno2

private theorem branchLoop3_sound (adj3 : Nat → Nat → M3) (sub : M3 → Bool) (k : Nat)
    (hsub_ok : ∀ m', m'.bounded → sub m' = true → NoCliqueM3 adj3 k m') :
    ∀ (n : Nat) (m rem : M3),
      m.bounded → rem.bounded →
      (∀ x, rem.testBit x = true → m.testBit x = true) →
      (∀ f : Fin (k + 1) → Nat,
        (∀ i, m.testBit (f i) = true) → (∀ i, rem.testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj3 (f i / 45) (f i % 45)).testBit (f j) = true) → False) →
      branchLoop3 adj3 sub n m rem = true →
      NoCliqueM3 adj3 (k + 1) m
  | 0, m, rem, _, _, _, hbase, h => by
    simp only [branchLoop3] at h
    exact fun f hf hinj hadj => hbase f hf (fun i => M3.isZero_testBit rem h (f i)) hinj hadj
  | n + 1, m, rem, hm_bd, hr_bd, hsub_m, hbase, h => by
    have ih := branchLoop3_sound adj3 sub k hsub_ok n
    simp only [branchLoop3, M3.force_eq] at h
    cases rem with
    | mk g0 g1 g2 =>
      rcases hr_bd with ⟨hg0, hg1, hg2⟩
      cases g2 with
      | succ w' =>
        obtain ⟨htb, hblt⟩ := fl45_spec (w' + 1) (Nat.succ_pos w') hg2
        have hvr : (M3.mk g0 g1 (w' + 1)).testBit (45 * 2 + fl45 (w' + 1)) = true := by
          unfold M3.testBit; rw [show (45 * 2 + fl45 (w' + 1)) / 45 = 2 by omega,
                                 show (45 * 2 + fl45 (w' + 1)) % 45 = fl45 (w' + 1) by omega]; exact htb
        cases m; simp only [forceN_eq] at h
        exact branchLoop3_step adj3 sub k n 2 (fl45 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2⟩
          (by omega) hblt hvr hsub_m hbase hsub_ok ih h
      | zero => cases g1 with
        | succ w' =>
          obtain ⟨htb, hblt⟩ := fl45_spec (w' + 1) (Nat.succ_pos w') hg1
          have hvr : (M3.mk g0 (w' + 1) 0).testBit (45 * 1 + fl45 (w' + 1)) = true := by
            unfold M3.testBit; rw [show (45 * 1 + fl45 (w' + 1)) / 45 = 1 by omega,
                                   show (45 * 1 + fl45 (w' + 1)) % 45 = fl45 (w' + 1) by omega]; exact htb
          cases m; simp only [forceN_eq] at h
          exact branchLoop3_step adj3 sub k n 1 (fl45 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2⟩
            (by omega) hblt hvr hsub_m hbase hsub_ok ih h
        | zero => cases g0 with
          | succ w' =>
            obtain ⟨htb, hblt⟩ := fl45_spec (w' + 1) (Nat.succ_pos w') hg0
            have hvr : (M3.mk (w' + 1) 0 0).testBit (45 * 0 + fl45 (w' + 1)) = true := by
              unfold M3.testBit; rw [show (45 * 0 + fl45 (w' + 1)) / 45 = 0 by omega,
                                     show (45 * 0 + fl45 (w' + 1)) % 45 = fl45 (w' + 1) by omega]; exact htb
            cases m; simp only [forceN_eq] at h
            exact branchLoop3_step adj3 sub k n 0 (fl45 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2⟩
              (by omega) hblt hvr hsub_m hbase hsub_ok ih h
          | zero =>
            exact fun f hf hinj hadj =>
              hbase f hf (fun i => M3.isZero_testBit ⟨0, 0, 0⟩ rfl (f i)) hinj hadj

theorem checkAuto3_sound (adj3 nonAdj3 : Nat → Nat → M3)
    (hnon : ∀ a b w, a < 3 → b < 45 → (nonAdj3 a b).testBit w = true →
      45 * a + b ≠ w ∧ (adj3 a b).testBit w = false)
    (hsym : ∀ u w, u < 135 → w < 135 →
      (adj3 (u / 45) (u % 45)).testBit w = (adj3 (w / 45) (w % 45)).testBit u) :
    ∀ (k : Nat) (m : M3),
      m.bounded → checkAuto3 adj3 nonAdj3 k m = true → NoCliqueM3 adj3 k m
  | 0, _, _, h => by simp [checkAuto3] at h
  | 1, m, _, h => fun f hf _ _ => by
      simp only [checkAuto3] at h
      have h0 := hf ⟨0, Nat.zero_lt_succ 0⟩
      rw [M3.isZero_testBit m h] at h0; cases h0
  | k'' + 2, m, hm_bd, h => by
    have ih := checkAuto3_sound adj3 nonAdj3 hnon hsym (k'' + 1)
    simp only [checkAuto3, M3.force_eq] at h
    cases hmz : m.isZero with
    | true =>
      intro f hf _ _
      have h0 := hf ⟨0, Nat.zero_lt_succ _⟩
      rw [M3.isZero_testBit m hmz] at h0; cases h0
    | false =>
      rw [hmz] at h
      obtain ⟨hg_bd, hg_sub, hg_no⟩ := greedy3_props adj3 nonAdj3 hnon hsym (k'' + 1) m hm_bd
      exact branchLoop3_sound adj3 (checkAuto3 adj3 nonAdj3 (k'' + 1)) (k'' + 1) ih
        135 m (greedy3 nonAdj3 (k'' + 1) m) hm_bd hg_bd hg_sub hg_no h

/-! ### Constructive Minimum-Vertex Reduction & Range Checker -/

private def argMin {n : Nat} (f : Fin (n + 1) → Nat) : (m : Nat) → m ≤ n → Fin (n + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ n⟩
  | m + 1, hm =>
    let prev := argMin f m (Nat.le_of_lt hm)
    if f ⟨m + 1, Nat.succ_lt_succ hm⟩ < f prev then ⟨m + 1, Nat.succ_lt_succ hm⟩ else prev

private theorem argMin_le {n : Nat} (f : Fin (n + 1) → Nat) :
    ∀ (m : Nat) (hm : m ≤ n) (i : Fin (n + 1)), i.val ≤ m → f (argMin f m hm) ≤ f i
  | 0, _, i, hi => by
    have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
    subst hi0; exact Nat.le_refl _
  | m + 1, hm, i, hi => by
    unfold argMin
    dsimp only
    have ih := argMin_le f m (Nat.le_of_lt hm)
    split
    · next hlt =>
      if hieq : i.val = m + 1 then
        have : i = ⟨m + 1, Nat.succ_lt_succ hm⟩ := Fin.ext hieq
        subst this; exact Nat.le_refl _
      else exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih i (by omega)))
    · next hge =>
      if hieq : i.val = m + 1 then
        have : i = ⟨m + 1, Nat.succ_lt_succ hm⟩ := Fin.ext hieq
        subst this; omega
      else exact ih i (by omega)

theorem noCliqueM3_full (adj3 : Nat → Nat → M3) (k : Nat)
    (h : ∀ v : Nat, v < 135 →
      NoCliqueM3 adj3 k (M3.land (gtMask3 v) (adj3 (v / 45) (v % 45)))) :
    NoCliqueM3 adj3 (k + 1) full3 := by
  intro f hf hinj hadj
  let i0 : Fin (k + 1) := argMin f k (Nat.le_refl k)
  let v := f i0
  have hvlt : v < 135 := M3.testBit_lt135 full3 v (hf i0)
  refine h v hvlt (fun j => f (fSkip k i0 j)) ?_ ?_ ?_
  · intro j
    have hne := fSkip_ne k i0 j
    have hle : v ≤ f (fSkip k i0 j) :=
      argMin_le f k (Nat.le_refl k) (fSkip k i0 j) (Nat.le_of_lt_succ (fSkip k i0 j).isLt)
    have hfv_ne : v ≠ f (fSkip k i0 j) := hinj i0 _ hne.symm
    have hlt : v < f (fSkip k i0 j) := by omega
    have hjlt : f (fSkip k i0 j) < 135 := M3.testBit_lt135 full3 _ (hf _)
    rw [M3.land_testBit, gtMask3_testBit v _]
    have ha : (adj3 (v / 45) (v % 45)).testBit (f (fSkip k i0 j)) = true :=
      hadj i0 (fSkip k i0 j) hne.symm
    simp [hlt, hjlt, ha]
  · intro a b hab heq
    exact hab (fSkip_inj k i0 (Decidable.byContradiction fun h => hinj _ _ h heq))
  · intro a b hab
    exact hadj _ _ (fun h => hab (fSkip_inj k i0 h))

def checkRange (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f (lo + n) && checkRange f lo n

theorem checkRange_sound (f : Nat → Bool) (lo : Nat) :
    ∀ (len v : Nat), checkRange f lo len = true → lo ≤ v → v < lo + len → f v = true
  | 0, _, _, _, h2 => by omega
  | n + 1, v, h, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    if heq : v = lo + n then subst heq; exact h.1
    else exact checkRange_sound f lo n v h.2 h1 (by omega)

end LeapsInBounds.Proofs.Ramsey68
