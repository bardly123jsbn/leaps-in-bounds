/-!
# LeapsInBounds.Proofs.Ramsey715.Core — Pure-Kernel 10×61-Bit Zero-Certificate Clique Checker (`checkAuto10`)

Proves soundness of the zero-certificate greedy-coloring branch-and-bound checker `checkAuto10`
over 10×61-bit block-aligned masks (`M10`, `10 × 61 = 610` exact vertex bits, every 61-bit word
an unboxed scalar in Lean 4 on 64-bit platforms).
Zero external dependencies (no Mathlib, no Batteries), zero `sorry`, zero `native_decide`.
-/

namespace LeapsInBounds.Proofs.Ramsey715.Core

set_option exponentiation.threshold 1024
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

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

/-! ### 10×61-Bit Block-Aligned Bitmasks (`M10`) -/

/-- Ten 61-bit unboxed words representing a 610-bit vertex subset (`v = 61*blk + b`). -/
structure M10 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  b6 : Nat
  b7 : Nat
  b8 : Nat
  b9 : Nat

def mask61 : Nat := 0x1fffffffffffffff

theorem mask61_eq : mask61 = 2 ^ 61 - 1 := by rfl
theorem mask61_lt : mask61 < 2 ^ 61 := by decide

theorem mask61_testBit (k : Nat) : mask61.testBit k = decide (k < 61) := by
  rw [mask61_eq]; exact Nat.testBit_two_pow_sub_one 61 k

@[inline] def forceN {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn n (f 0) (fun n' => f (Nat.succ n'))

theorem forceN_eq {α : Type} (n : Nat) (f : Nat → α) : forceN n f = f n := by
  cases n <;> rfl

def M10.testBit (m : M10) (v : Nat) : Bool :=
  match v / 61 with
  | 0 => m.b0.testBit (v % 61)
  | 1 => m.b1.testBit (v % 61)
  | 2 => m.b2.testBit (v % 61)
  | 3 => m.b3.testBit (v % 61)
  | 4 => m.b4.testBit (v % 61)
  | 5 => m.b5.testBit (v % 61)
  | 6 => m.b6.testBit (v % 61)
  | 7 => m.b7.testBit (v % 61)
  | 8 => m.b8.testBit (v % 61)
  | 9 => m.b9.testBit (v % 61)
  | _ => false

def M10.bounded (m : M10) : Prop :=
  m.b0 < 2 ^ 61 ∧ m.b1 < 2 ^ 61 ∧ m.b2 < 2 ^ 61 ∧ m.b3 < 2 ^ 61 ∧ m.b4 < 2 ^ 61 ∧ m.b5 < 2 ^ 61 ∧ m.b6 < 2 ^ 61 ∧ m.b7 < 2 ^ 61 ∧ m.b8 < 2 ^ 61 ∧ m.b9 < 2 ^ 61

def M10.land (a b : M10) : M10 :=
  M10.casesOn a fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
  M10.casesOn b fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    ⟨Nat.land a0 b0, Nat.land a1 b1, Nat.land a2 b2, Nat.land a3 b3, Nat.land a4 b4, Nat.land a5 b5, Nat.land a6 b6, Nat.land a7 b7, Nat.land a8 b8, Nat.land a9 b9⟩

def M10.isZero (a : M10) : Bool :=
  M10.casesOn a fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    Nat.casesOn b9
      (Nat.casesOn b8
      (Nat.casesOn b7
      (Nat.casesOn b6
      (Nat.casesOn b5
      (Nat.casesOn b4
      (Nat.casesOn b3
      (Nat.casesOn b2
      (Nat.casesOn b1
      (Nat.casesOn b0 true fun _ => false)
      fun _ => false)
      fun _ => false)
      fun _ => false)
      fun _ => false)
      fun _ => false)
      fun _ => false)
      fun _ => false)
      fun _ => false)
      fun _ => false

def M10.force {α : Type} (m : M10) (f : M10 → α) : α :=
  M10.casesOn m fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    forceN b0 fun v0 => forceN b1 fun v1 => forceN b2 fun v2 => forceN b3 fun v3 => forceN b4 fun v4 => forceN b5 fun v5 => forceN b6 fun v6 => forceN b7 fun v7 => forceN b8 fun v8 => forceN b9 fun v9 =>
      f ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩

def M10.clearAt (m : M10) (blk b : Nat) : M10 :=
  match blk with
  | 0 => ⟨Nat.xor m.b0 (Nat.shiftLeft 1 b), m.b1, m.b2, m.b3, m.b4, m.b5, m.b6, m.b7, m.b8, m.b9⟩
  | 1 => ⟨m.b0, Nat.xor m.b1 (Nat.shiftLeft 1 b), m.b2, m.b3, m.b4, m.b5, m.b6, m.b7, m.b8, m.b9⟩
  | 2 => ⟨m.b0, m.b1, Nat.xor m.b2 (Nat.shiftLeft 1 b), m.b3, m.b4, m.b5, m.b6, m.b7, m.b8, m.b9⟩
  | 3 => ⟨m.b0, m.b1, m.b2, Nat.xor m.b3 (Nat.shiftLeft 1 b), m.b4, m.b5, m.b6, m.b7, m.b8, m.b9⟩
  | 4 => ⟨m.b0, m.b1, m.b2, m.b3, Nat.xor m.b4 (Nat.shiftLeft 1 b), m.b5, m.b6, m.b7, m.b8, m.b9⟩
  | 5 => ⟨m.b0, m.b1, m.b2, m.b3, m.b4, Nat.xor m.b5 (Nat.shiftLeft 1 b), m.b6, m.b7, m.b8, m.b9⟩
  | 6 => ⟨m.b0, m.b1, m.b2, m.b3, m.b4, m.b5, Nat.xor m.b6 (Nat.shiftLeft 1 b), m.b7, m.b8, m.b9⟩
  | 7 => ⟨m.b0, m.b1, m.b2, m.b3, m.b4, m.b5, m.b6, Nat.xor m.b7 (Nat.shiftLeft 1 b), m.b8, m.b9⟩
  | 8 => ⟨m.b0, m.b1, m.b2, m.b3, m.b4, m.b5, m.b6, m.b7, Nat.xor m.b8 (Nat.shiftLeft 1 b), m.b9⟩
  | _ => ⟨m.b0, m.b1, m.b2, m.b3, m.b4, m.b5, m.b6, m.b7, m.b8, Nat.xor m.b9 (Nat.shiftLeft 1 b)⟩

theorem M10.force_eq {α : Type} (m : M10) (f : M10 → α) : M10.force m f = f m := by
  cases m with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 => simp only [M10.force, forceN_eq]

theorem M10.testBit_lt610 (m : M10) (v : Nat) (h : m.testBit v = true) : v < 610 := by
  unfold M10.testBit at h
  split at h <;> first | omega | cases h

theorem M10.land_testBit (a b : M10) (v : Nat) :
    (M10.land a b).testBit v = (a.testBit v && b.testBit v) := by
  cases a; cases b
  unfold M10.testBit M10.land
  split <;> first | exact Nat.testBit_and _ _ _ | rfl

theorem M10.land_bounded_left (a b : M10) (ha : a.bounded) : (M10.land a b).bounded := by
  cases a; cases b
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left h0,
         Nat.lt_of_le_of_lt Nat.and_le_left h1,
         Nat.lt_of_le_of_lt Nat.and_le_left h2,
         Nat.lt_of_le_of_lt Nat.and_le_left h3,
         Nat.lt_of_le_of_lt Nat.and_le_left h4,
         Nat.lt_of_le_of_lt Nat.and_le_left h5,
         Nat.lt_of_le_of_lt Nat.and_le_left h6,
         Nat.lt_of_le_of_lt Nat.and_le_left h7,
         Nat.lt_of_le_of_lt Nat.and_le_left h8,
         Nat.lt_of_le_of_lt Nat.and_le_left h9⟩

theorem M10.isZero_iff (m : M10) :
    m.isZero = true ↔ (m.b0 = 0 ∧ m.b1 = 0 ∧ m.b2 = 0 ∧ m.b3 = 0 ∧ m.b4 = 0 ∧ m.b5 = 0 ∧ m.b6 = 0 ∧ m.b7 = 0 ∧ m.b8 = 0 ∧ m.b9 = 0) := by
  cases m with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    unfold M10.isZero
    constructor
    · intro h
      cases b9 with
      | succ _ => cases h
      | zero =>
        cases b8 with
        | succ _ => cases h
        | zero =>
          cases b7 with
          | succ _ => cases h
          | zero =>
            cases b6 with
            | succ _ => cases h
            | zero =>
              cases b5 with
              | succ _ => cases h
              | zero =>
                cases b4 with
                | succ _ => cases h
                | zero =>
                  cases b3 with
                  | succ _ => cases h
                  | zero =>
                    cases b2 with
                    | succ _ => cases h
                    | zero =>
                      cases b1 with
                      | succ _ => cases h
                      | zero =>
                        cases b0 with
                        | succ _ => cases h
                        | zero =>
                          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

theorem M10.isZero_testBit (m : M10) (h : m.isZero = true) (v : Nat) : m.testBit v = false := by
  rcases (M10.isZero_iff m).mp h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  unfold M10.testBit
  split <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Nat.zero_testBit]

theorem M10.clearAt_bounded (m : M10) (blk b : Nat) (hm : m.bounded)
    (hblk : blk < 10) (hv : m.testBit (61 * blk + b) = true) (hb : b < 61) :
    (m.clearAt blk b).bounded := by
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  unfold M10.testBit at hv
  have hd : (61 * blk + b) / 61 = blk := by omega
  have hr : (61 * blk + b) % 61 = b := by omega
  rw [hd, hr] at hv
  match blk with
  | 0 => exact ⟨clearBit_lt_two_pow 61 _ _ h0 hv, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | 1 => exact ⟨h0, clearBit_lt_two_pow 61 _ _ h1 hv, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | 2 => exact ⟨h0, h1, clearBit_lt_two_pow 61 _ _ h2 hv, h3, h4, h5, h6, h7, h8, h9⟩
  | 3 => exact ⟨h0, h1, h2, clearBit_lt_two_pow 61 _ _ h3 hv, h4, h5, h6, h7, h8, h9⟩
  | 4 => exact ⟨h0, h1, h2, h3, clearBit_lt_two_pow 61 _ _ h4 hv, h5, h6, h7, h8, h9⟩
  | 5 => exact ⟨h0, h1, h2, h3, h4, clearBit_lt_two_pow 61 _ _ h5 hv, h6, h7, h8, h9⟩
  | 6 => exact ⟨h0, h1, h2, h3, h4, h5, clearBit_lt_two_pow 61 _ _ h6 hv, h7, h8, h9⟩
  | 7 => exact ⟨h0, h1, h2, h3, h4, h5, h6, clearBit_lt_two_pow 61 _ _ h7 hv, h8, h9⟩
  | 8 => exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, clearBit_lt_two_pow 61 _ _ h8 hv, h9⟩
  | 9 => exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, clearBit_lt_two_pow 61 _ _ h9 hv⟩
  | _ + 10 => omega

theorem M10.clearAt_testBit (m : M10) (blk b x : Nat)
    (hblk : blk < 10) (hb : b < 61) (hv : m.testBit (61 * blk + b) = true) :
    (m.clearAt blk b).testBit x = (m.testBit x && decide (x ≠ 61 * blk + b)) := by
  unfold M10.testBit at hv ⊢
  have hd : (61 * blk + b) / 61 = blk := by omega
  have hr : (61 * blk + b) % 61 = b := by omega
  rw [hd, hr] at hv
  if hxblk : x / 61 = blk then
    have hiff : x ≠ 61 * blk + b ↔ x % 61 ≠ b := by omega
    have hdec : decide (x ≠ 61 * blk + b) = decide (x % 61 ≠ b) := by
      by_cases h : x % 61 ≠ b
      · simp [h, hiff.mpr h]
      · simp [h, show ¬ (x ≠ 61 * blk + b) from fun hc => h (hiff.mp hc)]
    rw [hxblk, hdec]
    match blk with
    | 0 => exact testBit_clearBit m.b0 b (x % 61) hv
    | 1 => exact testBit_clearBit m.b1 b (x % 61) hv
    | 2 => exact testBit_clearBit m.b2 b (x % 61) hv
    | 3 => exact testBit_clearBit m.b3 b (x % 61) hv
    | 4 => exact testBit_clearBit m.b4 b (x % 61) hv
    | 5 => exact testBit_clearBit m.b5 b (x % 61) hv
    | 6 => exact testBit_clearBit m.b6 b (x % 61) hv
    | 7 => exact testBit_clearBit m.b7 b (x % 61) hv
    | 8 => exact testBit_clearBit m.b8 b (x % 61) hv
    | 9 => exact testBit_clearBit m.b9 b (x % 61) hv
    | _ + 10 => omega
  else
    have hne : x ≠ 61 * blk + b := by omega
    rw [decide_eq_true hne, Bool.and_true]
    match blk with
    | 0 => unfold M10.clearAt; split <;> first | rfl | omega
    | 1 => unfold M10.clearAt; split <;> first | rfl | omega
    | 2 => unfold M10.clearAt; split <;> first | rfl | omega
    | 3 => unfold M10.clearAt; split <;> first | rfl | omega
    | 4 => unfold M10.clearAt; split <;> first | rfl | omega
    | 5 => unfold M10.clearAt; split <;> first | rfl | omega
    | 6 => unfold M10.clearAt; split <;> first | rfl | omega
    | 7 => unfold M10.clearAt; split <;> first | rfl | omega
    | 8 => unfold M10.clearAt; split <;> first | rfl | omega
    | 9 => unfold M10.clearAt; split <;> first | rfl | omega
    | _ + 10 => omega

/-- No `k`-clique exists inside `m : M10` with respect to block-indexed adjacency `adj10`. -/
def NoCliqueM10 (adj10 : Nat → Nat → M10) (k : Nat) (m : M10) : Prop :=
  ∀ f : Fin k → Nat,
    (∀ i : Fin k, m.testBit (f i) = true) →
    (∀ i j : Fin k, i ≠ j → f i ≠ f j) →
    (∀ i j : Fin k, i ≠ j → (adj10 (f i / 61) (f i % 61)).testBit (f j) = true) →
    False

/-! ### Fast 61-Bit `fl61` (Pure `Nat.casesOn`, Zero `HAdd`) -/

def fl1 (_ : Nat) : Nat := 0

def fl4 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 2)
    (Nat.casesOn (Nat.shiftRight m 1) 0 (fun _ => 1))
    (fun q => Nat.casesOn (Nat.shiftRight (Nat.succ q) 1) 2 (fun _ => 3))

def fl5 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 4) (fl4 m) (fun _ => 4)

def fl8 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 4) (fl4 m) (fun q => Nat.add 4 (fl4 (Nat.succ q)))

def fl13 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 8) (fl8 m) (fun q => Nat.add 8 (fl5 (Nat.succ q)))

def fl16 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 8) (fl8 m) (fun q => Nat.add 8 (fl8 (Nat.succ q)))

def fl29 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 16) (fl16 m) (fun q => Nat.add 16 (fl13 (Nat.succ q)))

def fl32 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 16) (fl16 m) (fun q => Nat.add 16 (fl16 (Nat.succ q)))

def fl61 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 32) (fl32 m) (fun q => Nat.add 32 (fl29 (Nat.succ q)))

private theorem fl4_spec : ∀ m : Fin 16, 0 < m.val → m.val.testBit (fl4 m.val) = true ∧ fl4 m.val < 4 := by
  decide

private theorem fl5_spec : ∀ m : Fin 32, 0 < m.val → m.val.testBit (fl5 m.val) = true ∧ fl5 m.val < 5 := by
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

theorem fl61_spec (m : Nat) (hm0 : 0 < m) (hm : m < 2 ^ 61) :
    m.testBit (fl61 m) = true ∧ fl61 m < 61 := by
  have h4 : ∀ x, 0 < x → x < 2 ^ 4 → x.testBit (fl4 x) = true ∧ fl4 x < 4 :=
    fun x hx0 hx => fl4_spec ⟨x, hx⟩ hx0
  have h5 : ∀ x, 0 < x → x < 2 ^ 5 → x.testBit (fl5 x) = true ∧ fl5 x < 5 :=
    fun x hx0 hx => fl5_spec ⟨x, hx⟩ hx0
  have h8 : ∀ x, 0 < x → x < 2 ^ 8 → x.testBit (fl8 x) = true ∧ fl8 x < 8 :=
    fun x hx0 hx => fl_step 4 4 fl4 fl4 h4 h4 x hx0 hx
  have h13 : ∀ x, 0 < x → x < 2 ^ 13 → x.testBit (fl13 x) = true ∧ fl13 x < 13 :=
    fun x hx0 hx => fl_step 8 5 fl8 fl5 h8 h5 x hx0 hx
  have h16 : ∀ x, 0 < x → x < 2 ^ 16 → x.testBit (fl16 x) = true ∧ fl16 x < 16 :=
    fun x hx0 hx => fl_step 8 8 fl8 fl8 h8 h8 x hx0 hx
  have h29 : ∀ x, 0 < x → x < 2 ^ 29 → x.testBit (fl29 x) = true ∧ fl29 x < 29 :=
    fun x hx0 hx => fl_step 16 13 fl16 fl13 h16 h13 x hx0 hx
  have h32 : ∀ x, 0 < x → x < 2 ^ 32 → x.testBit (fl32 x) = true ∧ fl32 x < 32 :=
    fun x hx0 hx => fl_step 16 16 fl16 fl16 h16 h16 x hx0 hx
  exact fl_step 32 29 fl32 fl29 h32 h29 m hm0 hm

/-! ### Zero-Certificate Pure-Kernel Checker `checkAuto10` Over `M10` -/

def peel10 (nonAdj : Nat → Nat → M10) : Nat → M10 → M10 → M10
  | 0, _, r => r
  | fuel + 1, a, r =>
    M10.casesOn a fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    M10.casesOn r fun r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 =>
      Nat.casesOn a9
        (Nat.casesOn a8
        (Nat.casesOn a7
        (Nat.casesOn a6
        (Nat.casesOn a5
        (Nat.casesOn a4
        (Nat.casesOn a3
        (Nat.casesOn a2
        (Nat.casesOn a1
        (Nat.casesOn a0 ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 0 b) fun n0 _ _ _ _ _ _ _ _ _ =>
          peel10 nonAdj fuel ⟨Nat.land (Nat.succ w') n0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨Nat.xor r0 (Nat.shiftLeft 1 b), r1, r2, r3, r4, r5, r6, r7, r8, r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 1 b) fun n0 n1 _ _ _ _ _ _ _ _ =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land (Nat.succ w') n1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨r0, Nat.xor r1 (Nat.shiftLeft 1 b), r2, r3, r4, r5, r6, r7, r8, r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 2 b) fun n0 n1 n2 _ _ _ _ _ _ _ =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land (Nat.succ w') n2, 0, 0, 0, 0, 0, 0, 0⟩ ⟨r0, r1, Nat.xor r2 (Nat.shiftLeft 1 b), r3, r4, r5, r6, r7, r8, r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 3 b) fun n0 n1 n2 n3 _ _ _ _ _ _ =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land (Nat.succ w') n3, 0, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, Nat.xor r3 (Nat.shiftLeft 1 b), r4, r5, r6, r7, r8, r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 4 b) fun n0 n1 n2 n3 n4 _ _ _ _ _ =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land a3 n3, Nat.land (Nat.succ w') n4, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, Nat.xor r4 (Nat.shiftLeft 1 b), r5, r6, r7, r8, r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 5 b) fun n0 n1 n2 n3 n4 n5 _ _ _ _ =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land a3 n3, Nat.land a4 n4, Nat.land (Nat.succ w') n5, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, Nat.xor r5 (Nat.shiftLeft 1 b), r6, r7, r8, r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 6 b) fun n0 n1 n2 n3 n4 n5 n6 _ _ _ =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land a3 n3, Nat.land a4 n4, Nat.land a5 n5, Nat.land (Nat.succ w') n6, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, Nat.xor r6 (Nat.shiftLeft 1 b), r7, r8, r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 7 b) fun n0 n1 n2 n3 n4 n5 n6 n7 _ _ =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land a3 n3, Nat.land a4 n4, Nat.land a5 n5, Nat.land a6 n6, Nat.land (Nat.succ w') n7, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, Nat.xor r7 (Nat.shiftLeft 1 b), r8, r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 8 b) fun n0 n1 n2 n3 n4 n5 n6 n7 n8 _ =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land a3 n3, Nat.land a4 n4, Nat.land a5 n5, Nat.land a6 n6, Nat.land a7 n7, Nat.land (Nat.succ w') n8, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, Nat.xor r8 (Nat.shiftLeft 1 b), r9⟩))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        M10.casesOn (nonAdj 9 b) fun n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 =>
          peel10 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land a3 n3, Nat.land a4 n4, Nat.land a5 n5, Nat.land a6 n6, Nat.land a7 n7, Nat.land a8 n8, Nat.land (Nat.succ w') n9⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, Nat.xor r9 (Nat.shiftLeft 1 b)⟩)

def greedy10 (nonAdj : Nat → Nat → M10) : Nat → M10 → M10
  | 0, rem => rem
  | c + 1, rem =>
    M10.force (peel10 nonAdj 16 rem rem) fun r2 =>
      Bool.casesOn r2.isZero (greedy10 nonAdj c r2) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def branchLoop10 (adj : Nat → Nat → M10) (sub : M10 → Bool) : Nat → M10 → M10 → Bool
  | 0, _, rem => rem.isZero
  | n + 1, m, rem =>
    M10.force m fun mf =>
    M10.force rem fun rf =>
    M10.casesOn rf fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
    M10.casesOn mf fun m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 =>
      Nat.casesOn g9
        (Nat.casesOn g8
        (Nat.casesOn g7
        (Nat.casesOn g6
        (Nat.casesOn g5
        (Nat.casesOn g4
        (Nat.casesOn g3
        (Nat.casesOn g2
        (Nat.casesOn g1
        (Nat.casesOn g0 true (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨Nat.xor m0 bit, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 0 b))) false
          (branchLoop10 adj sub n m' ⟨Nat.xor (Nat.succ w') bit, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, Nat.xor m1 bit, m2, m3, m4, m5, m6, m7, m8, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 1 b))) false
          (branchLoop10 adj sub n m' ⟨g0, Nat.xor (Nat.succ w') bit, 0, 0, 0, 0, 0, 0, 0, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, m1, Nat.xor m2 bit, m3, m4, m5, m6, m7, m8, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 2 b))) false
          (branchLoop10 adj sub n m' ⟨g0, g1, Nat.xor (Nat.succ w') bit, 0, 0, 0, 0, 0, 0, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, m1, m2, Nat.xor m3 bit, m4, m5, m6, m7, m8, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 3 b))) false
          (branchLoop10 adj sub n m' ⟨g0, g1, g2, Nat.xor (Nat.succ w') bit, 0, 0, 0, 0, 0, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, m1, m2, m3, Nat.xor m4 bit, m5, m6, m7, m8, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 4 b))) false
          (branchLoop10 adj sub n m' ⟨g0, g1, g2, g3, Nat.xor (Nat.succ w') bit, 0, 0, 0, 0, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, m1, m2, m3, m4, Nat.xor m5 bit, m6, m7, m8, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 5 b))) false
          (branchLoop10 adj sub n m' ⟨g0, g1, g2, g3, g4, Nat.xor (Nat.succ w') bit, 0, 0, 0, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, m1, m2, m3, m4, m5, Nat.xor m6 bit, m7, m8, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 6 b))) false
          (branchLoop10 adj sub n m' ⟨g0, g1, g2, g3, g4, g5, Nat.xor (Nat.succ w') bit, 0, 0, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, m1, m2, m3, m4, m5, m6, Nat.xor m7 bit, m8, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 7 b))) false
          (branchLoop10 adj sub n m' ⟨g0, g1, g2, g3, g4, g5, g6, Nat.xor (Nat.succ w') bit, 0, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, m1, m2, m3, m4, m5, m6, m7, Nat.xor m8 bit, m9⟩
        Bool.casesOn (sub (M10.land m' (adj 8 b))) false
          (branchLoop10 adj sub n m' ⟨g0, g1, g2, g3, g4, g5, g6, g7, Nat.xor (Nat.succ w') bit, 0⟩)))
        (fun w' => forceN (fl61 (Nat.succ w')) fun b =>
        let bit := Nat.shiftLeft 1 b
        let m' : M10 := ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, Nat.xor m9 bit⟩
        Bool.casesOn (sub (M10.land m' (adj 9 b))) false
          (branchLoop10 adj sub n m' ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, Nat.xor (Nat.succ w') bit⟩))

def checkAuto10 (adj nonAdj : Nat → Nat → M10) : Nat → M10 → Bool
  | 0, _ => false
  | 1, m => m.isZero
  | k'' + 2, m =>
    M10.force m fun mf =>
      Bool.casesOn mf.isZero
        (branchLoop10 adj (checkAuto10 adj nonAdj (Nat.succ k'')) 610 mf
          (greedy10 nonAdj (Nat.succ k'') mf))
        true

/-! ### Soundness Proofs for `peel10`, `greedy10`, and `checkAuto10` -/

private theorem peel10_step_spec (adj10 nonAdj10 : Nat → Nat → M10)
    (hnon : ∀ a b w, a < 10 → b < 61 → (nonAdj10 a b).testBit w = true →
      61 * a + b ≠ w ∧ (adj10 a b).testBit w = false)
    (hsym : ∀ u w, u < 610 → w < 610 →
      (adj10 (u / 61) (u % 61)).testBit w = (adj10 (w / 61) (w % 61)).testBit u)
    (fuel : Nat) (a r : M10) (blk b : Nat)
    (ha_bd : a.bounded) (hr_bd : r.bounded)
    (hsub : ∀ x, a.testBit x = true → r.testBit x = true)
    (hblk : blk < 10) (hb : b < 61) (hv_av : a.testBit (61 * blk + b) = true)
    (ih : ∀ a' r', a'.bounded → r'.bounded → (∀ x, a'.testBit x = true → r'.testBit x = true) →
      let r2 := peel10 nonAdj10 fuel a' r'
      r2.bounded ∧
      (∀ x, r2.testBit x = true → r'.testBit x = true) ∧
      (∀ x, r'.testBit x = true → r2.testBit x = false → a'.testBit x = true) ∧
      (∀ u w, u ≠ w → r'.testBit u = true → r2.testBit u = false →
        r'.testBit w = true → r2.testBit w = false → (adj10 (u / 61) (u % 61)).testBit w = false)) :
    let a1 := M10.land a (nonAdj10 blk b)
    let r1 := r.clearAt blk b
    let res := peel10 nonAdj10 fuel a1 r1
    res.bounded ∧
    (∀ x, res.testBit x = true → r.testBit x = true) ∧
    (∀ x, r.testBit x = true → res.testBit x = false → a.testBit x = true) ∧
    (∀ u w, u ≠ w → r.testBit u = true → res.testBit u = false →
      r.testBit w = true → res.testBit w = false → (adj10 (u / 61) (u % 61)).testBit w = false) := by
  intro a1 r1 res
  let v := 61 * blk + b
  have hv_r : r.testBit v = true := hsub v hv_av
  have hr1_bd : r1.bounded := M10.clearAt_bounded r blk b hr_bd hblk hv_r hb
  have ha1_bd : a1.bounded := M10.land_bounded_left a (nonAdj10 blk b) ha_bd
  have hr1_tb : ∀ x, r1.testBit x = (r.testBit x && decide (x ≠ v)) :=
    fun x => M10.clearAt_testBit r blk b x hblk hb hv_r
  have ha1_sub : ∀ x, a1.testBit x = true → r1.testBit x = true := by
    intro x hx
    rw [M10.land_testBit, Bool.and_eq_true] at hx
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
      rw [M10.land_testBit, Bool.and_eq_true] at ha1x
      exact ha1x.1
  · intro u w huw hru hnu hrw hnw
    have hvd : v / 61 = blk := by omega
    have hvr : v % 61 = b := by omega
    by_cases huv : u = v
    · subst huv
      have hr1w : r1.testBit w = true := by rw [hr1_tb]; simp [hrw, Ne.symm huw]
      have ha1w := hin' w hr1w hnw
      rw [M10.land_testBit, Bool.and_eq_true] at ha1w
      rw [hvd, hvr]
      exact (hnon blk b w hblk hb ha1w.2).2
    · by_cases hwv : w = v
      · subst hwv
        have hr1u : r1.testBit u = true := by rw [hr1_tb]; simp [hru, huv]
        have ha1u := hin' u hr1u hnu
        rw [M10.land_testBit, Bool.and_eq_true] at ha1u
        rw [hsym u v (M10.testBit_lt610 r u hru) (by omega), hvd, hvr]
        exact (hnon blk b u hblk hb ha1u.2).2
      · have hr1u : r1.testBit u = true := by rw [hr1_tb]; simp [hru, huv]
        have hr1w : r1.testBit w = true := by rw [hr1_tb]; simp [hrw, hwv]
        exact hind' u w huw hr1u hnu hr1w hnw

theorem peel10_sound (adj10 nonAdj10 : Nat → Nat → M10)
    (hnon : ∀ a b w, a < 10 → b < 61 → (nonAdj10 a b).testBit w = true →
      61 * a + b ≠ w ∧ (adj10 a b).testBit w = false)
    (hsym : ∀ u w, u < 610 → w < 610 →
      (adj10 (u / 61) (u % 61)).testBit w = (adj10 (w / 61) (w % 61)).testBit u) :
    ∀ (fuel : Nat) (a r : M10),
      a.bounded → r.bounded →
      (∀ x, a.testBit x = true → r.testBit x = true) →
      let r' := peel10 nonAdj10 fuel a r
      r'.bounded ∧
      (∀ x, r'.testBit x = true → r.testBit x = true) ∧
      (∀ x, r.testBit x = true → r'.testBit x = false → a.testBit x = true) ∧
      (∀ u w, u ≠ w → r.testBit u = true → r'.testBit u = false →
        r.testBit w = true → r'.testBit w = false → (adj10 (u / 61) (u % 61)).testBit w = false)
  | 0, _, r, _, hr_bd, _ =>
    ⟨hr_bd, fun _ hx => hx, fun _ h1 h2 => (by simp only [peel10] at h2; rw [h1] at h2; cases h2),
      fun _ _ _ h1 h2 _ _ => (by simp only [peel10] at h2; rw [h1] at h2; cases h2)⟩
  | fuel + 1, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩, ha_bd, hr_bd, hsub => by
    have ih := peel10_sound adj10 nonAdj10 hnon hsym fuel
    rcases ha_bd with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩
    have ha_bd' : M10.bounded ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩
    cases a9 with
    | succ w' =>
      obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha9
      have hv : (M10.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 (w' + 1)).testBit (61 * 9 + fl61 (w' + 1)) = true := by
        unfold M10.testBit; rw [show (61 * 9 + fl61 (w' + 1)) / 61 = 9 by omega,
                                show (61 * 9 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
      have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 9 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
      have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, w' + 1⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
          peel10 nonAdj10 fuel (M10.land ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, w' + 1⟩ (nonAdj10 9 (fl61 (w' + 1))))
            (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 9 (fl61 (w' + 1))) := by
        cases hna : nonAdj10 9 (fl61 (w' + 1))
        simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna]
      rw [hpe]; exact hsp
    | zero =>
      cases a8 with
      | succ w' =>
        obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha8
        have hv : (M10.mk a0 a1 a2 a3 a4 a5 a6 a7 (w' + 1) 0).testBit (61 * 8 + fl61 (w' + 1)) = true := by
          unfold M10.testBit; rw [show (61 * 8 + fl61 (w' + 1)) / 61 = 8 by omega,
                                  show (61 * 8 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
        have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 8 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
        have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, a1, a2, a3, a4, a5, a6, a7, w' + 1, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
            peel10 nonAdj10 fuel (M10.land ⟨a0, a1, a2, a3, a4, a5, a6, a7, w' + 1, 0⟩ (nonAdj10 8 (fl61 (w' + 1))))
              (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 8 (fl61 (w' + 1))) := by
          cases hna : nonAdj10 8 (fl61 (w' + 1))
          simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
          rfl
        rw [hpe]; exact hsp
      | zero =>
        cases a7 with
        | succ w' =>
          obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha7
          have hv : (M10.mk a0 a1 a2 a3 a4 a5 a6 (w' + 1) 0 0).testBit (61 * 7 + fl61 (w' + 1)) = true := by
            unfold M10.testBit; rw [show (61 * 7 + fl61 (w' + 1)) / 61 = 7 by omega,
                                    show (61 * 7 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
          have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 7 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
          have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, a1, a2, a3, a4, a5, a6, w' + 1, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
              peel10 nonAdj10 fuel (M10.land ⟨a0, a1, a2, a3, a4, a5, a6, w' + 1, 0, 0⟩ (nonAdj10 7 (fl61 (w' + 1))))
                (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 7 (fl61 (w' + 1))) := by
            cases hna : nonAdj10 7 (fl61 (w' + 1))
            simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
            rfl
          rw [hpe]; exact hsp
        | zero =>
          cases a6 with
          | succ w' =>
            obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha6
            have hv : (M10.mk a0 a1 a2 a3 a4 a5 (w' + 1) 0 0 0).testBit (61 * 6 + fl61 (w' + 1)) = true := by
              unfold M10.testBit; rw [show (61 * 6 + fl61 (w' + 1)) / 61 = 6 by omega,
                                      show (61 * 6 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
            have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 6 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
            have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, a1, a2, a3, a4, a5, w' + 1, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
                peel10 nonAdj10 fuel (M10.land ⟨a0, a1, a2, a3, a4, a5, w' + 1, 0, 0, 0⟩ (nonAdj10 6 (fl61 (w' + 1))))
                  (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 6 (fl61 (w' + 1))) := by
              cases hna : nonAdj10 6 (fl61 (w' + 1))
              simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
              rfl
            rw [hpe]; exact hsp
          | zero =>
            cases a5 with
            | succ w' =>
              obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha5
              have hv : (M10.mk a0 a1 a2 a3 a4 (w' + 1) 0 0 0 0).testBit (61 * 5 + fl61 (w' + 1)) = true := by
                unfold M10.testBit; rw [show (61 * 5 + fl61 (w' + 1)) / 61 = 5 by omega,
                                        show (61 * 5 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
              have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 5 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
              have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, a1, a2, a3, a4, w' + 1, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
                  peel10 nonAdj10 fuel (M10.land ⟨a0, a1, a2, a3, a4, w' + 1, 0, 0, 0, 0⟩ (nonAdj10 5 (fl61 (w' + 1))))
                    (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 5 (fl61 (w' + 1))) := by
                cases hna : nonAdj10 5 (fl61 (w' + 1))
                simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
                rfl
              rw [hpe]; exact hsp
            | zero =>
              cases a4 with
              | succ w' =>
                obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha4
                have hv : (M10.mk a0 a1 a2 a3 (w' + 1) 0 0 0 0 0).testBit (61 * 4 + fl61 (w' + 1)) = true := by
                  unfold M10.testBit; rw [show (61 * 4 + fl61 (w' + 1)) / 61 = 4 by omega,
                                          show (61 * 4 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 4 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
                have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, a1, a2, a3, w' + 1, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
                    peel10 nonAdj10 fuel (M10.land ⟨a0, a1, a2, a3, w' + 1, 0, 0, 0, 0, 0⟩ (nonAdj10 4 (fl61 (w' + 1))))
                      (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 4 (fl61 (w' + 1))) := by
                  cases hna : nonAdj10 4 (fl61 (w' + 1))
                  simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
                  rfl
                rw [hpe]; exact hsp
              | zero =>
                cases a3 with
                | succ w' =>
                  obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha3
                  have hv : (M10.mk a0 a1 a2 (w' + 1) 0 0 0 0 0 0).testBit (61 * 3 + fl61 (w' + 1)) = true := by
                    unfold M10.testBit; rw [show (61 * 3 + fl61 (w' + 1)) / 61 = 3 by omega,
                                            show (61 * 3 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                  have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 3 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
                  have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, a1, a2, w' + 1, 0, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
                      peel10 nonAdj10 fuel (M10.land ⟨a0, a1, a2, w' + 1, 0, 0, 0, 0, 0, 0⟩ (nonAdj10 3 (fl61 (w' + 1))))
                        (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 3 (fl61 (w' + 1))) := by
                    cases hna : nonAdj10 3 (fl61 (w' + 1))
                    simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
                    rfl
                  rw [hpe]; exact hsp
                | zero =>
                  cases a2 with
                  | succ w' =>
                    obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha2
                    have hv : (M10.mk a0 a1 (w' + 1) 0 0 0 0 0 0 0).testBit (61 * 2 + fl61 (w' + 1)) = true := by
                      unfold M10.testBit; rw [show (61 * 2 + fl61 (w' + 1)) / 61 = 2 by omega,
                                              show (61 * 2 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                    have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 2 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
                    have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, a1, w' + 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
                        peel10 nonAdj10 fuel (M10.land ⟨a0, a1, w' + 1, 0, 0, 0, 0, 0, 0, 0⟩ (nonAdj10 2 (fl61 (w' + 1))))
                          (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 2 (fl61 (w' + 1))) := by
                      cases hna : nonAdj10 2 (fl61 (w' + 1))
                      simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
                      rfl
                    rw [hpe]; exact hsp
                  | zero =>
                    cases a1 with
                    | succ w' =>
                      obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha1
                      have hv : (M10.mk a0 (w' + 1) 0 0 0 0 0 0 0 0).testBit (61 * 1 + fl61 (w' + 1)) = true := by
                        unfold M10.testBit; rw [show (61 * 1 + fl61 (w' + 1)) / 61 = 1 by omega,
                                                show (61 * 1 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                      have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 1 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
                      have hpe : peel10 nonAdj10 (fuel + 1) ⟨a0, w' + 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
                          peel10 nonAdj10 fuel (M10.land ⟨a0, w' + 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ (nonAdj10 1 (fl61 (w' + 1))))
                            (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 1 (fl61 (w' + 1))) := by
                        cases hna : nonAdj10 1 (fl61 (w' + 1))
                        simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
                        rfl
                      rw [hpe]; exact hsp
                    | zero =>
                      cases a0 with
                      | succ w' =>
                        obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') ha0
                        have hv : (M10.mk (w' + 1) 0 0 0 0 0 0 0 0 0).testBit (61 * 0 + fl61 (w' + 1)) = true := by
                          unfold M10.testBit; rw [show (61 * 0 + fl61 (w' + 1)) / 61 = 0 by omega,
                                                  show (61 * 0 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                        have hsp := peel10_step_spec adj10 nonAdj10 hnon hsym fuel _ _ 0 (fl61 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
                        have hpe : peel10 nonAdj10 (fuel + 1) ⟨w' + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ =
                            peel10 nonAdj10 fuel (M10.land ⟨w' + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (nonAdj10 0 (fl61 (w' + 1))))
                              (M10.clearAt ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ 0 (fl61 (w' + 1))) := by
                          cases hna : nonAdj10 0 (fl61 (w' + 1))
                          simp only [peel10, forceN_eq, M10.land, M10.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
                          rfl
                        rw [hpe]; exact hsp
                      | zero =>
                        have hpeel : peel10 nonAdj10 (fuel + 1) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ = ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := rfl
                        rw [hpeel]
                        exact ⟨hr_bd, fun _ hx => hx, fun _ h1 h2 => (by rw [h1] at h2; cases h2),
                          fun _ _ _ h1 h2 _ _ => (by rw [h1] at h2; cases h2)⟩

theorem greedy10_props (adj10 nonAdj10 : Nat → Nat → M10)
    (hnon : ∀ a b w, a < 10 → b < 61 → (nonAdj10 a b).testBit w = true →
      61 * a + b ≠ w ∧ (adj10 a b).testBit w = false)
    (hsym : ∀ u w, u < 610 → w < 610 →
      (adj10 (u / 61) (u % 61)).testBit w = (adj10 (w / 61) (w % 61)).testBit u) :
    ∀ (c : Nat) (rem : M10), rem.bounded →
      (greedy10 nonAdj10 c rem).bounded ∧
      (∀ x, (greedy10 nonAdj10 c rem).testBit x = true → rem.testBit x = true) ∧
      (∀ f : Fin (c + 1) → Nat,
        (∀ i, rem.testBit (f i) = true) →
        (∀ i, (greedy10 nonAdj10 c rem).testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj10 (f i / 61) (f i % 61)).testBit (f j) = true) →
        False)
  | 0, rem, hbd => by
    refine ⟨hbd, fun _ hx => hx, fun f hf hnot _ _ => ?_⟩
    simp only [greedy10] at hnot
    have h1 := hf ⟨0, Nat.zero_lt_succ 0⟩
    have h2 := hnot ⟨0, Nat.zero_lt_succ 0⟩
    rw [h1] at h2; cases h2
  | c + 1, rem, hbd => by
    obtain ⟨hp_bd, hp_sub, _, hp_ind⟩ := peel10_sound adj10 nonAdj10 hnon hsym 16 rem rem hbd hbd (fun _ hx => hx)
    simp only [greedy10, M10.force_eq]
    cases hz : (peel10 nonAdj10 16 rem rem).isZero with
    | true =>
      have hz_bd : M10.bounded ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := ⟨Nat.two_pow_pos 61, Nat.two_pow_pos 61, Nat.two_pow_pos 61, Nat.two_pow_pos 61, Nat.two_pow_pos 61, Nat.two_pow_pos 61, Nat.two_pow_pos 61, Nat.two_pow_pos 61, Nat.two_pow_pos 61, Nat.two_pow_pos 61⟩
      refine ⟨hz_bd, fun x hx => (by rw [M10.isZero_testBit _ rfl] at hx; cases hx), ?_⟩
      intro f hf _ hinj hadj
      let i0 : Fin (c + 2) := ⟨0, Nat.zero_lt_succ _⟩
      let i1 : Fin (c + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
      have hne : i0 ≠ i1 := fun h => by have hv := congrArg Fin.val h; simp [i0, i1] at hv
      have h1 := hadj i0 i1 hne
      have h0 := hp_ind (f i0) (f i1) (hinj i0 i1 hne) (hf i0) (M10.isZero_testBit _ hz _)
        (hf i1) (M10.isZero_testBit _ hz _)
      rw [h0] at h1; cases h1
    | false =>
      obtain ⟨hg_bd, hg_sub, hg_no⟩ := greedy10_props adj10 nonAdj10 hnon hsym c (peel10 nonAdj10 16 rem rem) hp_bd
      refine ⟨hg_bd, fun x hx => hp_sub x (hg_sub x hx), fun f hf hnot hinj hadj => ?_⟩
      by_cases hex : ∃ i0 : Fin (c + 2), (peel10 nonAdj10 16 rem rem).testBit (f i0) = false
      · obtain ⟨i0, hi0⟩ := hex
        refine hg_no (fun j => f (fSkip (c + 1) i0 j)) ?_ (fun j => hnot (fSkip (c + 1) i0 j)) ?_ ?_
        · intro j
          cases htb : (peel10 nonAdj10 16 rem rem).testBit (f (fSkip (c + 1) i0 j)) with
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
          cases htb : (peel10 nonAdj10 16 rem rem).testBit (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) with
          | true => rfl
          | false => exact absurd ⟨_, htb⟩ hex
        · intro a b hab heq
          exact hinj _ _ (fun h => hab (Fin.ext (Fin.mk.inj h))) heq
        · intro a b hab
          exact hadj _ _ (fun h => hab (Fin.ext (Fin.mk.inj h)))

theorem noCliqueM10_branch (adj10 : Nat → Nat → M10) (k blk b : Nat) (m : M10)
    (hblk : blk < 10) (hb : b < 61) (hv : m.testBit (61 * blk + b) = true)
    (h1 : NoCliqueM10 adj10 k (M10.land (m.clearAt blk b) (adj10 blk b)))
    (h2 : NoCliqueM10 adj10 (k + 1) (m.clearAt blk b)) :
    NoCliqueM10 adj10 (k + 1) m := by
  intro f hf hinj hadj
  by_cases hex : ∃ i0 : Fin (k + 1), f i0 = 61 * blk + b
  · obtain ⟨i0, hi0⟩ := hex
    refine h1 (fun j => f (fSkip k i0 j)) ?_ ?_ ?_
    · intro j
      have hne := fSkip_ne k i0 j
      have hfv : f (fSkip k i0 j) ≠ 61 * blk + b := by rw [← hi0]; exact hinj _ _ hne
      rw [M10.land_testBit, M10.clearAt_testBit m blk b _ hblk hb hv]
      have hja : (adj10 blk b).testBit (f (fSkip k i0 j)) = true := by
        have ha := hadj i0 (fSkip k i0 j) hne.symm
        rw [hi0, show (61 * blk + b) / 61 = blk by omega, show (61 * blk + b) % 61 = b by omega] at ha
        exact ha
      simp [hf _, hfv, hja]
    · intro a b hab heq
      exact hab (fSkip_inj k i0 (Decidable.byContradiction fun h => hinj _ _ h heq))
    · intro a b hab
      exact hadj _ _ (fun h => hab (fSkip_inj k i0 h))
  · refine h2 f ?_ hinj hadj
    intro i
    have hne : f i ≠ 61 * blk + b := fun heq => hex ⟨i, heq⟩
    rw [M10.clearAt_testBit m blk b _ hblk hb hv]
    simp [hf i, hne]

private theorem branchLoop10_step (adj10 : Nat → Nat → M10) (sub : M10 → Bool) (k n blk b : Nat) (m rem : M10)
    (hm_bd : m.bounded) (hr_bd : rem.bounded)
    (hblk : blk < 10) (hb : b < 61)
    (hvr : rem.testBit (61 * blk + b) = true)
    (hsub_m : ∀ x, rem.testBit x = true → m.testBit x = true)
    (hbase : ∀ f : Fin (k + 1) → Nat,
      (∀ i, m.testBit (f i) = true) → (∀ i, rem.testBit (f i) = false) →
      (∀ i j, i ≠ j → f i ≠ f j) →
      (∀ i j, i ≠ j → (adj10 (f i / 61) (f i % 61)).testBit (f j) = true) → False)
    (hsub_ok : ∀ m', m'.bounded → sub m' = true → NoCliqueM10 adj10 k m')
    (ih : ∀ m' rem', m'.bounded → rem'.bounded →
      (∀ x, rem'.testBit x = true → m'.testBit x = true) →
      (∀ f : Fin (k + 1) → Nat,
        (∀ i, m'.testBit (f i) = true) → (∀ i, rem'.testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj10 (f i / 61) (f i % 61)).testBit (f j) = true) → False) →
      branchLoop10 adj10 sub n m' rem' = true → NoCliqueM10 adj10 (k + 1) m')
    (h : Bool.casesOn (sub (M10.land (m.clearAt blk b) (adj10 blk b))) false
          (branchLoop10 adj10 sub n (m.clearAt blk b) (rem.clearAt blk b)) = true) :
    NoCliqueM10 adj10 (k + 1) m := by
  have hvm : m.testBit (61 * blk + b) = true := hsub_m _ hvr
  have hm'_bd : (m.clearAt blk b).bounded := M10.clearAt_bounded m blk b hm_bd hblk hvm hb
  have hr'_bd : (rem.clearAt blk b).bounded := M10.clearAt_bounded rem blk b hr_bd hblk hvr hb
  cases h1 : sub (M10.land (m.clearAt blk b) (adj10 blk b)) with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    have hno1 := hsub_ok _ (M10.land_bounded_left _ _ hm'_bd) h1
    have hsub' : ∀ x, (rem.clearAt blk b).testBit x = true → (m.clearAt blk b).testBit x = true := by
      intro x hx
      rw [M10.clearAt_testBit rem blk b x hblk hb hvr, Bool.and_eq_true] at hx
      rw [M10.clearAt_testBit m blk b x hblk hb hvm, Bool.and_eq_true]
      exact ⟨hsub_m x hx.1, hx.2⟩
    have hbase' : ∀ f : Fin (k + 1) → Nat,
        (∀ i, (m.clearAt blk b).testBit (f i) = true) →
        (∀ i, (rem.clearAt blk b).testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj10 (f i / 61) (f i % 61)).testBit (f j) = true) → False := by
      intro f hf hnot hinj hadj
      refine hbase f ?_ ?_ hinj hadj
      · intro i
        have hi := hf i
        rw [M10.clearAt_testBit m blk b _ hblk hb hvm, Bool.and_eq_true] at hi
        exact hi.1
      · intro i
        have hi := hf i
        rw [M10.clearAt_testBit m blk b _ hblk hb hvm, Bool.and_eq_true] at hi
        have hni := hnot i
        rw [M10.clearAt_testBit rem blk b _ hblk hb hvr, hi.2, Bool.and_true] at hni
        exact hni
    have hno2 := ih _ _ hm'_bd hr'_bd hsub' hbase' h
    exact noCliqueM10_branch adj10 k blk b m hblk hb hvm hno1 hno2

theorem branchLoop10_sound (adj10 : Nat → Nat → M10) (sub : M10 → Bool) (k : Nat)
    (hsub_ok : ∀ m', m'.bounded → sub m' = true → NoCliqueM10 adj10 k m') :
    ∀ (n : Nat) (m rem : M10),
      m.bounded → rem.bounded →
      (∀ x, rem.testBit x = true → m.testBit x = true) →
      (∀ f : Fin (k + 1) → Nat,
        (∀ i, m.testBit (f i) = true) → (∀ i, rem.testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj10 (f i / 61) (f i % 61)).testBit (f j) = true) → False) →
      branchLoop10 adj10 sub n m rem = true →
      NoCliqueM10 adj10 (k + 1) m
  | 0, m, rem, _, _, _, hbase, h => by
    simp only [branchLoop10] at h
    exact fun f hf hinj hadj => hbase f hf (fun i => M10.isZero_testBit rem h (f i)) hinj hadj
  | n + 1, m, rem, hm_bd, hr_bd, hsub_m, hbase, h => by
    have ih := branchLoop10_sound adj10 sub k hsub_ok n
    simp only [branchLoop10, M10.force_eq] at h
    cases rem with
    | mk g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
      rcases hr_bd with ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
      cases g9 with
      | succ w' =>
        obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg9
        have hvr : (M10.mk g0 g1 g2 g3 g4 g5 g6 g7 g8 (w' + 1)).testBit (61 * 9 + fl61 (w' + 1)) = true := by
          unfold M10.testBit; rw [show (61 * 9 + fl61 (w' + 1)) / 61 = 9 by omega,
                                  show (61 * 9 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
        cases m; simp only [forceN_eq] at h
        exact branchLoop10_step adj10 sub k n 9 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
          (by omega) hblt hvr hsub_m hbase hsub_ok ih h
      | zero =>
        cases g8 with
        | succ w' =>
          obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg8
          have hvr : (M10.mk g0 g1 g2 g3 g4 g5 g6 g7 (w' + 1) 0).testBit (61 * 8 + fl61 (w' + 1)) = true := by
            unfold M10.testBit; rw [show (61 * 8 + fl61 (w' + 1)) / 61 = 8 by omega,
                                    show (61 * 8 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
          cases m; simp only [forceN_eq] at h
          exact branchLoop10_step adj10 sub k n 8 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
            (by omega) hblt hvr hsub_m hbase hsub_ok ih h
        | zero =>
          cases g7 with
          | succ w' =>
            obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg7
            have hvr : (M10.mk g0 g1 g2 g3 g4 g5 g6 (w' + 1) 0 0).testBit (61 * 7 + fl61 (w' + 1)) = true := by
              unfold M10.testBit; rw [show (61 * 7 + fl61 (w' + 1)) / 61 = 7 by omega,
                                      show (61 * 7 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
            cases m; simp only [forceN_eq] at h
            exact branchLoop10_step adj10 sub k n 7 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
              (by omega) hblt hvr hsub_m hbase hsub_ok ih h
          | zero =>
            cases g6 with
            | succ w' =>
              obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg6
              have hvr : (M10.mk g0 g1 g2 g3 g4 g5 (w' + 1) 0 0 0).testBit (61 * 6 + fl61 (w' + 1)) = true := by
                unfold M10.testBit; rw [show (61 * 6 + fl61 (w' + 1)) / 61 = 6 by omega,
                                        show (61 * 6 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
              cases m; simp only [forceN_eq] at h
              exact branchLoop10_step adj10 sub k n 6 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
                (by omega) hblt hvr hsub_m hbase hsub_ok ih h
            | zero =>
              cases g5 with
              | succ w' =>
                obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg5
                have hvr : (M10.mk g0 g1 g2 g3 g4 (w' + 1) 0 0 0 0).testBit (61 * 5 + fl61 (w' + 1)) = true := by
                  unfold M10.testBit; rw [show (61 * 5 + fl61 (w' + 1)) / 61 = 5 by omega,
                                          show (61 * 5 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                cases m; simp only [forceN_eq] at h
                exact branchLoop10_step adj10 sub k n 5 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
                  (by omega) hblt hvr hsub_m hbase hsub_ok ih h
              | zero =>
                cases g4 with
                | succ w' =>
                  obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg4
                  have hvr : (M10.mk g0 g1 g2 g3 (w' + 1) 0 0 0 0 0).testBit (61 * 4 + fl61 (w' + 1)) = true := by
                    unfold M10.testBit; rw [show (61 * 4 + fl61 (w' + 1)) / 61 = 4 by omega,
                                            show (61 * 4 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                  cases m; simp only [forceN_eq] at h
                  exact branchLoop10_step adj10 sub k n 4 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
                    (by omega) hblt hvr hsub_m hbase hsub_ok ih h
                | zero =>
                  cases g3 with
                  | succ w' =>
                    obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg3
                    have hvr : (M10.mk g0 g1 g2 (w' + 1) 0 0 0 0 0 0).testBit (61 * 3 + fl61 (w' + 1)) = true := by
                      unfold M10.testBit; rw [show (61 * 3 + fl61 (w' + 1)) / 61 = 3 by omega,
                                              show (61 * 3 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                    cases m; simp only [forceN_eq] at h
                    exact branchLoop10_step adj10 sub k n 3 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
                      (by omega) hblt hvr hsub_m hbase hsub_ok ih h
                  | zero =>
                    cases g2 with
                    | succ w' =>
                      obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg2
                      have hvr : (M10.mk g0 g1 (w' + 1) 0 0 0 0 0 0 0).testBit (61 * 2 + fl61 (w' + 1)) = true := by
                        unfold M10.testBit; rw [show (61 * 2 + fl61 (w' + 1)) / 61 = 2 by omega,
                                                show (61 * 2 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                      cases m; simp only [forceN_eq] at h
                      exact branchLoop10_step adj10 sub k n 2 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
                        (by omega) hblt hvr hsub_m hbase hsub_ok ih h
                    | zero =>
                      cases g1 with
                      | succ w' =>
                        obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg1
                        have hvr : (M10.mk g0 (w' + 1) 0 0 0 0 0 0 0 0).testBit (61 * 1 + fl61 (w' + 1)) = true := by
                          unfold M10.testBit; rw [show (61 * 1 + fl61 (w' + 1)) / 61 = 1 by omega,
                                                  show (61 * 1 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                        cases m; simp only [forceN_eq] at h
                        exact branchLoop10_step adj10 sub k n 1 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
                          (by omega) hblt hvr hsub_m hbase hsub_ok ih h
                      | zero =>
                        cases g0 with
                        | succ w' =>
                          obtain ⟨htb, hblt⟩ := fl61_spec (w' + 1) (Nat.succ_pos w') hg0
                          have hvr : (M10.mk (w' + 1) 0 0 0 0 0 0 0 0 0).testBit (61 * 0 + fl61 (w' + 1)) = true := by
                            unfold M10.testBit; rw [show (61 * 0 + fl61 (w' + 1)) / 61 = 0 by omega,
                                                    show (61 * 0 + fl61 (w' + 1)) % 61 = fl61 (w' + 1) by omega]; exact htb
                          cases m; simp only [forceN_eq] at h
                          exact branchLoop10_step adj10 sub k n 0 (fl61 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩
                            (by omega) hblt hvr hsub_m hbase hsub_ok ih h
                        | zero =>
                          exact fun f hf hinj hadj =>
                            hbase f hf (fun i => M10.isZero_testBit ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ rfl (f i)) hinj hadj

theorem checkAuto10_sound (adj10 nonAdj10 : Nat → Nat → M10)
    (hnon : ∀ a b w, a < 10 → b < 61 → (nonAdj10 a b).testBit w = true →
      61 * a + b ≠ w ∧ (adj10 a b).testBit w = false)
    (hsym : ∀ u w, u < 610 → w < 610 →
      (adj10 (u / 61) (u % 61)).testBit w = (adj10 (w / 61) (w % 61)).testBit u) :
    ∀ (k : Nat) (m : M10),
      m.bounded → checkAuto10 adj10 nonAdj10 k m = true → NoCliqueM10 adj10 k m
  | 0, _, _, h => by simp [checkAuto10] at h
  | 1, m, _, h => fun f hf _ _ => by
      simp only [checkAuto10] at h
      have h0 := hf ⟨0, Nat.zero_lt_succ 0⟩
      rw [M10.isZero_testBit m h] at h0; cases h0
  | k'' + 2, m, hm_bd, h => by
    have ih := checkAuto10_sound adj10 nonAdj10 hnon hsym (k'' + 1)
    simp only [checkAuto10, M10.force_eq] at h
    cases hmz : m.isZero with
    | true =>
      intro f hf _ _
      have h0 := hf ⟨0, Nat.zero_lt_succ _⟩
      rw [M10.isZero_testBit m hmz] at h0; cases h0
    | false =>
      rw [hmz] at h
      obtain ⟨hg_bd, hg_sub, hg_no⟩ := greedy10_props adj10 nonAdj10 hnon hsym (k'' + 1) m hm_bd
      exact branchLoop10_sound adj10 (checkAuto10 adj10 nonAdj10 (k'' + 1)) (k'' + 1) ih
        610 m (greedy10 nonAdj10 (k'' + 1) m) hm_bd hg_bd hg_sub hg_no h

/-! ### Memory-Bounded Chunked Top-Level Branching (`branchLoop10_chunk`) -/

def M10.subMask (a b : M10) : M10 :=
  M10.land a ⟨Nat.xor mask61 b.b0, Nat.xor mask61 b.b1, Nat.xor mask61 b.b2, Nat.xor mask61 b.b3, Nat.xor mask61 b.b4,
              Nat.xor mask61 b.b5, Nat.xor mask61 b.b6, Nat.xor mask61 b.b7, Nat.xor mask61 b.b8, Nat.xor mask61 b.b9⟩

theorem M10.subMask_bounded (a b : M10) (ha : a.bounded) : (a.subMask b).bounded :=
  M10.land_bounded_left a _ ha

theorem M10.subMask_testBit (a b : M10) (v : Nat) :
    (a.subMask b).testBit v = (a.testBit v && !(b.testBit v)) := by
  unfold M10.subMask
  rw [M10.land_testBit]
  unfold M10.testBit
  have hlt : v % 61 < 61 := Nat.mod_lt v (by omega)
  split <;> simp [Nat.testBit_xor, mask61_testBit, hlt]

theorem M10.subset_of_subMask_isZero (r m : M10) (h : (r.subMask m).isZero = true) :
    ∀ x, r.testBit x = true → m.testBit x = true := by
  intro x hx
  have hz := M10.isZero_testBit (r.subMask m) h x
  rw [M10.subMask_testBit, hx, Bool.true_and] at hz
  cases hmx : m.testBit x with
  | true => rfl
  | false => rw [hmx] at hz; cases hz

theorem branchLoop10_chunk (adj10 nonAdj10 : Nat → Nat → M10)
    (hnon : ∀ a b w, a < 10 → b < 61 → (nonAdj10 a b).testBit w = true →
      61 * a + b ≠ w ∧ (adj10 a b).testBit w = false)
    (hsym : ∀ u w, u < 610 → w < 610 →
      (adj10 (u / 61) (u % 61)).testBit w = (adj10 (w / 61) (w % 61)).testBit u)
    (k : Nat) (m r : M10)
    (hm_bd : m.bounded) (hr_bd : r.bounded)
    (hsub : (r.subMask m).isZero = true)
    (hcheck : branchLoop10 adj10 (checkAuto10 adj10 nonAdj10 k) 610 m r = true)
    (hrest : NoCliqueM10 adj10 (k + 1) (m.subMask r)) :
    NoCliqueM10 adj10 (k + 1) m :=
  branchLoop10_sound adj10 (checkAuto10 adj10 nonAdj10 k) k
    (checkAuto10_sound adj10 nonAdj10 hnon hsym k)
    610 m r hm_bd hr_bd (M10.subset_of_subMask_isZero r m hsub)
    (fun f hf hnot hinj hadj =>
      hrest f (fun i => by rw [M10.subMask_testBit]; simp [hf i, hnot i]) hinj hadj)
    hcheck

theorem noCliqueM10_subMask_greedy (adj10 nonAdj10 : Nat → Nat → M10)
    (hnon : ∀ a b w, a < 10 → b < 61 → (nonAdj10 a b).testBit w = true →
      61 * a + b ≠ w ∧ (adj10 a b).testBit w = false)
    (hsym : ∀ u w, u < 610 → w < 610 →
      (adj10 (u / 61) (u % 61)).testBit w = (adj10 (w / 61) (w % 61)).testBit u)
    (k : Nat) (m : M10) (hm_bd : m.bounded) :
    NoCliqueM10 adj10 (k + 1) (m.subMask (greedy10 nonAdj10 k m)) := by
  obtain ⟨_, _, hg_no⟩ := greedy10_props adj10 nonAdj10 hnon hsym k m hm_bd
  intro f hf hinj hadj
  refine hg_no f ?_ ?_ hinj hadj
  · intro i; have h := hf i; rw [M10.subMask_testBit, Bool.and_eq_true] at h; exact h.1
  · intro i; have h := hf i; rw [M10.subMask_testBit, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

end LeapsInBounds.Proofs.Ramsey715.Core
