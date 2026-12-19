/-!
# Ramsey513.Core — Pure-Kernel 4×60-Bit Zero-Certificate Clique Checker (`checkAuto4`)

Proves soundness of the zero-certificate greedy-coloring branch-and-bound checker `checkAuto4`
over 4×60-bit block-aligned masks (`M4`, where every 60-bit word is an unboxed scalar in Lean 4),
together with chunked vertex-peel splitting (`checkPeelChunk4_sound`).
Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace LeapsInBounds.Proofs.Ramsey513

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

/-! ### 4×60-Bit Block-Aligned Bitmasks (`M4`) -/

/-- Four 60-bit unboxed words representing a 240-bit vertex subset (`v = 60*blk + b`). -/
structure M4 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat

def mask60 : Nat := 0xfffffffffffffff

theorem mask60_eq : mask60 = 2 ^ 60 - 1 := by rfl
theorem mask60_lt : mask60 < 2 ^ 60 := by decide

theorem mask60_testBit (k : Nat) : mask60.testBit k = decide (k < 60) := by
  rw [mask60_eq]; exact Nat.testBit_two_pow_sub_one 60 k

@[inline] def forceN {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn n (f 0) (fun n' => f (Nat.succ n'))

theorem forceN_eq {α : Type} (n : Nat) (f : Nat → α) : forceN n f = f n := by
  cases n <;> rfl

def M4.testBit (m : M4) (v : Nat) : Bool :=
  match v / 60 with
  | 0 => m.b0.testBit (v % 60)
  | 1 => m.b1.testBit (v % 60)
  | 2 => m.b2.testBit (v % 60)
  | 3 => m.b3.testBit (v % 60)
  | _ => false

def M4.bounded (m : M4) : Prop :=
  m.b0 < 2 ^ 60 ∧ m.b1 < 2 ^ 60 ∧ m.b2 < 2 ^ 60 ∧ m.b3 < 2 ^ 60

def M4.land (a b : M4) : M4 :=
  M4.casesOn a fun a0 a1 a2 a3 =>
  M4.casesOn b fun b0 b1 b2 b3 =>
    ⟨Nat.land a0 b0, Nat.land a1 b1, Nat.land a2 b2, Nat.land a3 b3⟩

def M4.isZero (a : M4) : Bool :=
  M4.casesOn a fun b0 b1 b2 b3 =>
    Nat.casesOn b3
      (Nat.casesOn b2
        (Nat.casesOn b1 (Nat.casesOn b0 true fun _ => false) fun _ => false)
        fun _ => false)
      fun _ => false

def M4.force {α : Type} (m : M4) (f : M4 → α) : α :=
  M4.casesOn m fun b0 b1 b2 b3 =>
    forceN b0 fun v0 => forceN b1 fun v1 => forceN b2 fun v2 => forceN b3 fun v3 =>
      f ⟨v0, v1, v2, v3⟩

def M4.clearAt (m : M4) (blk b : Nat) : M4 :=
  match blk with
  | 0 => ⟨Nat.xor m.b0 (Nat.shiftLeft 1 b), m.b1, m.b2, m.b3⟩
  | 1 => ⟨m.b0, Nat.xor m.b1 (Nat.shiftLeft 1 b), m.b2, m.b3⟩
  | 2 => ⟨m.b0, m.b1, Nat.xor m.b2 (Nat.shiftLeft 1 b), m.b3⟩
  | _ => ⟨m.b0, m.b1, m.b2, Nat.xor m.b3 (Nat.shiftLeft 1 b)⟩

theorem M4.force_eq {α : Type} (m : M4) (f : M4 → α) : M4.force m f = f m := by
  cases m with
  | mk b0 b1 b2 b3 => simp only [M4.force, forceN_eq]

theorem M4.testBit_lt240 (m : M4) (v : Nat) (h : m.testBit v = true) : v < 240 := by
  unfold M4.testBit at h
  split at h <;> first | omega | cases h

theorem M4.land_testBit (a b : M4) (v : Nat) :
    (M4.land a b).testBit v = (a.testBit v && b.testBit v) := by
  cases a; cases b
  unfold M4.testBit M4.land
  split <;> first | exact Nat.testBit_and _ _ _ | rfl

theorem M4.land_bounded_left (a b : M4) (ha : a.bounded) : (M4.land a b).bounded := by
  cases a; cases b
  rcases ha with ⟨h0, h1, h2, h3⟩
  exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left h0,
         Nat.lt_of_le_of_lt Nat.and_le_left h1,
         Nat.lt_of_le_of_lt Nat.and_le_left h2,
         Nat.lt_of_le_of_lt Nat.and_le_left h3⟩

theorem M4.isZero_iff (m : M4) :
    m.isZero = true ↔ (m.b0 = 0 ∧ m.b1 = 0 ∧ m.b2 = 0 ∧ m.b3 = 0) := by
  cases m with
  | mk b0 b1 b2 b3 =>
    unfold M4.isZero
    cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;>
      first
      | exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
      | exact ⟨fun h => (by cases h), fun ⟨h0, h1, h2, h3⟩ => by dsimp only at h0 h1 h2 h3; omega⟩

theorem M4.isZero_testBit (m : M4) (h : m.isZero = true) (v : Nat) : m.testBit v = false := by
  rcases (M4.isZero_iff m).mp h with ⟨h0, h1, h2, h3⟩
  unfold M4.testBit
  split <;> simp [h0, h1, h2, h3, Nat.zero_testBit]

theorem M4.clearAt_bounded (m : M4) (blk b : Nat) (hm : m.bounded)
    (hblk : blk < 4) (hv : m.testBit (60 * blk + b) = true) (hb : b < 60) :
    (m.clearAt blk b).bounded := by
  rcases hm with ⟨h0, h1, h2, h3⟩
  unfold M4.testBit at hv
  have hd : (60 * blk + b) / 60 = blk := by omega
  have hr : (60 * blk + b) % 60 = b := by omega
  rw [hd, hr] at hv
  match blk with
  | 0 => exact ⟨clearBit_lt_two_pow 60 _ _ h0 hv, h1, h2, h3⟩
  | 1 => exact ⟨h0, clearBit_lt_two_pow 60 _ _ h1 hv, h2, h3⟩
  | 2 => exact ⟨h0, h1, clearBit_lt_two_pow 60 _ _ h2 hv, h3⟩
  | 3 => exact ⟨h0, h1, h2, clearBit_lt_two_pow 60 _ _ h3 hv⟩
  | _ + 4 => omega

theorem M4.clearAt_testBit (m : M4) (blk b x : Nat)
    (hblk : blk < 4) (hb : b < 60) (hv : m.testBit (60 * blk + b) = true) :
    (m.clearAt blk b).testBit x = (m.testBit x && decide (x ≠ 60 * blk + b)) := by
  unfold M4.testBit at hv ⊢
  have hd : (60 * blk + b) / 60 = blk := by omega
  have hr : (60 * blk + b) % 60 = b := by omega
  rw [hd, hr] at hv
  if hxblk : x / 60 = blk then
    have hiff : x ≠ 60 * blk + b ↔ x % 60 ≠ b := by omega
    have hdec : decide (x ≠ 60 * blk + b) = decide (x % 60 ≠ b) := by
      by_cases h : x % 60 ≠ b
      · simp [h, hiff.mpr h]
      · simp [h, show ¬ (x ≠ 60 * blk + b) from fun hc => h (hiff.mp hc)]
    rw [hxblk, hdec]
    match blk with
    | 0 => exact testBit_clearBit m.b0 b (x % 60) hv
    | 1 => exact testBit_clearBit m.b1 b (x % 60) hv
    | 2 => exact testBit_clearBit m.b2 b (x % 60) hv
    | 3 => exact testBit_clearBit m.b3 b (x % 60) hv
    | _ + 4 => omega
  else
    have hne : x ≠ 60 * blk + b := by omega
    rw [decide_eq_true hne, Bool.and_true]
    match blk with
    | 0 => unfold M4.clearAt; split <;> first | rfl | omega
    | 1 => unfold M4.clearAt; split <;> first | rfl | omega
    | 2 => unfold M4.clearAt; split <;> first | rfl | omega
    | 3 => unfold M4.clearAt; split <;> first | rfl | omega
    | _ + 4 => omega

/-- No `k`-clique exists inside `m : M4` with respect to block-indexed adjacency `adj4`. -/
def NoCliqueM4 (adj4 : Nat → Nat → M4) (k : Nat) (m : M4) : Prop :=
  ∀ f : Fin k → Nat,
    (∀ i : Fin k, m.testBit (f i) = true) →
    (∀ i j : Fin k, i ≠ j → f i ≠ f j) →
    (∀ i j : Fin k, i ≠ j → (adj4 (f i / 60) (f i % 60)).testBit (f j) = true) →
    False

/-! ### Fast 60-Bit `fl60` (Pure `Nat.casesOn`, Zero `HAdd`) -/

def fl4 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 2)
    (Nat.casesOn (Nat.shiftRight m 1) 0 (fun _ => 1))
    (fun q => Nat.casesOn (Nat.shiftRight (Nat.succ q) 1) 2 (fun _ => 3))

def fl8 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 4) (fl4 m) (fun q => Nat.add 4 (fl4 (Nat.succ q)))

def fl12 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 8) (fl8 m) (fun q => Nat.add 8 (fl4 (Nat.succ q)))

def fl16 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 8) (fl8 m) (fun q => Nat.add 8 (fl8 (Nat.succ q)))

def fl28 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 16) (fl16 m) (fun q => Nat.add 16 (fl12 (Nat.succ q)))

def fl32 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 16) (fl16 m) (fun q => Nat.add 16 (fl16 (Nat.succ q)))

def fl60 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 32) (fl32 m) (fun q => Nat.add 32 (fl28 (Nat.succ q)))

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

theorem fl60_spec (m : Nat) (hm0 : 0 < m) (hm : m < 2 ^ 60) :
    m.testBit (fl60 m) = true ∧ fl60 m < 60 := by
  have h4 : ∀ x, 0 < x → x < 2 ^ 4 → x.testBit (fl4 x) = true ∧ fl4 x < 4 :=
    fun x hx0 hx => fl4_spec ⟨x, hx⟩ hx0
  have h8 : ∀ x, 0 < x → x < 2 ^ 8 → x.testBit (fl8 x) = true ∧ fl8 x < 8 :=
    fun x hx0 hx => fl_step 4 4 fl4 fl4 h4 h4 x hx0 hx
  have h12 : ∀ x, 0 < x → x < 2 ^ 12 → x.testBit (fl12 x) = true ∧ fl12 x < 12 :=
    fun x hx0 hx => fl_step 8 4 fl8 fl4 h8 h4 x hx0 hx
  have h16 : ∀ x, 0 < x → x < 2 ^ 16 → x.testBit (fl16 x) = true ∧ fl16 x < 16 :=
    fun x hx0 hx => fl_step 8 8 fl8 fl8 h8 h8 x hx0 hx
  have h28 : ∀ x, 0 < x → x < 2 ^ 28 → x.testBit (fl28 x) = true ∧ fl28 x < 28 :=
    fun x hx0 hx => fl_step 16 12 fl16 fl12 h16 h12 x hx0 hx
  have h32 : ∀ x, 0 < x → x < 2 ^ 32 → x.testBit (fl32 x) = true ∧ fl32 x < 32 :=
    fun x hx0 hx => fl_step 16 16 fl16 fl16 h16 h16 x hx0 hx
  exact fl_step 32 28 fl32 fl28 h32 h28 m hm0 hm

/-! ### Zero-Certificate Pure-Kernel Checker `checkAuto4` Over `M4` -/

/-- Peel one independent set out of `r` using block-indexed non-adjacency `nonAdj`. -/
def peel4 (nonAdj : Nat → Nat → M4) : Nat → M4 → M4 → M4
  | 0, _, r => r
  | fuel + 1, a, r =>
    M4.casesOn a fun a0 a1 a2 a3 =>
    M4.casesOn r fun r0 r1 r2 r3 =>
      Nat.casesOn a3
        (Nat.casesOn a2
          (Nat.casesOn a1
            (Nat.casesOn a0 ⟨r0, r1, r2, r3⟩ fun w' =>
              forceN (fl60 (Nat.succ w')) fun b =>
                M4.casesOn (nonAdj 0 b) fun n0 _ _ _ =>
                  peel4 nonAdj fuel ⟨Nat.land (Nat.succ w') n0, 0, 0, 0⟩
                    ⟨Nat.xor r0 (Nat.shiftLeft 1 b), r1, r2, r3⟩)
            fun w' =>
              forceN (fl60 (Nat.succ w')) fun b =>
                M4.casesOn (nonAdj 1 b) fun n0 n1 _ _ =>
                  peel4 nonAdj fuel ⟨Nat.land a0 n0, Nat.land (Nat.succ w') n1, 0, 0⟩
                    ⟨r0, Nat.xor r1 (Nat.shiftLeft 1 b), r2, r3⟩)
          fun w' =>
            forceN (fl60 (Nat.succ w')) fun b =>
              M4.casesOn (nonAdj 2 b) fun n0 n1 n2 _ =>
                peel4 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land (Nat.succ w') n2, 0⟩
                  ⟨r0, r1, Nat.xor r2 (Nat.shiftLeft 1 b), r3⟩)
        fun w' =>
          forceN (fl60 (Nat.succ w')) fun b =>
            M4.casesOn (nonAdj 3 b) fun n0 n1 n2 n3 =>
              peel4 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land (Nat.succ w') n3⟩
                ⟨r0, r1, r2, Nat.xor r3 (Nat.shiftLeft 1 b)⟩

/-- Peel up to `c` independent sets from `rem`. -/
def greedy4 (nonAdj : Nat → Nat → M4) : Nat → M4 → M4
  | 0, rem => rem
  | c + 1, rem =>
    M4.force (peel4 nonAdj 16 rem rem) fun r2 =>
      Bool.casesOn r2.isZero (greedy4 nonAdj c r2) ⟨0, 0, 0, 0⟩

/-- Branch over every vertex remaining in `rem`, removing it from `m` and checking `sub` on its neighborhood. -/
def branchLoop4 (adj : Nat → Nat → M4) (sub : M4 → Bool) : Nat → M4 → M4 → Bool
  | 0, _, rem => rem.isZero
  | n + 1, m, rem =>
    M4.force m fun mf =>
    M4.force rem fun rf =>
    M4.casesOn rf fun g0 g1 g2 g3 =>
    M4.casesOn mf fun m0 m1 m2 m3 =>
      Nat.casesOn g3
        (Nat.casesOn g2
          (Nat.casesOn g1
            (Nat.casesOn g0 true fun w' =>
              forceN (fl60 (Nat.succ w')) fun b =>
                let bit := Nat.shiftLeft 1 b
                let m' : M4 := ⟨Nat.xor m0 bit, m1, m2, m3⟩
                Bool.casesOn (sub (M4.land m' (adj 0 b))) false
                  (branchLoop4 adj sub n m' ⟨Nat.xor (Nat.succ w') bit, 0, 0, 0⟩))
            fun w' =>
              forceN (fl60 (Nat.succ w')) fun b =>
                let bit := Nat.shiftLeft 1 b
                let m' : M4 := ⟨m0, Nat.xor m1 bit, m2, m3⟩
                Bool.casesOn (sub (M4.land m' (adj 1 b))) false
                  (branchLoop4 adj sub n m' ⟨g0, Nat.xor (Nat.succ w') bit, 0, 0⟩))
          fun w' =>
            forceN (fl60 (Nat.succ w')) fun b =>
              let bit := Nat.shiftLeft 1 b
              let m' : M4 := ⟨m0, m1, Nat.xor m2 bit, m3⟩
              Bool.casesOn (sub (M4.land m' (adj 2 b))) false
                (branchLoop4 adj sub n m' ⟨g0, g1, Nat.xor (Nat.succ w') bit, 0⟩))
        fun w' =>
          forceN (fl60 (Nat.succ w')) fun b =>
            let bit := Nat.shiftLeft 1 b
            let m' : M4 := ⟨m0, m1, m2, Nat.xor m3 bit⟩
            Bool.casesOn (sub (M4.land m' (adj 3 b))) false
              (branchLoop4 adj sub n m' ⟨g0, g1, g2, Nat.xor (Nat.succ w') bit⟩)

/-- Zero-certificate pure-kernel Tomita color-class checker proving `NoCliqueM4 adj4 k m`. -/
def checkAuto4 (adj nonAdj : Nat → Nat → M4) : Nat → M4 → Bool
  | 0, _ => false
  | 1, m => m.isZero
  | k'' + 2, m =>
    M4.force m fun mf =>
      Bool.casesOn mf.isZero
        (branchLoop4 adj (checkAuto4 adj nonAdj (Nat.succ k'')) 240 mf
          (greedy4 nonAdj (Nat.succ k'') mf))
        true

/-! ### Soundness Proofs for `peel4`, `greedy4`, `checkAuto4`, and `checkPeelChunk4` -/

private theorem peel4_step_spec (adj4 nonAdj4 : Nat → Nat → M4)
    (hnon : ∀ a b w, a < 4 → b < 60 → (nonAdj4 a b).testBit w = true →
      60 * a + b ≠ w ∧ (adj4 a b).testBit w = false)
    (hsym : ∀ u w, u < 240 → w < 240 →
      (adj4 (u / 60) (u % 60)).testBit w = (adj4 (w / 60) (w % 60)).testBit u)
    (fuel : Nat) (a r : M4) (blk b : Nat)
    (ha_bd : a.bounded) (hr_bd : r.bounded)
    (hsub : ∀ x, a.testBit x = true → r.testBit x = true)
    (hblk : blk < 4) (hb : b < 60) (hv_av : a.testBit (60 * blk + b) = true)
    (ih : ∀ a' r', a'.bounded → r'.bounded → (∀ x, a'.testBit x = true → r'.testBit x = true) →
      let r2 := peel4 nonAdj4 fuel a' r'
      r2.bounded ∧
      (∀ x, r2.testBit x = true → r'.testBit x = true) ∧
      (∀ x, r'.testBit x = true → r2.testBit x = false → a'.testBit x = true) ∧
      (∀ u w, u ≠ w → r'.testBit u = true → r2.testBit u = false →
        r'.testBit w = true → r2.testBit w = false → (adj4 (u / 60) (u % 60)).testBit w = false)) :
    let a1 := M4.land a (nonAdj4 blk b)
    let r1 := r.clearAt blk b
    let res := peel4 nonAdj4 fuel a1 r1
    res.bounded ∧
    (∀ x, res.testBit x = true → r.testBit x = true) ∧
    (∀ x, r.testBit x = true → res.testBit x = false → a.testBit x = true) ∧
    (∀ u w, u ≠ w → r.testBit u = true → res.testBit u = false →
      r.testBit w = true → res.testBit w = false → (adj4 (u / 60) (u % 60)).testBit w = false) := by
  intro a1 r1 res
  let v := 60 * blk + b
  have hv_r : r.testBit v = true := hsub v hv_av
  have hr1_bd : r1.bounded := M4.clearAt_bounded r blk b hr_bd hblk hv_r hb
  have ha1_bd : a1.bounded := M4.land_bounded_left a (nonAdj4 blk b) ha_bd
  have hr1_tb : ∀ x, r1.testBit x = (r.testBit x && decide (x ≠ v)) :=
    fun x => M4.clearAt_testBit r blk b x hblk hb hv_r
  have ha1_sub : ∀ x, a1.testBit x = true → r1.testBit x = true := by
    intro x hx
    rw [M4.land_testBit, Bool.and_eq_true] at hx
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
      rw [M4.land_testBit, Bool.and_eq_true] at ha1x
      exact ha1x.1
  · intro u w huw hru hnu hrw hnw
    have hvd : v / 60 = blk := by omega
    have hvr : v % 60 = b := by omega
    by_cases huv : u = v
    · subst huv
      have hr1w : r1.testBit w = true := by rw [hr1_tb]; simp [hrw, Ne.symm huw]
      have ha1w := hin' w hr1w hnw
      rw [M4.land_testBit, Bool.and_eq_true] at ha1w
      rw [hvd, hvr]
      exact (hnon blk b w hblk hb ha1w.2).2
    · by_cases hwv : w = v
      · subst hwv
        have hr1u : r1.testBit u = true := by rw [hr1_tb]; simp [hru, huv]
        have ha1u := hin' u hr1u hnu
        rw [M4.land_testBit, Bool.and_eq_true] at ha1u
        rw [hsym u v (M4.testBit_lt240 r u hru) (by omega), hvd, hvr]
        exact (hnon blk b u hblk hb ha1u.2).2
      · have hr1u : r1.testBit u = true := by rw [hr1_tb]; simp [hru, huv]
        have hr1w : r1.testBit w = true := by rw [hr1_tb]; simp [hrw, hwv]
        exact hind' u w huw hr1u hnu hr1w hnw

theorem peel4_sound (adj4 nonAdj4 : Nat → Nat → M4)
    (hnon : ∀ a b w, a < 4 → b < 60 → (nonAdj4 a b).testBit w = true →
      60 * a + b ≠ w ∧ (adj4 a b).testBit w = false)
    (hsym : ∀ u w, u < 240 → w < 240 →
      (adj4 (u / 60) (u % 60)).testBit w = (adj4 (w / 60) (w % 60)).testBit u) :
    ∀ (fuel : Nat) (a r : M4),
      a.bounded → r.bounded →
      (∀ x, a.testBit x = true → r.testBit x = true) →
      let r' := peel4 nonAdj4 fuel a r
      r'.bounded ∧
      (∀ x, r'.testBit x = true → r.testBit x = true) ∧
      (∀ x, r.testBit x = true → r'.testBit x = false → a.testBit x = true) ∧
      (∀ u w, u ≠ w → r.testBit u = true → r'.testBit u = false →
        r.testBit w = true → r'.testBit w = false → (adj4 (u / 60) (u % 60)).testBit w = false)
  | 0, _, r, _, hr_bd, _ =>
    ⟨hr_bd, fun _ hx => hx, fun _ h1 h2 => (by simp only [peel4] at h2; rw [h1] at h2; cases h2),
      fun _ _ _ h1 h2 _ _ => (by simp only [peel4] at h2; rw [h1] at h2; cases h2)⟩
  | fuel + 1, ⟨a0, a1, a2, a3⟩, ⟨r0, r1, r2, r3⟩, ha_bd, hr_bd, hsub => by
    have ih := peel4_sound adj4 nonAdj4 hnon hsym fuel
    rcases ha_bd with ⟨ha0, ha1, ha2, ha3⟩
    have ha_bd' : M4.bounded ⟨a0, a1, a2, a3⟩ := ⟨ha0, ha1, ha2, ha3⟩
    cases a3 with
    | succ w' =>
      obtain ⟨htb, hblt⟩ := fl60_spec (w' + 1) (Nat.succ_pos w') ha3
      have hv : (M4.mk a0 a1 a2 (w' + 1)).testBit (60 * 3 + fl60 (w' + 1)) = true := by
        unfold M4.testBit; rw [show (60 * 3 + fl60 (w' + 1)) / 60 = 3 by omega,
                               show (60 * 3 + fl60 (w' + 1)) % 60 = fl60 (w' + 1) by omega]; exact htb
      have hsp := peel4_step_spec adj4 nonAdj4 hnon hsym fuel _ _ 3 (fl60 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
      have hpe : peel4 nonAdj4 (fuel + 1) ⟨a0, a1, a2, w' + 1⟩ ⟨r0, r1, r2, r3⟩ =
          peel4 nonAdj4 fuel (M4.land ⟨a0, a1, a2, w' + 1⟩ (nonAdj4 3 (fl60 (w' + 1))))
            (M4.clearAt ⟨r0, r1, r2, r3⟩ 3 (fl60 (w' + 1))) := by
        cases hna : nonAdj4 3 (fl60 (w' + 1))
        simp only [peel4, forceN_eq, M4.land, M4.clearAt, hna]
      rw [hpe]; exact hsp
    | zero => cases a2 with
      | succ w' =>
        obtain ⟨htb, hblt⟩ := fl60_spec (w' + 1) (Nat.succ_pos w') ha2
        have hv : (M4.mk a0 a1 (w' + 1) 0).testBit (60 * 2 + fl60 (w' + 1)) = true := by
          unfold M4.testBit; rw [show (60 * 2 + fl60 (w' + 1)) / 60 = 2 by omega,
                                 show (60 * 2 + fl60 (w' + 1)) % 60 = fl60 (w' + 1) by omega]; exact htb
        have hsp := peel4_step_spec adj4 nonAdj4 hnon hsym fuel _ _ 2 (fl60 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
        have hpe : peel4 nonAdj4 (fuel + 1) ⟨a0, a1, w' + 1, 0⟩ ⟨r0, r1, r2, r3⟩ =
            peel4 nonAdj4 fuel (M4.land ⟨a0, a1, w' + 1, 0⟩ (nonAdj4 2 (fl60 (w' + 1))))
              (M4.clearAt ⟨r0, r1, r2, r3⟩ 2 (fl60 (w' + 1))) := by
          cases hna : nonAdj4 2 (fl60 (w' + 1))
          simp only [peel4, forceN_eq, M4.land, M4.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
          rfl
        rw [hpe]; exact hsp
      | zero => cases a1 with
        | succ w' =>
          obtain ⟨htb, hblt⟩ := fl60_spec (w' + 1) (Nat.succ_pos w') ha1
          have hv : (M4.mk a0 (w' + 1) 0 0).testBit (60 * 1 + fl60 (w' + 1)) = true := by
            unfold M4.testBit; rw [show (60 * 1 + fl60 (w' + 1)) / 60 = 1 by omega,
                                   show (60 * 1 + fl60 (w' + 1)) % 60 = fl60 (w' + 1) by omega]; exact htb
          have hsp := peel4_step_spec adj4 nonAdj4 hnon hsym fuel _ _ 1 (fl60 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
          have hpe : peel4 nonAdj4 (fuel + 1) ⟨a0, w' + 1, 0, 0⟩ ⟨r0, r1, r2, r3⟩ =
              peel4 nonAdj4 fuel (M4.land ⟨a0, w' + 1, 0, 0⟩ (nonAdj4 1 (fl60 (w' + 1))))
                (M4.clearAt ⟨r0, r1, r2, r3⟩ 1 (fl60 (w' + 1))) := by
            cases hna : nonAdj4 1 (fl60 (w' + 1))
            simp only [peel4, forceN_eq, M4.land, M4.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
            rfl
          rw [hpe]; exact hsp
        | zero => cases a0 with
          | succ w' =>
            obtain ⟨htb, hblt⟩ := fl60_spec (w' + 1) (Nat.succ_pos w') ha0
            have hv : (M4.mk (w' + 1) 0 0 0).testBit (60 * 0 + fl60 (w' + 1)) = true := by
              unfold M4.testBit; rw [show (60 * 0 + fl60 (w' + 1)) / 60 = 0 by omega,
                                     show (60 * 0 + fl60 (w' + 1)) % 60 = fl60 (w' + 1) by omega]; exact htb
            have hsp := peel4_step_spec adj4 nonAdj4 hnon hsym fuel _ _ 0 (fl60 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
            have hpe : peel4 nonAdj4 (fuel + 1) ⟨w' + 1, 0, 0, 0⟩ ⟨r0, r1, r2, r3⟩ =
                peel4 nonAdj4 fuel (M4.land ⟨w' + 1, 0, 0, 0⟩ (nonAdj4 0 (fl60 (w' + 1))))
                  (M4.clearAt ⟨r0, r1, r2, r3⟩ 0 (fl60 (w' + 1))) := by
              cases hna : nonAdj4 0 (fl60 (w' + 1))
              simp only [peel4, forceN_eq, M4.land, M4.clearAt, hna, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
              rfl
            rw [hpe]; exact hsp
          | zero =>
            have hpeel : peel4 nonAdj4 (fuel + 1) ⟨0, 0, 0, 0⟩ ⟨r0, r1, r2, r3⟩ = ⟨r0, r1, r2, r3⟩ := rfl
            rw [hpeel]
            exact ⟨hr_bd, fun _ hx => hx, fun _ h1 h2 => (by rw [h1] at h2; cases h2),
              fun _ _ _ h1 h2 _ _ => (by rw [h1] at h2; cases h2)⟩

theorem greedy4_props (adj4 nonAdj4 : Nat → Nat → M4)
    (hnon : ∀ a b w, a < 4 → b < 60 → (nonAdj4 a b).testBit w = true →
      60 * a + b ≠ w ∧ (adj4 a b).testBit w = false)
    (hsym : ∀ u w, u < 240 → w < 240 →
      (adj4 (u / 60) (u % 60)).testBit w = (adj4 (w / 60) (w % 60)).testBit u) :
    ∀ (c : Nat) (rem : M4), rem.bounded →
      (greedy4 nonAdj4 c rem).bounded ∧
      (∀ x, (greedy4 nonAdj4 c rem).testBit x = true → rem.testBit x = true) ∧
      (∀ f : Fin (c + 1) → Nat,
        (∀ i, rem.testBit (f i) = true) →
        (∀ i, (greedy4 nonAdj4 c rem).testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj4 (f i / 60) (f i % 60)).testBit (f j) = true) →
        False)
  | 0, rem, hbd => by
    refine ⟨hbd, fun _ hx => hx, fun f hf hnot _ _ => ?_⟩
    simp only [greedy4] at hnot
    have h1 := hf ⟨0, Nat.zero_lt_succ 0⟩
    have h2 := hnot ⟨0, Nat.zero_lt_succ 0⟩
    rw [h1] at h2; cases h2
  | c + 1, rem, hbd => by
    obtain ⟨hp_bd, hp_sub, _, hp_ind⟩ := peel4_sound adj4 nonAdj4 hnon hsym 16 rem rem hbd hbd (fun _ hx => hx)
    simp only [greedy4, M4.force_eq]
    cases hz : (peel4 nonAdj4 16 rem rem).isZero with
    | true =>
      have hz_bd : M4.bounded ⟨0, 0, 0, 0⟩ :=
        ⟨Nat.two_pow_pos 60, Nat.two_pow_pos 60, Nat.two_pow_pos 60, Nat.two_pow_pos 60⟩
      refine ⟨hz_bd, fun x hx => (by rw [M4.isZero_testBit _ rfl] at hx; cases hx), ?_⟩
      intro f hf _ hinj hadj
      let i0 : Fin (c + 2) := ⟨0, Nat.zero_lt_succ _⟩
      let i1 : Fin (c + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
      have hne : i0 ≠ i1 := fun h => by have hv := congrArg Fin.val h; simp [i0, i1] at hv
      have h1 := hadj i0 i1 hne
      have h0 := hp_ind (f i0) (f i1) (hinj i0 i1 hne) (hf i0) (M4.isZero_testBit _ hz _)
        (hf i1) (M4.isZero_testBit _ hz _)
      rw [h0] at h1; cases h1
    | false =>
      obtain ⟨hg_bd, hg_sub, hg_no⟩ := greedy4_props adj4 nonAdj4 hnon hsym c (peel4 nonAdj4 16 rem rem) hp_bd
      refine ⟨hg_bd, fun x hx => hp_sub x (hg_sub x hx), fun f hf hnot hinj hadj => ?_⟩
      by_cases hex : ∃ i0 : Fin (c + 2), (peel4 nonAdj4 16 rem rem).testBit (f i0) = false
      · obtain ⟨i0, hi0⟩ := hex
        refine hg_no (fun j => f (fSkip (c + 1) i0 j)) ?_ (fun j => hnot (fSkip (c + 1) i0 j)) ?_ ?_
        · intro j
          cases htb : (peel4 nonAdj4 16 rem rem).testBit (f (fSkip (c + 1) i0 j)) with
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
          cases htb : (peel4 nonAdj4 16 rem rem).testBit (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) with
          | true => rfl
          | false => exact absurd ⟨_, htb⟩ hex
        · intro a b hab heq
          exact hinj _ _ (fun h => hab (Fin.ext (Fin.mk.inj h))) heq
        · intro a b hab
          exact hadj _ _ (fun h => hab (Fin.ext (Fin.mk.inj h)))

theorem noCliqueM4_branch (adj4 : Nat → Nat → M4) (k blk b : Nat) (m : M4)
    (hblk : blk < 4) (hb : b < 60) (hv : m.testBit (60 * blk + b) = true)
    (h1 : NoCliqueM4 adj4 k (M4.land (m.clearAt blk b) (adj4 blk b)))
    (h2 : NoCliqueM4 adj4 (k + 1) (m.clearAt blk b)) :
    NoCliqueM4 adj4 (k + 1) m := by
  intro f hf hinj hadj
  by_cases hex : ∃ i0 : Fin (k + 1), f i0 = 60 * blk + b
  · obtain ⟨i0, hi0⟩ := hex
    refine h1 (fun j => f (fSkip k i0 j)) ?_ ?_ ?_
    · intro j
      have hne := fSkip_ne k i0 j
      have hfv : f (fSkip k i0 j) ≠ 60 * blk + b := by rw [← hi0]; exact hinj _ _ hne
      rw [M4.land_testBit, M4.clearAt_testBit m blk b _ hblk hb hv]
      have hja : (adj4 blk b).testBit (f (fSkip k i0 j)) = true := by
        have ha := hadj i0 (fSkip k i0 j) hne.symm
        rw [hi0, show (60 * blk + b) / 60 = blk by omega, show (60 * blk + b) % 60 = b by omega] at ha
        exact ha
      simp [hf _, hfv, hja]
    · intro a b hab heq
      exact hab (fSkip_inj k i0 (Decidable.byContradiction fun h => hinj _ _ h heq))
    · intro a b hab
      exact hadj _ _ (fun h => hab (fSkip_inj k i0 h))
  · refine h2 f ?_ hinj hadj
    intro i
    have hne : f i ≠ 60 * blk + b := fun heq => hex ⟨i, heq⟩
    rw [M4.clearAt_testBit m blk b _ hblk hb hv]
    simp [hf i, hne]

private theorem branchLoop4_step (adj4 : Nat → Nat → M4) (sub : M4 → Bool) (k n blk b : Nat) (m rem : M4)
    (hm_bd : m.bounded) (hr_bd : rem.bounded)
    (hblk : blk < 4) (hb : b < 60)
    (hvr : rem.testBit (60 * blk + b) = true)
    (hsub_m : ∀ x, rem.testBit x = true → m.testBit x = true)
    (hbase : ∀ f : Fin (k + 1) → Nat,
      (∀ i, m.testBit (f i) = true) → (∀ i, rem.testBit (f i) = false) →
      (∀ i j, i ≠ j → f i ≠ f j) →
      (∀ i j, i ≠ j → (adj4 (f i / 60) (f i % 60)).testBit (f j) = true) → False)
    (hsub_ok : ∀ m', m'.bounded → sub m' = true → NoCliqueM4 adj4 k m')
    (ih : ∀ m' rem', m'.bounded → rem'.bounded →
      (∀ x, rem'.testBit x = true → m'.testBit x = true) →
      (∀ f : Fin (k + 1) → Nat,
        (∀ i, m'.testBit (f i) = true) → (∀ i, rem'.testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj4 (f i / 60) (f i % 60)).testBit (f j) = true) → False) →
      branchLoop4 adj4 sub n m' rem' = true → NoCliqueM4 adj4 (k + 1) m')
    (h : Bool.casesOn (sub (M4.land (m.clearAt blk b) (adj4 blk b))) false
          (branchLoop4 adj4 sub n (m.clearAt blk b) (rem.clearAt blk b)) = true) :
    NoCliqueM4 adj4 (k + 1) m := by
  have hvm : m.testBit (60 * blk + b) = true := hsub_m _ hvr
  have hm'_bd : (m.clearAt blk b).bounded := M4.clearAt_bounded m blk b hm_bd hblk hvm hb
  have hr'_bd : (rem.clearAt blk b).bounded := M4.clearAt_bounded rem blk b hr_bd hblk hvr hb
  cases h1 : sub (M4.land (m.clearAt blk b) (adj4 blk b)) with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    have hno1 := hsub_ok _ (M4.land_bounded_left _ _ hm'_bd) h1
    have hsub' : ∀ x, (rem.clearAt blk b).testBit x = true → (m.clearAt blk b).testBit x = true := by
      intro x hx
      rw [M4.clearAt_testBit rem blk b x hblk hb hvr, Bool.and_eq_true] at hx
      rw [M4.clearAt_testBit m blk b x hblk hb hvm, Bool.and_eq_true]
      exact ⟨hsub_m x hx.1, hx.2⟩
    have hbase' : ∀ f : Fin (k + 1) → Nat,
        (∀ i, (m.clearAt blk b).testBit (f i) = true) →
        (∀ i, (rem.clearAt blk b).testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj4 (f i / 60) (f i % 60)).testBit (f j) = true) → False := by
      intro f hf hnot hinj hadj
      refine hbase f ?_ ?_ hinj hadj
      · intro i
        have hi := hf i
        rw [M4.clearAt_testBit m blk b _ hblk hb hvm, Bool.and_eq_true] at hi
        exact hi.1
      · intro i
        have hi := hf i
        rw [M4.clearAt_testBit m blk b _ hblk hb hvm, Bool.and_eq_true] at hi
        have hni := hnot i
        rw [M4.clearAt_testBit rem blk b _ hblk hb hvr, hi.2, Bool.and_true] at hni
        exact hni
    have hno2 := ih _ _ hm'_bd hr'_bd hsub' hbase' h
    exact noCliqueM4_branch adj4 k blk b m hblk hb hvm hno1 hno2

private theorem branchLoop4_sound (adj4 : Nat → Nat → M4) (sub : M4 → Bool) (k : Nat)
    (hsub_ok : ∀ m', m'.bounded → sub m' = true → NoCliqueM4 adj4 k m') :
    ∀ (n : Nat) (m rem : M4),
      m.bounded → rem.bounded →
      (∀ x, rem.testBit x = true → m.testBit x = true) →
      (∀ f : Fin (k + 1) → Nat,
        (∀ i, m.testBit (f i) = true) → (∀ i, rem.testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj4 (f i / 60) (f i % 60)).testBit (f j) = true) → False) →
      branchLoop4 adj4 sub n m rem = true →
      NoCliqueM4 adj4 (k + 1) m
  | 0, m, rem, _, _, _, hbase, h => by
    simp only [branchLoop4] at h
    exact fun f hf hinj hadj => hbase f hf (fun i => M4.isZero_testBit rem h (f i)) hinj hadj
  | n + 1, m, rem, hm_bd, hr_bd, hsub_m, hbase, h => by
    have ih := branchLoop4_sound adj4 sub k hsub_ok n
    simp only [branchLoop4, M4.force_eq] at h
    cases rem with
    | mk g0 g1 g2 g3 =>
      rcases hr_bd with ⟨hg0, hg1, hg2, hg3⟩
      cases g3 with
      | succ w' =>
        obtain ⟨htb, hblt⟩ := fl60_spec (w' + 1) (Nat.succ_pos w') hg3
        have hvr : (M4.mk g0 g1 g2 (w' + 1)).testBit (60 * 3 + fl60 (w' + 1)) = true := by
          unfold M4.testBit; rw [show (60 * 3 + fl60 (w' + 1)) / 60 = 3 by omega,
                                 show (60 * 3 + fl60 (w' + 1)) % 60 = fl60 (w' + 1) by omega]; exact htb
        cases m; simp only [forceN_eq] at h
        exact branchLoop4_step adj4 sub k n 3 (fl60 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3⟩
          (by omega) hblt hvr hsub_m hbase hsub_ok ih h
      | zero => cases g2 with
        | succ w' =>
          obtain ⟨htb, hblt⟩ := fl60_spec (w' + 1) (Nat.succ_pos w') hg2
          have hvr : (M4.mk g0 g1 (w' + 1) 0).testBit (60 * 2 + fl60 (w' + 1)) = true := by
            unfold M4.testBit; rw [show (60 * 2 + fl60 (w' + 1)) / 60 = 2 by omega,
                                   show (60 * 2 + fl60 (w' + 1)) % 60 = fl60 (w' + 1) by omega]; exact htb
          cases m; simp only [forceN_eq] at h
          exact branchLoop4_step adj4 sub k n 2 (fl60 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3⟩
            (by omega) hblt hvr hsub_m hbase hsub_ok ih h
        | zero => cases g1 with
          | succ w' =>
            obtain ⟨htb, hblt⟩ := fl60_spec (w' + 1) (Nat.succ_pos w') hg1
            have hvr : (M4.mk g0 (w' + 1) 0 0).testBit (60 * 1 + fl60 (w' + 1)) = true := by
              unfold M4.testBit; rw [show (60 * 1 + fl60 (w' + 1)) / 60 = 1 by omega,
                                     show (60 * 1 + fl60 (w' + 1)) % 60 = fl60 (w' + 1) by omega]; exact htb
            cases m; simp only [forceN_eq] at h
            exact branchLoop4_step adj4 sub k n 1 (fl60 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3⟩
              (by omega) hblt hvr hsub_m hbase hsub_ok ih h
          | zero => cases g0 with
            | succ w' =>
              obtain ⟨htb, hblt⟩ := fl60_spec (w' + 1) (Nat.succ_pos w') hg0
              have hvr : (M4.mk (w' + 1) 0 0 0).testBit (60 * 0 + fl60 (w' + 1)) = true := by
                unfold M4.testBit; rw [show (60 * 0 + fl60 (w' + 1)) / 60 = 0 by omega,
                                       show (60 * 0 + fl60 (w' + 1)) % 60 = fl60 (w' + 1) by omega]; exact htb
              cases m; simp only [forceN_eq] at h
              exact branchLoop4_step adj4 sub k n 0 (fl60 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3⟩
                (by omega) hblt hvr hsub_m hbase hsub_ok ih h
            | zero =>
              exact fun f hf hinj hadj =>
                hbase f hf (fun i => M4.isZero_testBit ⟨0, 0, 0, 0⟩ rfl (f i)) hinj hadj

theorem checkAuto4_sound (adj4 nonAdj4 : Nat → Nat → M4)
    (hnon : ∀ a b w, a < 4 → b < 60 → (nonAdj4 a b).testBit w = true →
      60 * a + b ≠ w ∧ (adj4 a b).testBit w = false)
    (hsym : ∀ u w, u < 240 → w < 240 →
      (adj4 (u / 60) (u % 60)).testBit w = (adj4 (w / 60) (w % 60)).testBit u) :
    ∀ (k : Nat) (m : M4),
      m.bounded → checkAuto4 adj4 nonAdj4 k m = true → NoCliqueM4 adj4 k m
  | 0, _, _, h => by simp [checkAuto4] at h
  | 1, m, _, h => fun f hf _ _ => by
      simp only [checkAuto4] at h
      have h0 := hf ⟨0, Nat.zero_lt_succ 0⟩
      rw [M4.isZero_testBit m h] at h0; cases h0
  | k'' + 2, m, hm_bd, h => by
    have ih := checkAuto4_sound adj4 nonAdj4 hnon hsym (k'' + 1)
    simp only [checkAuto4, M4.force_eq] at h
    cases hmz : m.isZero with
    | true =>
      intro f hf _ _
      have h0 := hf ⟨0, Nat.zero_lt_succ _⟩
      rw [M4.isZero_testBit m hmz] at h0; cases h0
    | false =>
      rw [hmz] at h
      obtain ⟨hg_bd, hg_sub, hg_no⟩ := greedy4_props adj4 nonAdj4 hnon hsym (k'' + 1) m hm_bd
      exact branchLoop4_sound adj4 (checkAuto4 adj4 nonAdj4 (k'' + 1)) (k'' + 1) ih
        240 m (greedy4 nonAdj4 (k'' + 1) m) hm_bd hg_bd hg_sub hg_no h

/-! ### Chunked Vertex-Peel Combinator (`checkPeelChunk4`) for Parallel Sharding -/

def clearList4 : List (Nat × Nat) → M4 → M4
  | [], m => m
  | (blk, b) :: rest, m => clearList4 rest (m.clearAt blk b)

def checkPeelChunk4 (adj nonAdj : Nat → Nat → M4) (k : Nat) : List (Nat × Nat) → M4 → Bool
  | [], _ => true
  | (blk, b) :: rest, m =>
    M4.force m fun mf =>
      let m' := mf.clearAt blk b
      Nat.blt blk 4 && Nat.blt b 60 && mf.testBit (Nat.add (Nat.mul 60 blk) b) &&
      checkAuto4 adj nonAdj k (M4.land m' (adj blk b)) &&
      checkPeelChunk4 adj nonAdj k rest m'

theorem checkPeelChunk4_sound (adj4 nonAdj4 : Nat → Nat → M4)
    (hnon : ∀ a b w, a < 4 → b < 60 → (nonAdj4 a b).testBit w = true →
      60 * a + b ≠ w ∧ (adj4 a b).testBit w = false)
    (hsym : ∀ u w, u < 240 → w < 240 →
      (adj4 (u / 60) (u % 60)).testBit w = (adj4 (w / 60) (w % 60)).testBit u)
    (k : Nat) :
    ∀ (vs : List (Nat × Nat)) (m : M4),
      m.bounded →
      checkPeelChunk4 adj4 nonAdj4 k vs m = true →
      (NoCliqueM4 adj4 (k + 1) (clearList4 vs m) → NoCliqueM4 adj4 (k + 1) m) ∧
      (clearList4 vs m).bounded
  | [], m, hm_bd, _ => ⟨fun h => h, hm_bd⟩
  | (blk, b) :: rest, m, hm_bd, h => by
    simp only [checkPeelChunk4, M4.force_eq, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hblk_b, hb_b⟩, hv⟩, hsub⟩, htail⟩
    have hblk : blk < 4 := Nat.le_of_ble_eq_true hblk_b
    have hb : b < 60 := Nat.le_of_ble_eq_true hb_b
    have hv' : m.testBit (60 * blk + b) = true := hv
    have hm'_bd : (m.clearAt blk b).bounded := M4.clearAt_bounded m blk b hm_bd hblk hv' hb
    have h1 : NoCliqueM4 adj4 k (M4.land (m.clearAt blk b) (adj4 blk b)) :=
      checkAuto4_sound adj4 nonAdj4 hnon hsym k _ (M4.land_bounded_left _ _ hm'_bd) hsub
    obtain ⟨hrest_no, hrest_bd⟩ := checkPeelChunk4_sound adj4 nonAdj4 hnon hsym k rest (m.clearAt blk b) hm'_bd htail
    exact ⟨fun hcl => noCliqueM4_branch adj4 k blk b m hblk hb hv' h1 (hrest_no hcl), hrest_bd⟩

end LeapsInBounds.Proofs.Ramsey513
