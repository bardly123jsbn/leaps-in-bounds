/-!
# LeapsInBounds.Proofs.Ramsey715.Graph — Closed-Form 244-Regular 610-Vertex Algebraic Graph `G_610` over `F_121`

Explicit 610-vertex `(7, 15)`-Ramsey graph `adj610` on `(Z_5 × F_121) ∪ {∞_0, …, ∞_4}`,
where `F_121 = F_11[X] / (X^2 + X + 7)` (primitive root `α = X`, quintic coset character
`χ_5(α^e) = e mod 5`):
- Base–Base (`x ≠ y`): `(a, x) ~_red (b, y) ↔ (χ_5(y - x) + a + b) mod 5 < 2`
- Base–Base (`x = y, a ≠ b`): `(a, x) ~_red (b, x) ↔ (b - a) mod 5 ∈ {2, 3}`
- Base–Apex: `(a, x) ~_red ∞_i ↔ (a - i) mod 5 ∈ {0, 1}`
- Apex–Apex: `∞_i ~_red ∞_j ↔ (j - i) mod 5 ∈ {2, 3}`

Formally verifies irreflexivity, symmetry, and five full 610-vertex automorphism families
(`transT`, `powR`, `powH`, `frob`, `swapBase`) generating a subgroup of order at least `29,040`.
Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

set_option maxRecDepth 200000

namespace LeapsInBounds.Proofs.Ramsey715.Graph

/-! ### Finite Field `F_121 = F_11[X] / (X^2 + X + 7)` (`u = u0 + 11*u1`) -/

def fqAdd (u v : Nat) : Nat :=
  (u % 11 + v % 11) % 11 + 11 * ((u / 11 + v / 11) % 11)

def fqSub (u v : Nat) : Nat :=
  (u % 11 + 11 - v % 11) % 11 + 11 * ((u / 11 + 11 - v / 11) % 11)

def fqNeg (u : Nat) : Nat :=
  fqSub 0 u

def fqMul (u v : Nat) : Nat :=
  ((u % 11) * (v % 11) + 4 * (u / 11) * (v / 11)) % 11 +
  11 * (((u % 11) * (v / 11) + (u / 11) * (v % 11) + 10 * (u / 11) * (v / 11)) % 11)

def fqPow11 (u : Nat) : Nat :=
  (u % 11 + 10 * (u / 11)) % 11 + 11 * ((10 * (u / 11)) % 11)

/-- Quintic coset character `χ_5 : F_121^* → Z_5` packed 3 bits per element (`0 ↦ 0`). -/
def coset121 (x : Nat) : Nat :=
  (0x16e22a365270482349404c2440c330085a2504c34130d044a06010b0c304c2444a382411a49b88a8d920b522640 >>> (3 * x)) &&& 7

private def checkAlphaLoop : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, e, cur => (coset121 cur == e % 5) && checkAlphaLoop k (e + 1) (fqMul 11 cur)

private theorem checkAlphaLoop_sound : ∀ (k e cur : Nat),
    checkAlphaLoop k e cur = true →
    ∀ j : Nat, j < k → coset121 (Nat.repeat (fqMul 11) j cur) = (e + j) % 5
  | 0, _, _, _, _, hj => by omega
  | k + 1, e, cur, h, 0, _ => by
    simp only [checkAlphaLoop, Bool.and_eq_true, beq_iff_eq] at h
    simpa [Nat.repeat] using h.1
  | k + 1, e, cur, h, j + 1, hj => by
    simp only [checkAlphaLoop, Bool.and_eq_true] at h
    have ih := checkAlphaLoop_sound k (e + 1) (fqMul 11 cur) h.2 j (by omega)
    have hrep : Nat.repeat (fqMul 11) (j + 1) cur = Nat.repeat (fqMul 11) j (fqMul 11 cur) := by
      clear ih h hj
      induction j generalizing cur with
      | zero => rfl
      | succ j' ihj =>
        change fqMul 11 (Nat.repeat (fqMul 11) (j' + 1) cur) = fqMul 11 (Nat.repeat (fqMul 11) j' (fqMul 11 cur))
        exact congrArg (fqMul 11) (ihj cur)
    rw [hrep, ih]
    have hadd : e + 1 + j = e + (j + 1) := by omega
    rw [hadd]

private theorem checkAlphaLoop_ok : checkAlphaLoop 120 0 1 = true := by rfl

theorem coset121_is_quintic_char (e : Fin 120) :
    coset121 (Nat.repeat (fqMul 11) e.val 1) = e.val % 5 := by
  have h := checkAlphaLoop_sound 120 0 1 checkAlphaLoop_ok e.val e.isLt
  simpa using h

def mul85Iter : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => fqMul 85 (mul85Iter h x)

/-- Exponent `h < 24` mapping `x ∈ F_121^*` to its canonical `F_11^*` coset rep in `{1, 2, 3, 4, 5}`. -/
def opow121 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 12 | 7 => 12 | 8 => 12 | 9 => 12 | 10 => 12 | 11 => 7
  | 12 => 17 | 13 => 20 | 14 => 13 | 15 => 15 | 16 => 10 | 17 => 6 | 18 => 2 | 19 => 9 | 20 => 11 | 21 => 16 | 22 => 7 | 23 => 6
  | 24 => 17 | 25 => 14 | 26 => 8 | 27 => 21 | 28 => 1 | 29 => 23 | 30 => 3 | 31 => 4 | 32 => 22 | 33 => 19 | 34 => 15 | 35 => 9
  | 36 => 5 | 37 => 10 | 38 => 23 | 39 => 8 | 40 => 18 | 41 => 4 | 42 => 1 | 43 => 2 | 44 => 19 | 45 => 13 | 46 => 18 | 47 => 11
  | 48 => 5 | 49 => 3 | 50 => 2 | 51 => 16 | 52 => 20 | 53 => 10 | 54 => 21 | 55 => 19 | 56 => 11 | 57 => 14 | 58 => 22 | 59 => 13
  | 60 => 5 | 61 => 16 | 62 => 9 | 63 => 18 | 64 => 15 | 65 => 20 | 66 => 7 | 67 => 8 | 68 => 3 | 69 => 6 | 70 => 21 | 71 => 4
  | 72 => 17 | 73 => 1 | 74 => 10 | 75 => 2 | 76 => 23 | 77 => 7 | 78 => 9 | 79 => 22 | 80 => 8 | 81 => 4 | 82 => 14 | 83 => 15
  | 84 => 17 | 85 => 23 | 86 => 6 | 87 => 1 | 88 => 7 | 89 => 14 | 90 => 13 | 91 => 16 | 92 => 6 | 93 => 20 | 94 => 11 | 95 => 22
  | 96 => 17 | 97 => 21 | 98 => 3 | 99 => 19 | 100 => 10 | 101 => 16 | 102 => 15 | 103 => 11 | 104 => 13 | 105 => 9 | 106 => 20 | 107 => 2
  | 108 => 5 | 109 => 18 | 110 => 19 | 111 => 4 | 112 => 23 | 113 => 21 | 114 => 14 | 115 => 18 | 116 => 22 | 117 => 3 | 118 => 1 | 119 => 8
  | 120 => 5
  | _ => 0

def cosetRep (c : Nat) : Nat :=
  match c with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 5 | _ => 1

/-! ### Explicit 610-Vertex Graph `adj610Nat` / `adj610` -/

def adj605 (u v : Nat) : Bool :=
  if u == v then false
  else if u % 121 == v % 121 then
    let da := (v / 121 + 5 - u / 121) % 5
    da == 2 || da == 3
  else
    decide ((coset121 (fqSub (v % 121) (u % 121)) + u / 121 + v / 121) % 5 < 2)

def adj610Nat (u v : Nat) : Bool :=
  if u < 605 then
    if v < 605 then adj605 u v
    else
      let d := (u / 121 + 5 - (v - 605)) % 5
      d == 0 || d == 1
  else
    if v < 605 then
      let d := (v / 121 + 5 - (u - 605)) % 5
      d == 0 || d == 1
    else
      let d := (v - 605 + 5 - (u - 605)) % 5
      d == 2 || d == 3

def adj610 (u v : Fin 610) : Bool :=
  adj610Nat u.val v.val

/-! ### Finite-Field Lemmas on `F_121` -/

theorem fqAdd_lt (u v : Nat) : fqAdd u v < 121 := by unfold fqAdd; omega
theorem fqSub_lt (u v : Nat) : fqSub u v < 121 := by unfold fqSub; omega
theorem fqMul_lt (u v : Nat) : fqMul u v < 121 := by unfold fqMul; omega
theorem fqPow11_lt (u : Nat) : fqPow11 u < 121 := by unfold fqPow11; omega

theorem fqSub_eq_zero_iff (u v : Nat) (hu : u < 121) (hv : v < 121) :
    fqSub u v = 0 ↔ u = v := by
  unfold fqSub; omega

private theorem fq_mod11 (a b : Nat) (ha : a < 11) : (a + 11 * b) % 11 = a := by omega
private theorem fq_div11 (a b : Nat) (ha : a < 11) : (a + 11 * b) / 11 = b := by omega
private theorem fq_eq (a b : Nat) (h0 : a % 11 = b % 11) (h1 : a / 11 = b / 11) : a = b := by omega

theorem fqSub_antisym (u v : Nat) (hu : u < 121) (hv : v < 121) :
    fqSub u v = fqNeg (fqSub v u) := by
  apply fq_eq <;> unfold fqNeg <;> unfold fqSub
  · rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega))]; omega
  · rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega

theorem fqSub_add (u v t : Nat) (hu : u < 121) (hv : v < 121) :
    fqSub (fqAdd v t) (fqAdd u t) = fqSub v u := by
  apply fq_eq <;> unfold fqSub fqAdd
  · rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega))]; omega
  · rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega

theorem fqAdd_inj (t u v : Nat) (hu : u < 121) (hv : v < 121)
    (h : fqAdd u t = fqAdd v t) : u = v := by
  have h0 : (fqAdd u t) % 11 = (fqAdd v t) % 11 := congrArg (· % 11) h
  have h1 : (fqAdd u t) / 11 = (fqAdd v t) / 11 := congrArg (· / 11) h
  unfold fqAdd at h0 h1
  rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega))] at h0
  rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))] at h1
  apply fq_eq <;> omega

theorem fqSub_swap (c u v : Nat) (hu : u < 121) (hv : v < 121) :
    fqSub (fqSub c v) (fqSub c u) = fqNeg (fqSub v u) := by
  apply fq_eq <;> unfold fqNeg <;> unfold fqSub
  · rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega))]; omega
  · rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega

theorem fqSub_inj_right (c u v : Nat) (hu : u < 121) (hv : v < 121)
    (h : fqSub c u = fqSub c v) : u = v := by
  have h0 : (fqSub c u) % 11 = (fqSub c v) % 11 := congrArg (· % 11) h
  have h1 : (fqSub c u) / 11 = (fqSub c v) / 11 := congrArg (· / 11) h
  unfold fqSub at h0 h1
  rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega))] at h0
  rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))] at h1
  apply fq_eq <;> omega

theorem fqSub_pow11 (u v : Nat) (hu : u < 121) (hv : v < 121) :
    fqSub (fqPow11 v) (fqPow11 u) = fqPow11 (fqSub v u) := by
  apply fq_eq <;> unfold fqSub fqPow11
  · rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega
  · rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega

theorem fqPow11_inj (u v : Nat) (hu : u < 121) (hv : v < 121)
    (h : fqPow11 u = fqPow11 v) : u = v := by
  have h0 : (fqPow11 u) % 11 = (fqPow11 v) % 11 := congrArg (· % 11) h
  have h1 : (fqPow11 u) / 11 = (fqPow11 v) / 11 := congrArg (· / 11) h
  unfold fqPow11 at h0 h1
  rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega))] at h0
  rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))] at h1
  apply fq_eq <;> omega

theorem fqSub_mul62 (u v : Nat) (hu : u < 121) (hv : v < 121) :
    fqSub (fqMul 62 v) (fqMul 62 u) = fqMul 62 (fqSub v u) := by
  apply fq_eq <;> unfold fqSub fqMul
  · rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega
  · rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega

theorem fqSub_mul85 (u v : Nat) (hu : u < 121) (hv : v < 121) :
    fqSub (fqMul 85 v) (fqMul 85 u) = fqMul 85 (fqSub v u) := by
  apply fq_eq <;> unfold fqSub fqMul
  · rw [fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_mod11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega
  · rw [fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_div11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega)),
        fq_mod11 _ _ (Nat.mod_lt _ (by omega)), fq_div11 _ _ (Nat.mod_lt _ (by omega))]; omega

theorem coset121_lt5 : ∀ d : Fin 121, coset121 d.val < 5 := by decide
theorem coset121_neg : ∀ d : Fin 121, coset121 (fqNeg d.val) = coset121 d.val := by decide
theorem coset121_pow11 : ∀ d : Fin 121, coset121 (fqPow11 d.val) = coset121 d.val := by decide
theorem coset121_62 : ∀ d : Fin 121, d.val ≠ 0 →
    coset121 (fqMul 62 d.val) = (coset121 d.val + 3) % 5 := by decide
theorem coset121_85 : ∀ d : Fin 121, d.val ≠ 0 →
    coset121 (fqMul 85 d.val) = coset121 d.val := by decide
theorem fqMul_62_zero : ∀ d : Fin 121, fqMul 62 d.val = 0 ↔ d.val = 0 := by decide
theorem fqMul_85_zero : ∀ d : Fin 121, fqMul 85 d.val = 0 ↔ d.val = 0 := by decide
theorem opow121_lt : ∀ x : Fin 121, opow121 x.val < 24 := by decide
theorem opow121_spec : ∀ x : Fin 121, x.val ≠ 0 →
    mul85Iter (opow121 x.val) x.val = cosetRep (coset121 x.val) := by decide

theorem fqMul_62_inj (u v : Nat) (hu : u < 121) (hv : v < 121)
    (h : fqMul 62 u = fqMul 62 v) : u = v := by
  have hsub : fqSub (fqMul 62 v) (fqMul 62 u) = 0 := by
    rw [h]; exact (fqSub_eq_zero_iff _ _ (fqMul_lt _ _) (fqMul_lt _ _)).mpr rfl
  rw [fqSub_mul62 u v hu hv] at hsub
  have hd0 := (fqMul_62_zero ⟨fqSub v u, fqSub_lt v u⟩).mp hsub
  exact ((fqSub_eq_zero_iff v u hv hu).mp hd0).symm

theorem fqMul_85_inj (u v : Nat) (hu : u < 121) (hv : v < 121)
    (h : fqMul 85 u = fqMul 85 v) : u = v := by
  have hsub : fqSub (fqMul 85 v) (fqMul 85 u) = 0 := by
    rw [h]; exact (fqSub_eq_zero_iff _ _ (fqMul_lt _ _) (fqMul_lt _ _)).mpr rfl
  rw [fqSub_mul85 u v hu hv] at hsub
  have hd0 := (fqMul_85_zero ⟨fqSub v u, fqSub_lt v u⟩).mp hsub
  exact ((fqSub_eq_zero_iff v u hv hu).mp hd0).symm

/-! ### Irreflexivity & Symmetry of `adj610` -/

theorem adj605_irr (u : Nat) : adj605 u u = false := by
  unfold adj605; simp only [beq_self_eq_true, ite_true]

private theorem c5_symm : ∀ a b : Fin 5,
    (((b.val + 5 - a.val) % 5 == 2) || ((b.val + 5 - a.val) % 5 == 3)) =
    (((a.val + 5 - b.val) % 5 == 2) || ((a.val + 5 - b.val) % 5 == 3)) := by decide

theorem adj605_symm (u v : Nat) (hu : u < 605) (hv : v < 605) : adj605 u v = adj605 v u := by
  if huv : u = v then
    subst huv; rfl
  else
    unfold adj605
    have hvu : v ≠ u := Ne.symm huv
    simp only [beq_iff_eq, huv, hvu, ite_false]
    if hxy : u % 121 = v % 121 then
      have hxy' : u % 121 = v % 121 := hxy
      simp only [hxy', ite_true]
      exact c5_symm ⟨u / 121, by omega⟩ ⟨v / 121, by omega⟩
    else
      have hyx : v % 121 ≠ u % 121 := Ne.symm hxy
      simp only [hxy, hyx, ite_false]
      have hneg := fqSub_antisym (u % 121) (v % 121) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      rw [hneg, coset121_neg ⟨fqSub (v % 121) (u % 121), fqSub_lt _ _⟩]
      have hcomm : coset121 (fqSub (v % 121) (u % 121)) + u / 121 + v / 121 =
                   coset121 (fqSub (v % 121) (u % 121)) + v / 121 + u / 121 := by omega
      rw [hcomm]

theorem adj610Nat_irr (u : Nat) : adj610Nat u u = false := by
  unfold adj610Nat
  if h : u < 605 then
    simp only [h, ite_true, adj605_irr]
  else
    simp only [h, ite_false]
    simp

theorem adj610Nat_symm (u v : Nat) (hu : u < 610) (hv : v < 610) :
    adj610Nat u v = adj610Nat v u := by
  unfold adj610Nat
  if h1 : u < 605 then
    if h2 : v < 605 then
      simp only [h1, h2, ite_true]; exact adj605_symm u v h1 h2
    else
      simp only [h1, h2, ite_true, ite_false]
  else
    if h2 : v < 605 then
      simp only [h1, h2, ite_true, ite_false]
    else
      simp only [h1, h2, ite_false]
      exact c5_symm ⟨u - 605, by omega⟩ ⟨v - 605, by omega⟩

/-! ### Generic Affine-Block Automorphism Lift -/

def mkAut (r : Nat) (φ : Nat → Nat) (u : Nat) : Nat :=
  if u < 605 then 121 * ((u / 121 + r) % 5) + φ (u % 121)
  else 605 + (u - 605 + r) % 5

theorem mkAut_lt (r : Nat) (φ : Nat → Nat) (hφ : ∀ x, x < 121 → φ x < 121)
    (u : Nat) : mkAut r φ u < 610 := by
  unfold mkAut
  if h : u < 605 then
    simp only [h, ite_true]
    have h1 := hφ (u % 121) (Nat.mod_lt _ (by omega))
    omega
  else
    simp only [h, ite_false]; omega

theorem mkAut_base_lt (r : Nat) (φ : Nat → Nat) (hφ : ∀ x, x < 121 → φ x < 121)
    (u : Nat) (hu : u < 605) : mkAut r φ u < 605 := by
  unfold mkAut; simp only [hu, ite_true]
  have h1 := hφ (u % 121) (Nat.mod_lt _ (by omega))
  omega

theorem mkAut_inj (r : Nat) (φ : Nat → Nat)
    (hφ : ∀ x, x < 121 → φ x < 121)
    (hinj : ∀ x y, x < 121 → y < 121 → φ x = φ y → x = y)
    (u v : Nat) (hu : u < 610) (hv : v < 610)
    (heq : mkAut r φ u = mkAut r φ v) : u = v := by
  unfold mkAut at heq
  if h1 : u < 605 then
    have hφu := hφ (u % 121) (Nat.mod_lt _ (by omega))
    if h2 : v < 605 then
      have hφv := hφ (v % 121) (Nat.mod_lt _ (by omega))
      simp only [h1, h2, ite_true] at heq
      have hblk : (u / 121 + r) % 5 = (v / 121 + r) % 5 := by omega
      have hmod : φ (u % 121) = φ (v % 121) := by omega
      have hxy := hinj (u % 121) (v % 121) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod
      omega
    else
      simp only [h1, h2, ite_true, ite_false] at heq; omega
  else
    if h2 : v < 605 then
      have hφv := hφ (v % 121) (Nat.mod_lt _ (by omega))
      simp only [h1, h2, ite_true, ite_false] at heq; omega
    else
      simp only [h1, h2, ite_false] at heq; omega

theorem mkAut_preserves (r : Nat) (φ : Nat → Nat)
    (hφ : ∀ x, x < 121 → φ x < 121)
    (hinj : ∀ x y, x < 121 → y < 121 → φ x = φ y → x = y)
    (hcos : ∀ x y, x < 121 → y < 121 → x ≠ y →
      coset121 (fqSub (φ y) (φ x)) = (coset121 (fqSub y x) + 3 * (r % 5)) % 5)
    (u v : Nat) (hu : u < 610) (hv : v < 610) :
    adj610Nat (mkAut r φ u) (mkAut r φ v) = adj610Nat u v := by
  if h1 : u < 605 then
    have hfu := mkAut_base_lt r φ hφ u h1
    have hφu := hφ (u % 121) (Nat.mod_lt _ (by omega))
    have hdu : (mkAut r φ u) / 121 = (u / 121 + r) % 5 := by unfold mkAut; simp only [h1, ite_true]; omega
    have hmu : (mkAut r φ u) % 121 = φ (u % 121) := by unfold mkAut; simp only [h1, ite_true]; omega
    if h2 : v < 605 then
      have hfv := mkAut_base_lt r φ hφ v h2
      have hφv := hφ (v % 121) (Nat.mod_lt _ (by omega))
      have hdv : (mkAut r φ v) / 121 = (v / 121 + r) % 5 := by unfold mkAut; simp only [h2, ite_true]; omega
      have hmv : (mkAut r φ v) % 121 = φ (v % 121) := by unfold mkAut; simp only [h2, ite_true]; omega
      unfold adj610Nat
      simp only [h1, h2, hfu, hfv, ite_true]
      if huv : u = v then
        subst huv; simp [adj605_irr]
      else
        have hne : mkAut r φ u ≠ mkAut r φ v := fun hc => huv (mkAut_inj r φ hφ hinj u v hu hv hc)
        unfold adj605
        simp only [beq_iff_eq, huv, hne, ite_false, hdu, hmu, hdv, hmv]
        if hxy : u % 121 = v % 121 then
          simp only [hxy, ite_true]
          have hda : ((v / 121 + r) % 5 + 5 - (u / 121 + r) % 5) % 5 = (v / 121 + 5 - u / 121) % 5 := by omega
          rw [hda]
        else
          have hfxy : φ (u % 121) ≠ φ (v % 121) :=
            fun hc => hxy (hinj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hc)
          simp only [hxy, hfxy, ite_false]
          rw [hcos (u % 121) (v % 121) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hxy]
          have hmod5 : ((coset121 (fqSub (v % 121) (u % 121)) + 3 * (r % 5)) % 5 + (u / 121 + r) % 5 + (v / 121 + r) % 5) % 5 =
                       (coset121 (fqSub (v % 121) (u % 121)) + u / 121 + v / 121) % 5 := by omega
          rw [hmod5]
    else
      have hfv : ¬ (mkAut r φ v < 605) := by unfold mkAut; simp only [h2, ite_false]; omega
      have hv' : mkAut r φ v - 605 = (v - 605 + r) % 5 := by unfold mkAut; simp only [h2, ite_false]; omega
      unfold adj610Nat
      simp only [h1, h2, hfu, hfv, ite_true, ite_false, hdu, hv']
      have hd : ((u / 121 + r) % 5 + 5 - (v - 605 + r) % 5) % 5 = (u / 121 + 5 - (v - 605)) % 5 := by omega
      rw [hd]
  else
    have hfu : ¬ (mkAut r φ u < 605) := by unfold mkAut; simp only [h1, ite_false]; omega
    have hu' : mkAut r φ u - 605 = (u - 605 + r) % 5 := by unfold mkAut; simp only [h1, ite_false]; omega
    if h2 : v < 605 then
      have hfv := mkAut_base_lt r φ hφ v h2
      have hφv := hφ (v % 121) (Nat.mod_lt _ (by omega))
      have hdv : (mkAut r φ v) / 121 = (v / 121 + r) % 5 := by unfold mkAut; simp only [h2, ite_true]; omega
      unfold adj610Nat
      simp only [h1, h2, hfu, hfv, ite_true, ite_false, hu', hdv]
      have hd : ((v / 121 + r) % 5 + 5 - (u - 605 + r) % 5) % 5 = (v / 121 + 5 - (u - 605)) % 5 := by omega
      rw [hd]
    else
      have hfv : ¬ (mkAut r φ v < 605) := by unfold mkAut; simp only [h2, ite_false]; omega
      have hv' : mkAut r φ v - 605 = (v - 605 + r) % 5 := by unfold mkAut; simp only [h2, ite_false]; omega
      unfold adj610Nat
      simp only [h1, h2, hfu, hfv, ite_false, hu', hv']
      have hd : ((v - 605 + r) % 5 + 5 - (u - 605 + r) % 5) % 5 = (v - 605 + 5 - (u - 605)) % 5 := by omega
      rw [hd]

/-! ### The Five Concrete Full-Graph Automorphism Families (`|Aut| ≥ 29,040`) -/

def transT (t : Nat) : Nat → Nat := mkAut 0 (fun x => fqAdd x t)
def shiftR1 : Nat → Nat := mkAut 1 (fun x => fqMul 62 x)
def stabH1  : Nat → Nat := mkAut 0 (fun x => fqMul 85 x)
def frob    : Nat → Nat := mkAut 0 fqPow11
def swapBase (c : Nat) : Nat → Nat := mkAut 0 (fun x => fqSub c x)

def powR : Nat → Nat → Nat
  | 0, u => u
  | r + 1, u => shiftR1 (powR r u)

def powH : Nat → Nat → Nat
  | 0, u => u
  | h + 1, u => stabH1 (powH h u)

theorem transT_lt (t u : Nat) : transT t u < 610 :=
  mkAut_lt 0 _ (fun x _ => fqAdd_lt x t) u

theorem transT_inj (t u v : Nat) (hu : u < 610) (hv : v < 610)
    (heq : transT t u = transT t v) : u = v :=
  mkAut_inj 0 _ (fun x _ => fqAdd_lt x t) (fun x y hx hy h => fqAdd_inj t x y hx hy h) u v hu hv heq

theorem transT_aut (t u v : Nat) (hu : u < 610) (hv : v < 610) :
    adj610Nat (transT t u) (transT t v) = adj610Nat u v :=
  mkAut_preserves 0 _ (fun x _ => fqAdd_lt x t) (fun x y hx hy h => fqAdd_inj t x y hx hy h)
    (fun x y hx hy _ => by
      rw [fqSub_add x y t hx hy]
      have hlt : coset121 (fqSub y x) < 5 := coset121_lt5 ⟨fqSub y x, fqSub_lt y x⟩; omega) u v hu hv

theorem shiftR1_lt (u : Nat) : shiftR1 u < 610 :=
  mkAut_lt 1 _ (fun x _ => fqMul_lt _ x) u

theorem shiftR1_inj (u v : Nat) (hu : u < 610) (hv : v < 610) (heq : shiftR1 u = shiftR1 v) : u = v :=
  mkAut_inj 1 _ (fun x _ => fqMul_lt _ x) fqMul_62_inj u v hu hv heq

theorem shiftR1_aut (u v : Nat) (hu : u < 610) (hv : v < 610) :
    adj610Nat (shiftR1 u) (shiftR1 v) = adj610Nat u v :=
  mkAut_preserves 1 _ (fun x _ => fqMul_lt _ x) fqMul_62_inj
    (fun x y hx hy hne => by
      rw [fqSub_mul62 x y hx hy]
      have hdn : fqSub y x ≠ 0 := fun h0 => hne ((fqSub_eq_zero_iff y x hy hx).mp h0).symm
      exact coset121_62 ⟨fqSub y x, fqSub_lt y x⟩ hdn) u v hu hv

theorem powR_lt : ∀ (r u : Nat), u < 610 → powR r u < 610
  | 0, _, hu => hu
  | r + 1, u, _ => shiftR1_lt (powR r u)

theorem powR_inj : ∀ (r u v : Nat), u < 610 → v < 610 → powR r u = powR r v → u = v
  | 0, _, _, _, _, heq => heq
  | r + 1, u, v, hu, hv, heq =>
    powR_inj r u v hu hv (shiftR1_inj _ _ (powR_lt r u hu) (powR_lt r v hv) heq)

theorem powR_aut : ∀ (r u v : Nat), u < 610 → v < 610 →
    adj610Nat (powR r u) (powR r v) = adj610Nat u v
  | 0, _, _, _, _ => rfl
  | r + 1, u, v, hu, hv => by
    unfold powR
    rw [shiftR1_aut _ _ (powR_lt r u hu) (powR_lt r v hv), powR_aut r u v hu hv]

theorem stabH1_lt (u : Nat) : stabH1 u < 610 :=
  mkAut_lt 0 _ (fun x _ => fqMul_lt _ x) u

theorem stabH1_inj (u v : Nat) (hu : u < 610) (hv : v < 610) (heq : stabH1 u = stabH1 v) : u = v :=
  mkAut_inj 0 _ (fun x _ => fqMul_lt _ x) fqMul_85_inj u v hu hv heq

theorem stabH1_aut (u v : Nat) (hu : u < 610) (hv : v < 610) :
    adj610Nat (stabH1 u) (stabH1 v) = adj610Nat u v :=
  mkAut_preserves 0 _ (fun x _ => fqMul_lt _ x) fqMul_85_inj
    (fun x y hx hy hne => by
      rw [fqSub_mul85 x y hx hy]
      have hdn : fqSub y x ≠ 0 := fun h0 => hne ((fqSub_eq_zero_iff y x hy hx).mp h0).symm
      have hc : coset121 (fqMul 85 (fqSub y x)) = coset121 (fqSub y x) :=
        coset121_85 ⟨fqSub y x, fqSub_lt y x⟩ hdn
      have hlt : coset121 (fqSub y x) < 5 := coset121_lt5 ⟨fqSub y x, fqSub_lt y x⟩
      rw [hc]; omega) u v hu hv

theorem powH_lt : ∀ (h u : Nat), u < 610 → powH h u < 610
  | 0, _, hu => hu
  | h + 1, u, _ => stabH1_lt (powH h u)

theorem powH_inj : ∀ (h u v : Nat), u < 610 → v < 610 → powH h u = powH h v → u = v
  | 0, _, _, _, _, heq => heq
  | h + 1, u, v, hu, hv, heq =>
    powH_inj h u v hu hv (stabH1_inj _ _ (powH_lt h u hu) (powH_lt h v hv) heq)

theorem powH_aut : ∀ (h u v : Nat), u < 610 → v < 610 →
    adj610Nat (powH h u) (powH h v) = adj610Nat u v
  | 0, _, _, _, _ => rfl
  | h + 1, u, v, hu, hv => by
    unfold powH
    rw [stabH1_aut _ _ (powH_lt h u hu) (powH_lt h v hv), powH_aut h u v hu hv]

theorem powH_base (h u : Nat) (hu : u < 605) :
    powH h u = 121 * (u / 121) + mul85Iter h (u % 121) := by
  induction h with
  | zero => simp [powH, mul85Iter]; omega
  | succ h ih =>
    unfold powH stabH1 mkAut mul85Iter
    rw [ih]
    have hm : mul85Iter h (u % 121) < 121 := by
      cases h with
      | zero => exact Nat.mod_lt _ (by omega)
      | succ _ => exact fqMul_lt _ _
    have hlt : 121 * (u / 121) + mul85Iter h (u % 121) < 605 := by omega
    simp only [hlt, ite_true]
    have hd : (121 * (u / 121) + mul85Iter h (u % 121)) / 121 = u / 121 := by omega
    have hmod : (121 * (u / 121) + mul85Iter h (u % 121)) % 121 = mul85Iter h (u % 121) := by omega
    rw [hd, hmod]
    have hblk : (u / 121 + 0) % 5 = u / 121 := by omega
    rw [hblk]

theorem powH_apex (h u : Nat) (hu : 605 ≤ u) (hu2 : u < 610) : powH h u = u := by
  induction h with
  | zero => rfl
  | succ h ih =>
    unfold powH stabH1 mkAut
    rw [ih]
    have hnot : ¬ (u < 605) := by omega
    simp only [hnot, ite_false]
    omega

theorem frob_lt (u : Nat) : frob u < 610 :=
  mkAut_lt 0 _ (fun x _ => fqPow11_lt x) u

theorem frob_inj (u v : Nat) (hu : u < 610) (hv : v < 610) (heq : frob u = frob v) : u = v :=
  mkAut_inj 0 _ (fun x _ => fqPow11_lt x) fqPow11_inj u v hu hv heq

theorem frob_aut (u v : Nat) (hu : u < 610) (hv : v < 610) :
    adj610Nat (frob u) (frob v) = adj610Nat u v :=
  mkAut_preserves 0 _ (fun x _ => fqPow11_lt x) fqPow11_inj
    (fun x y hx hy _ => by
      have hc : coset121 (fqPow11 (fqSub y x)) = coset121 (fqSub y x) :=
        coset121_pow11 ⟨fqSub y x, fqSub_lt y x⟩
      have hlt : coset121 (fqSub y x) < 5 := coset121_lt5 ⟨fqSub y x, fqSub_lt y x⟩
      rw [fqSub_pow11 x y hx hy, hc]; omega) u v hu hv

theorem swapBase_lt (c u : Nat) : swapBase c u < 610 :=
  mkAut_lt 0 _ (fun x _ => fqSub_lt c x) u

theorem swapBase_inj (c u v : Nat) (hu : u < 610) (hv : v < 610)
    (heq : swapBase c u = swapBase c v) : u = v :=
  mkAut_inj 0 _ (fun x _ => fqSub_lt c x) (fun x y hx hy h => fqSub_inj_right c x y hx hy h) u v hu hv heq

theorem swapBase_aut (c u v : Nat) (hu : u < 610) (hv : v < 610) :
    adj610Nat (swapBase c u) (swapBase c v) = adj610Nat u v :=
  mkAut_preserves 0 _ (fun x _ => fqSub_lt c x) (fun x y hx hy h => fqSub_inj_right c x y hx hy h)
    (fun x y hx hy _ => by
      have hc : coset121 (fqNeg (fqSub y x)) = coset121 (fqSub y x) :=
        coset121_neg ⟨fqSub y x, fqSub_lt y x⟩
      have hlt : coset121 (fqSub y x) < 5 := coset121_lt5 ⟨fqSub y x, fqSub_lt y x⟩
      rw [fqSub_swap c x y hx hy, hc]; omega) u v hu hv

end LeapsInBounds.Proofs.Ramsey715.Graph
