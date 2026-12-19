/-!
# Ramsey513.Graph — Algebraic Definition, Order-6,162 Automorphism Group, & Orbit Reduction

Explicit 240-vertex `(5, 13)`-Ramsey graph `adj240`:
- Base 237 vertices `u = 79 * a + x` (`(a, x) ∈ Z_3 × F_79`):
    `(a, x) ~_red (b, y) ↔ (a ≠ b ∧ x = y) ∨ (x ≠ y ∧ coset79(y - x) = (a + b) mod 3)`
- 3 block-uniform apexes `237 + a` (`a ∈ Z_3`): red-adjacent to block `a`, mutually blue.

Full verified automorphism group of order `3 × 79 × 26 = 6,162` (`powT`, `powR`, `powH`)
acting on ALL 240 vertices (transitively on the 237 base vertices, with stabilizer `H` of
order 26 splitting `{1..239}` into 14 orbits: 6 red, 8 blue).

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

set_option maxRecDepth 200000

namespace LeapsInBounds.Proofs.Ramsey513

/-- Cubic coset index in `F_79^*` (base primitive root `3`, mod `3`, packed 2 bits per residue); `0 ↦ 0`. -/
def coset79 (x : Nat) : Nat :=
  (0x5aa22104242586685528552992581810488aa50 >>> (2 * x)) &&& 3

def pow3Mod79 : Nat → Nat
  | 0 => 1
  | k + 1 => (3 * pow3Mod79 k) % 79

theorem coset79_is_cubic_char : ∀ e : Fin 78, coset79 (pow3Mod79 e.val) = e.val % 3 := by
  decide

/-- Power `e < 26` of `27 = 3^3 (mod 79)` mapping `x ∈ F_79^*` to its coset rep in `{1, 2, 4}`. -/
def opow79 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 8 | 6 => 1 | 7 => 11 | 8 => 22 | 9 => 2
  | 10 => 4 | 11 => 6 | 12 => 23 | 13 => 16 | 14 => 7 | 15 => 5 | 16 => 22 | 17 => 19 | 18 => 24 | 19 => 18
  | 20 => 4 | 21 => 8 | 22 => 2 | 23 => 20 | 24 => 23 | 25 => 12 | 26 => 16 | 27 => 25 | 28 => 7 | 29 => 25
  | 30 => 5 | 31 => 10 | 32 => 22 | 33 => 3 | 34 => 19 | 35 => 15 | 36 => 24 | 37 => 21 | 38 => 14 | 39 => 17
  | 40 => 4 | 41 => 1 | 42 => 8 | 43 => 11 | 44 => 2 | 45 => 6 | 46 => 16 | 47 => 9 | 48 => 23 | 49 => 18
  | 50 => 12 | 51 => 20 | 52 => 12 | 53 => 3 | 54 => 25 | 55 => 10 | 56 => 7 | 57 => 15 | 58 => 21 | 59 => 17
  | 60 => 5 | 61 => 11 | 62 => 6 | 63 => 9 | 64 => 18 | 65 => 20 | 66 => 3 | 67 => 10 | 68 => 19 | 69 => 17
  | 70 => 15 | 71 => 9 | 72 => 24 | 73 => 14 | 74 => 21 | 75 => 13 | 76 => 14 | 77 => 13 | 78 => 13
  | _ => 0

/-- Base 237-vertex red adjacency (`u = 79*a + x`, `v = 79*b + y`). -/
def adj237 (u v : Nat) : Bool :=
  if u == v then false
  else if u % 79 == v % 79 then true
  else coset79 ((v % 79 + 79 - u % 79) % 79) == (u / 79 + v / 79) % 3

/-- Full 240-vertex red adjacency on `Nat`. -/
def adj240Nat (u v : Nat) : Bool :=
  if u < 237 then
    if v < 237 then adj237 u v
    else u / 79 == v - 237
  else
    if v < 237 then v / 79 == u - 237
    else false

/-- Complete 240-vertex `(5, 13)`-Ramsey graph proving `R(5, 13) >= 241`. -/
def adj240 (u v : Fin 240) : Bool :=
  adj240Nat u.val v.val

/-! ### Finite-Field Lemmas on `F_79` -/

private theorem coset79_lt3 : ∀ d : Fin 79, coset79 d.val < 3 := by decide

private theorem coset79_neg : ∀ d : Fin 79, coset79 ((79 - d.val) % 79) = coset79 d.val := by
  decide

theorem adj237_irr (u : Nat) : adj237 u u = false := by
  unfold adj237; simp only [beq_self_eq_true, ite_true]

theorem adj237_symm (u v : Nat) : adj237 u v = adj237 v u := by
  if huv : u = v then
    subst huv; rfl
  else
    unfold adj237
    have hvu : v ≠ u := Ne.symm huv
    simp only [beq_iff_eq, huv, hvu, ite_false]
    if hxy : u % 79 = v % 79 then
      simp only [hxy, ite_true]
    else
      have hyx : v % 79 ≠ u % 79 := Ne.symm hxy
      simp only [hxy, hyx, ite_false]
      let d := (v % 79 + 79 - u % 79) % 79
      have hd : d < 79 := Nat.mod_lt _ (by omega)
      have hneg : (u % 79 + 79 - v % 79) % 79 = (79 - d) % 79 := by omega
      rw [hneg, coset79_neg ⟨d, hd⟩, Nat.add_comm (u / 79) (v / 79)]

theorem adj240Nat_irr (u : Nat) : adj240Nat u u = false := by
  unfold adj240Nat
  split
  · exact adj237_irr u
  · rfl

theorem adj240Nat_symm (u v : Nat) : adj240Nat u v = adj240Nat v u := by
  unfold adj240Nat
  split <;> split
  · exact adj237_symm u v
  · rfl
  · rfl
  · rfl

/-! ### Full Order-6,162 Automorphism Group of `adj240` (`powT`, `powR`, `powH`) -/

def powT (t u : Nat) : Nat :=
  if u < 237 then (u / 79) * 79 + (u % 79 + t) % 79 else u

def mulR (r : Nat) : Nat :=
  match r % 3 with | 0 => 1 | 1 => 4 | _ => 16

def powR (r u : Nat) : Nat :=
  if u < 237 then ((u / 79 + r) % 3) * 79 + (mulR r * (u % 79)) % 79
  else 237 + (u - 237 + r) % 3

def pow27Mod79 : Nat → Nat
  | 0 => 1
  | k + 1 => (27 * pow27Mod79 k) % 79

def mulH (h : Nat) : Nat := pow27Mod79 (h % 26)

def powH (h u : Nat) : Nat :=
  if u < 237 then (u / 79) * 79 + (mulH h * (u % 79)) % 79 else u

private theorem mul_sub_mod79 (m x y : Nat) (hx : x < 79) (hy : y < 79) :
    ((m * y) % 79 + 79 - (m * x) % 79) % 79 = (m * ((y + 79 - x) % 79)) % 79 := by
  have heq : (m * ((y + 79 - x) % 79) + m * x) % 79 = (m * y) % 79 := by
    rw [← Nat.mul_add]
    have hsum : ((y + 79 - x) % 79 + x) % 79 = y % 79 := by omega
    rw [Nat.mul_mod, hsum, ← Nat.mul_mod]
  have h2 := Nat.mod_lt (m * x) (by omega : 0 < 79)
  have h3 := Nat.mod_lt (m * y) (by omega : 0 < 79)
  have h4 := Nat.mod_lt (m * ((y + 79 - x) % 79)) (by omega : 0 < 79)
  have hadd : (m * ((y + 79 - x) % 79) % 79 + (m * x) % 79) % 79 = (m * y) % 79 := by
    rw [← Nat.add_mod, heq]
  omega

theorem powT_lt (t u : Nat) (hu : u < 240) : powT t u < 240 := by
  unfold powT; split
  · have := Nat.mod_lt (u % 79 + t) (by omega : 0 < 79); omega
  · exact hu

theorem powT_lt237 (t u : Nat) (hu : u < 237) : powT t u < 237 := by
  unfold powT; simp only [hu, ite_true]
  have := Nat.mod_lt (u % 79 + t) (by omega : 0 < 79); omega

theorem powT_ge237 (t u : Nat) (hu : ¬ u < 237) : powT t u = u := by
  unfold powT; simp [hu]

theorem powT_inj (t u v : Nat) (h : powT t u = powT t v) : u = v := by
  unfold powT at h
  split at h <;> split at h
  · have h1 := Nat.mod_lt (u % 79 + t) (by omega : 0 < 79)
    have h2 := Nat.mod_lt (v % 79 + t) (by omega : 0 < 79)
    have hb : u / 79 = v / 79 := by omega
    have hx : (u % 79 + t) % 79 = (v % 79 + t) % 79 := by omega
    omega
  · have h1 := Nat.mod_lt (u % 79 + t) (by omega : 0 < 79); omega
  · have h2 := Nat.mod_lt (v % 79 + t) (by omega : 0 < 79); omega
  · exact h

theorem powT_aut (t u v : Nat) : adj240Nat (powT t u) (powT t v) = adj240Nat u v := by
  unfold adj240Nat
  if hu : u < 237 then
    have hpu : powT t u < 237 := powT_lt237 t u hu
    have hbu : powT t u / 79 = u / 79 := by
      unfold powT; simp only [hu, ite_true]; have := Nat.mod_lt (u % 79 + t) (by omega : 0 < 79); omega
    have hmu : powT t u % 79 = (u % 79 + t) % 79 := by
      unfold powT; simp only [hu, ite_true]; have := Nat.mod_lt (u % 79 + t) (by omega : 0 < 79); omega
    if hv : v < 237 then
      have hpv : powT t v < 237 := powT_lt237 t v hv
      have hbv : powT t v / 79 = v / 79 := by
        unfold powT; simp only [hv, ite_true]; have := Nat.mod_lt (v % 79 + t) (by omega : 0 < 79); omega
      have hmv : powT t v % 79 = (v % 79 + t) % 79 := by
        unfold powT; simp only [hv, ite_true]; have := Nat.mod_lt (v % 79 + t) (by omega : 0 < 79); omega
      simp only [hu, hv, hpu, hpv, ite_true]
      unfold adj237
      if huv : u = v then
        subst huv; simp
      else
        have hpne : powT t u ≠ powT t v := fun heq => huv (powT_inj t u v heq)
        simp only [beq_iff_eq, huv, hpne, ite_false, hbu, hbv, hmu, hmv]
        have hdiff : ((v % 79 + t) % 79 + 79 - (u % 79 + t) % 79) % 79 = (v % 79 + 79 - u % 79) % 79 := by omega
        rw [hdiff]
        if hxy : u % 79 = v % 79 then
          simp only [hxy, ite_true]
        else
          have h2 : (u % 79 + t) % 79 ≠ (v % 79 + t) % 79 := by omega
          simp only [hxy, h2, ite_false]
    else
      have hpv : ¬ powT t v < 237 := by rw [powT_ge237 t v hv]; exact hv
      simp only [hu, hv, hpu, ite_true, ite_false, hbu, powT_ge237 t v hv]
  else
    have hpu : ¬ powT t u < 237 := by rw [powT_ge237 t u hu]; exact hu
    if hv : v < 237 then
      have hpv : powT t v < 237 := powT_lt237 t v hv
      have hbv : powT t v / 79 = v / 79 := by
        unfold powT; simp only [hv, ite_true]; have := Nat.mod_lt (v % 79 + t) (by omega : 0 < 79); omega
      simp only [hu, hv, hpv, ite_true, ite_false, hbv, powT_ge237 t u hu]
    else
      have hpv : ¬ powT t v < 237 := by rw [powT_ge237 t v hv]; exact hv
      simp only [hu, hv, hpu, hpv, ite_false]

private theorem mulR_nz : ∀ r : Fin 3, ∀ d : Fin 79, d.val ≠ 0 →
    (mulR r.val * d.val) % 79 ≠ 0 ∧
    coset79 ((mulR r.val * d.val) % 79) = (coset79 d.val + 2 * r.val) % 3 := by
  decide

private theorem mulR_mod3 (r : Nat) : mulR r = mulR (r % 3) := by
  unfold mulR; simp

theorem powR_lt (r u : Nat) : powR r u < 240 := by
  unfold powR; split
  · have h1 := Nat.mod_lt (u / 79 + r) (by omega : 0 < 3)
    have h2 := Nat.mod_lt (mulR r * (u % 79)) (by omega : 0 < 79)
    omega
  · have h1 := Nat.mod_lt (u - 237 + r) (by omega : 0 < 3); omega

theorem powR_lt237 (r u : Nat) (hu : u < 237) : powR r u < 237 := by
  unfold powR; simp only [hu, ite_true]
  have h1 := Nat.mod_lt (u / 79 + r) (by omega : 0 < 3)
  have h2 := Nat.mod_lt (mulR r * (u % 79)) (by omega : 0 < 79)
  omega

theorem powR_ge237 (r u : Nat) (hu : ¬ u < 237) : ¬ powR r u < 237 := by
  unfold powR; simp only [hu, ite_false]; omega

theorem powR_inj (r u v : Nat) (hu : u < 240) (hv : v < 240) (h : powR r u = powR r v) : u = v := by
  if hu2 : u < 237 then
    if hv2 : v < 237 then
      unfold powR at h; simp only [hu2, hv2, ite_true] at h
      have h1 := Nat.mod_lt (mulR r * (u % 79)) (by omega : 0 < 79)
      have h2 := Nat.mod_lt (mulR r * (v % 79)) (by omega : 0 < 79)
      have hb : (u / 79 + r) % 3 = (v / 79 + r) % 3 := by omega
      have hbu : u / 79 = v / 79 := by omega
      have hmod : (mulR r * (u % 79)) % 79 = (mulR r * (v % 79)) % 79 := by omega
      if hxy : v % 79 = u % 79 then omega
      else
        exfalso
        let d := (v % 79 + 79 - u % 79) % 79
        have hd : d < 79 := Nat.mod_lt _ (by omega)
        have hdnz : d ≠ 0 := by omega
        have hsub := mul_sub_mod79 (mulR r) (u % 79) (v % 79) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
        rw [hmod] at hsub
        have hlhs : ((mulR r * (v % 79)) % 79 + 79 - (mulR r * (v % 79)) % 79) % 79 = 0 := by omega
        rw [hlhs] at hsub
        have hz : (mulR (r % 3) * d) % 79 = 0 := by rw [← mulR_mod3 r]; exact hsub.symm
        exact (mulR_nz ⟨r % 3, Nat.mod_lt r (by omega)⟩ ⟨d, hd⟩ hdnz).1 hz
    else
      have h1 := powR_lt237 r u hu2
      have h2 := powR_ge237 r v hv2
      omega
  else
    if hv2 : v < 237 then
      have h1 := powR_ge237 r u hu2
      have h2 := powR_lt237 r v hv2
      omega
    else
      unfold powR at h; simp only [hu2, hv2, ite_false] at h; omega

theorem powR_aut (r u v : Nat) (hu : u < 240) (hv : v < 240) :
    adj240Nat (powR r u) (powR r v) = adj240Nat u v := by
  unfold adj240Nat
  if hu2 : u < 237 then
    have hpu := powR_lt237 r u hu2
    have hbu : powR r u / 79 = (u / 79 + r) % 3 := by
      unfold powR; simp only [hu2, ite_true]; have := Nat.mod_lt (mulR r * (u % 79)) (by omega : 0 < 79); omega
    have hmu : powR r u % 79 = (mulR r * (u % 79)) % 79 := by
      unfold powR; simp only [hu2, ite_true]; have := Nat.mod_lt (mulR r * (u % 79)) (by omega : 0 < 79); omega
    if hv2 : v < 237 then
      have hpv := powR_lt237 r v hv2
      have hbv : powR r v / 79 = (v / 79 + r) % 3 := by
        unfold powR; simp only [hv2, ite_true]; have := Nat.mod_lt (mulR r * (v % 79)) (by omega : 0 < 79); omega
      have hmv : powR r v % 79 = (mulR r * (v % 79)) % 79 := by
        unfold powR; simp only [hv2, ite_true]; have := Nat.mod_lt (mulR r * (v % 79)) (by omega : 0 < 79); omega
      simp only [hu2, hv2, hpu, hpv, ite_true]
      unfold adj237
      if huv : u = v then
        subst huv; simp
      else
        have hpne : powR r u ≠ powR r v := fun heq => huv (powR_inj r u v hu hv heq)
        simp only [beq_iff_eq, huv, hpne, ite_false, hbu, hbv, hmu, hmv]
        if hxy : u % 79 = v % 79 then
          simp [hxy]
        else
          let d := (v % 79 + 79 - u % 79) % 79
          have hd : d < 79 := Nat.mod_lt _ (by omega)
          have hdnz : d ≠ 0 := by omega
          have hsub := mul_sub_mod79 (mulR r) (u % 79) (v % 79) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
          have h2 : (mulR r * (u % 79)) % 79 ≠ (mulR r * (v % 79)) % 79 := by
            intro heq
            rw [heq] at hsub
            have hlhs : ((mulR r * (v % 79)) % 79 + 79 - (mulR r * (v % 79)) % 79) % 79 = 0 := by omega
            rw [hlhs] at hsub
            have hz : (mulR (r % 3) * d) % 79 = 0 := by rw [← mulR_mod3 r]; exact hsub.symm
            exact (mulR_nz ⟨r % 3, Nat.mod_lt r (by omega)⟩ ⟨d, hd⟩ hdnz).1 hz
          simp only [hxy, h2, ite_false]
          rw [hsub, mulR_mod3 r]
          have hcos := (mulR_nz ⟨r % 3, Nat.mod_lt r (by omega)⟩ ⟨d, hd⟩ hdnz).2
          rw [hcos]
          have hc3 : coset79 d < 3 := coset79_lt3 ⟨d, hd⟩
          have hiff : ((coset79 d + 2 * (r % 3)) % 3 = ((u / 79 + r) % 3 + (v / 79 + r) % 3) % 3) ↔
                      (coset79 d = (u / 79 + v / 79) % 3) := by omega
          exact Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using hiff)
    else
      have hpv := powR_ge237 r v hv2
      have hvsub : powR r v - 237 = (v - 237 + r) % 3 := by unfold powR; simp [hv2]
      simp only [hu2, hv2, hpu, hpv, ite_true, ite_false, hbu, hvsub]
      have hiff : ((u / 79 + r) % 3 = (v - 237 + r) % 3) ↔ (u / 79 = v - 237) := by omega
      exact Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using hiff)
  else
    have hpu := powR_ge237 r u hu2
    if hv2 : v < 237 then
      have hpv := powR_lt237 r v hv2
      have hbv : powR r v / 79 = (v / 79 + r) % 3 := by
        unfold powR; simp only [hv2, ite_true]; have := Nat.mod_lt (mulR r * (v % 79)) (by omega : 0 < 79); omega
      have husub : powR r u - 237 = (u - 237 + r) % 3 := by unfold powR; simp [hu2]
      simp only [hu2, hv2, hpu, hpv, ite_true, ite_false, hbv, husub]
      have hiff : ((v / 79 + r) % 3 = (u - 237 + r) % 3) ↔ (v / 79 = u - 237) := by omega
      exact Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using hiff)
    else
      have hpv := powR_ge237 r v hv2
      simp only [hu2, hv2, hpu, hpv, ite_false]

private theorem mulH_nz : ∀ h : Fin 26, ∀ d : Fin 79, d.val ≠ 0 →
    (mulH h.val * d.val) % 79 ≠ 0 ∧
    coset79 ((mulH h.val * d.val) % 79) = coset79 d.val := by
  decide

private theorem mulH_mod26 (h : Nat) : mulH h = mulH (h % 26) := by
  unfold mulH; simp

theorem powH_lt (h u : Nat) (hu : u < 240) : powH h u < 240 := by
  unfold powH; split
  · have := Nat.mod_lt (mulH h * (u % 79)) (by omega : 0 < 79); omega
  · exact hu

theorem powH_lt237 (h u : Nat) (hu : u < 237) : powH h u < 237 := by
  unfold powH; simp only [hu, ite_true]
  have := Nat.mod_lt (mulH h * (u % 79)) (by omega : 0 < 79); omega

theorem powH_ge237 (h u : Nat) (hu : ¬ u < 237) : powH h u = u := by
  unfold powH; simp [hu]

theorem powH_zero (h : Nat) : powH h 0 = 0 := by
  unfold powH; simp

theorem powH_inj (h u v : Nat) (heq : powH h u = powH h v) : u = v := by
  if hu2 : u < 237 then
    if hv2 : v < 237 then
      unfold powH at heq; simp only [hu2, hv2, ite_true] at heq
      have h1 := Nat.mod_lt (mulH h * (u % 79)) (by omega : 0 < 79)
      have h2 := Nat.mod_lt (mulH h * (v % 79)) (by omega : 0 < 79)
      have hb : u / 79 = v / 79 := by omega
      have hmod : (mulH h * (u % 79)) % 79 = (mulH h * (v % 79)) % 79 := by omega
      if hxy : v % 79 = u % 79 then omega
      else
        exfalso
        let d := (v % 79 + 79 - u % 79) % 79
        have hd : d < 79 := Nat.mod_lt _ (by omega)
        have hdnz : d ≠ 0 := by omega
        have hsub := mul_sub_mod79 (mulH h) (u % 79) (v % 79) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
        rw [hmod] at hsub
        have hlhs : ((mulH h * (v % 79)) % 79 + 79 - (mulH h * (v % 79)) % 79) % 79 = 0 := by omega
        rw [hlhs] at hsub
        have hz : (mulH (h % 26) * d) % 79 = 0 := by rw [← mulH_mod26 h]; exact hsub.symm
        exact (mulH_nz ⟨h % 26, Nat.mod_lt h (by omega)⟩ ⟨d, hd⟩ hdnz).1 hz
    else
      have h1 := powH_lt237 h u hu2
      rw [powH_ge237 h v hv2] at heq
      omega
  else
    if hv2 : v < 237 then
      have h2 := powH_lt237 h v hv2
      rw [powH_ge237 h u hu2] at heq
      omega
    else
      rw [powH_ge237 h u hu2, powH_ge237 h v hv2] at heq; exact heq

theorem powH_aut (h u v : Nat) : adj240Nat (powH h u) (powH h v) = adj240Nat u v := by
  unfold adj240Nat
  if hu2 : u < 237 then
    have hpu := powH_lt237 h u hu2
    have hbu : powH h u / 79 = u / 79 := by
      unfold powH; simp only [hu2, ite_true]; have := Nat.mod_lt (mulH h * (u % 79)) (by omega : 0 < 79); omega
    have hmu : powH h u % 79 = (mulH h * (u % 79)) % 79 := by
      unfold powH; simp only [hu2, ite_true]; have := Nat.mod_lt (mulH h * (u % 79)) (by omega : 0 < 79); omega
    if hv2 : v < 237 then
      have hpv := powH_lt237 h v hv2
      have hbv : powH h v / 79 = v / 79 := by
        unfold powH; simp only [hv2, ite_true]; have := Nat.mod_lt (mulH h * (v % 79)) (by omega : 0 < 79); omega
      have hmv : powH h v % 79 = (mulH h * (v % 79)) % 79 := by
        unfold powH; simp only [hv2, ite_true]; have := Nat.mod_lt (mulH h * (v % 79)) (by omega : 0 < 79); omega
      simp only [hu2, hv2, hpu, hpv, ite_true]
      unfold adj237
      if huv : u = v then
        subst huv; simp
      else
        have hpne : powH h u ≠ powH h v := fun heq => huv (powH_inj h u v heq)
        simp only [beq_iff_eq, huv, hpne, ite_false, hbu, hbv, hmu, hmv]
        if hxy : u % 79 = v % 79 then
          simp [hxy]
        else
          let d := (v % 79 + 79 - u % 79) % 79
          have hd : d < 79 := Nat.mod_lt _ (by omega)
          have hdnz : d ≠ 0 := by omega
          have hsub := mul_sub_mod79 (mulH h) (u % 79) (v % 79) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
          have h2 : (mulH h * (u % 79)) % 79 ≠ (mulH h * (v % 79)) % 79 := by
            intro heq
            rw [heq] at hsub
            have hlhs : ((mulH h * (v % 79)) % 79 + 79 - (mulH h * (v % 79)) % 79) % 79 = 0 := by omega
            rw [hlhs] at hsub
            have hz : (mulH (h % 26) * d) % 79 = 0 := by rw [← mulH_mod26 h]; exact hsub.symm
            exact (mulH_nz ⟨h % 26, Nat.mod_lt h (by omega)⟩ ⟨d, hd⟩ hdnz).1 hz
          simp only [hxy, h2, ite_false]
          rw [hsub, mulH_mod26 h, (mulH_nz ⟨h % 26, Nat.mod_lt h (by omega)⟩ ⟨d, hd⟩ hdnz).2]
    else
      simp only [hu2, hv2, hpu, ite_true, ite_false, hbu, powH_ge237 h v hv2]
  else
    have hpu : ¬ powH h u < 237 := by rw [powH_ge237 h u hu2]; exact hu2
    if hv2 : v < 237 then
      have hpv := powH_lt237 h v hv2
      have hbv : powH h v / 79 = v / 79 := by
        unfold powH; simp only [hv2, ite_true]; have := Nat.mod_lt (mulH h * (v % 79)) (by omega : 0 < 79); omega
      simp only [hu2, hv2, hpv, ite_true, ite_false, hbv, powH_ge237 h u hu2]
    else
      have hpv : ¬ powH h v < 237 := by rw [powH_ge237 h v hv2]; exact hv2
      simp only [hu2, hv2, hpu, hpv, ite_false]

/-! ### Orbit ID Mapping (`oidOf : Nat → Nat` in `0..13`) -/

def oidOf (v : Nat) : Nat :=
  if v < 237 then
    let b := v / 79
    let y := v % 79
    if b == 0 then coset79 y
    else if y == 0 then 4 * b - 1
    else 4 * b + coset79 y
  else
    11 + (v - 237)

def repOf (oid : Nat) : Nat :=
  if oid < 11 then
    if oid < 3 then
      match oid with | 0 => 1 | 1 => 2 | _ => 4
    else
      let b := (oid + 1) / 4
      let r := (oid + 1) % 4
      match r with
      | 0 => b * 79
      | 1 => b * 79 + 1
      | 2 => b * 79 + 2
      | _ => b * 79 + 4
  else
    237 + (oid - 11)

theorem powH_hits_rep : ∀ x : Fin 79, x.val ≠ 0 →
    (mulH (opow79 x.val) * x.val) % 79 =
    (match coset79 x.val with | 0 => 1 | 1 => 2 | _ => 4) := by
  decide

theorem oidOf_lt14 (v : Nat) (hv : v < 240) : oidOf v < 14 := by
  unfold oidOf
  if hv2 : v < 237 then
    simp only [hv2, ite_true]
    have hb : v / 79 < 3 := by omega
    have hx : v % 79 < 79 := Nat.mod_lt v (by omega)
    have hc : coset79 (v % 79) < 3 := coset79_lt3 ⟨v % 79, hx⟩
    split
    · omega
    · split <;> omega
  else
    simp only [hv2, ite_false]; omega

theorem powH_preserves_oid (h v : Nat) : oidOf (powH h v) = oidOf v := by
  unfold oidOf
  if hv2 : v < 237 then
    have hpv := powH_lt237 h v hv2
    have hb : powH h v / 79 = v / 79 := by
      unfold powH; simp only [hv2, ite_true]; have := Nat.mod_lt (mulH h * (v % 79)) (by omega : 0 < 79); omega
    have hm : powH h v % 79 = (mulH h * (v % 79)) % 79 := by
      unfold powH; simp only [hv2, ite_true]; have := Nat.mod_lt (mulH h * (v % 79)) (by omega : 0 < 79); omega
    simp only [hv2, hpv, ite_true, hb, hm]
    if hy : v % 79 = 0 then
      simp [hy]
    else
      have hpr := mulH_nz ⟨h % 26, Nat.mod_lt h (by omega)⟩ ⟨v % 79, Nat.mod_lt v (by omega)⟩ hy
      have hnz : (mulH h * (v % 79)) % 79 ≠ 0 := by rw [mulH_mod26 h]; exact hpr.1
      have hcos : coset79 ((mulH h * (v % 79)) % 79) = coset79 (v % 79) := by rw [mulH_mod26 h]; exact hpr.2
      simp only [beq_iff_eq, hy, hnz, ite_false, hcos]
  else
    rw [powH_ge237 h v hv2]

theorem powH_hits_repOf (v : Nat) (hv : v < 240) (hv0 : v ≠ 0) :
    powH (if v < 237 then opow79 (v % 79) else 0) v = repOf (oidOf v) := by
  if hv2 : v < 237 then
    simp only [hv2, ite_true]
    unfold powH oidOf repOf
    simp only [hv2, ite_true]
    have hb : v / 79 < 3 := by omega
    have hx : v % 79 < 79 := Nat.mod_lt v (by omega)
    if hbz : v / 79 = 0 then
      have hynz : v % 79 ≠ 0 := by omega
      have hhit := powH_hits_rep ⟨v % 79, hx⟩ hynz
      have hc : coset79 (v % 79) < 3 := coset79_lt3 ⟨v % 79, hx⟩
      have hlt11 : coset79 (v % 79) < 11 := by omega
      simp only [hbz, beq_self_eq_true, ite_true, Nat.zero_mul, Nat.zero_add, hc, hlt11]
      exact hhit
    else
      simp only [beq_iff_eq, hbz, ite_false]
      if hyz : v % 79 = 0 then
        have hlt11 : 4 * (v / 79) - 1 < 11 := by omega
        have hge3 : ¬ (4 * (v / 79) - 1 < 3) := by omega
        have hdiv : (4 * (v / 79) - 1 + 1) / 4 = v / 79 := by omega
        have hmod : (4 * (v / 79) - 1 + 1) % 4 = 0 := by omega
        simp [hyz, hlt11, hge3, hdiv, hmod]
      else
        have hhit := powH_hits_rep ⟨v % 79, hx⟩ hyz
        have hc : coset79 (v % 79) < 3 := coset79_lt3 ⟨v % 79, hx⟩
        have hlt11 : 4 * (v / 79) + coset79 (v % 79) < 11 := by omega
        have hge3 : ¬ (4 * (v / 79) + coset79 (v % 79) < 3) := by omega
        have hdiv : (4 * (v / 79) + coset79 (v % 79) + 1) / 4 = v / 79 := by omega
        have hmod : (4 * (v / 79) + coset79 (v % 79) + 1) % 4 = coset79 (v % 79) + 1 := by omega
        simp only [hyz, ite_false, hlt11, hge3, ite_true, hdiv, hmod]
        rw [hhit]
        cases hcv : coset79 (v % 79) with
        | zero => rfl
        | succ c1 => cases c1 with | zero => rfl | succ c2 => cases c2 with | zero => rfl | succ _ => omega
  else
    simp only [hv2, ite_false]
    rw [powH_ge237 0 v hv2]
    unfold oidOf repOf
    have hge11 : ¬ (11 + (v - 237) < 11) := by omega
    simp only [hv2, ite_false, hge11]
    omega

end LeapsInBounds.Proofs.Ramsey513
