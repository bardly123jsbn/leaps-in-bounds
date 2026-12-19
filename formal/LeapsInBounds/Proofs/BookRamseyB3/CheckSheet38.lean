module

public import LeapsInBounds.Proofs.BookRamseyB3.Charges38

@[expose] public section

/-! Boolean tests over the degree ranges, with theorems removing the
ordering assumptions and interpolating between the two mass endpoints. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At38
variable (w : Sheet)

def every (n : ℕ) (f : ℤ → Bool) : Bool :=
  (List.range (n+1)).all fun i => f i

theorem every_use {n : ℕ} {f : ℤ → Bool} (h : every n f = true) {x : ℤ}
    (hx : 0 ≤ x) (hn : x ≤ (n:ℤ)) : f x = true := by
  have u := List.all_eq_true.mp h x.toNat (List.mem_range.mpr (by omega))
  simpa only [Int.toNat_of_nonneg hx] using u

def checkPair (x y : ℤ) : Bool :=
  decide (cost w x y 0 1 ≤ 0) &&
  every x.toNat fun c => decide (c ≤ x+y-20 → cost w x y c 0 ≤ 0)

def checkEdges : Bool :=
  every w.top fun x =>
    decide (0 ≤ mult w x) && decide (positive w x w.low) && decide (positive w x w.high) &&
    every w.top fun y => if x ≤ y then checkPair w x y else true

def checkFace (x y z : ℤ) : Bool :=
  [1,2].all fun a => [1,2].all fun b => [1,2].all fun c =>
    decide (possible x y z a b c → faceCost w x y z a b c ≤ 0)

def line (x : ℤ) : Bool :=
  every w.top fun y => if x ≤ y then
    every w.top fun z => if y ≤ z ∧ x+y+z ≤ 46 then checkFace w x y z else true
  else true

def checkFaces : Bool := every w.top (line w)

def checkTetra : Bool :=
  every w.top fun x => every w.top fun y => if x ≤ y then
    every w.top fun z => if y ≤ z then
      every w.top fun t => decide (z ≤ t → x+y+z+t ≤ 46 → tetra w x y z t ≤ 0)
    else true
  else true

theorem edgeCert (he : checkEdges w = true) :
    ∀ x : ℤ, stop w x → 0 ≤ mult w x ∧
      positive w x w.low ∧ positive w x w.high ∧
      ∀ y : ℤ, stop w y → x ≤ y → checkPair w x y = true := by
  intro x hx
  have p := every_use he hx.1 hx.2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at p
  refine ⟨p.1.1.1,p.1.1.2,p.1.2,?_⟩
  intro y hy le
  simpa only [ite_eq_left le] using every_use p.2 hy.1 hy.2

theorem pairCert (he : checkEdges w = true) (x y : ℤ) (hx : stop w x) (hy : stop w y) :
    cost w x y 0 1 ≤ 0 ∧
      ∀ c : ℤ, 0 ≤ c → c ≤ x → c ≤ y → c ≤ x+y-20 → cost w x y c 0 ≤ 0 := by
  have sorted (u v : ℤ) (hu : stop w u) (hv : stop w v) (le : u ≤ v) :
      cost w u v 0 1 ≤ 0 ∧
        ∀ c : ℤ, 0 ≤ c → c ≤ u → c ≤ u+v-20 → cost w u v c 0 ≤ 0 := by
    have p := (edgeCert w he u hu).2.2.2 v hv le
    simp only [checkPair, Bool.and_eq_true,decide_eq_true_eq] at p
    refine ⟨p.1,?_⟩
    intro c hc cu
    exact of_decide_eq_true (every_use p.2 hc (by omega))
  rcases le_total x y with xy|yx
  · obtain ⟨a,c⟩ := sorted x y hx hy xy
    exact ⟨a,fun u h l _ => c u h l⟩
  · obtain ⟨a,c⟩ := sorted y x hy hx yx
    rw [reverse_cost w x y 0 1,add_comm x y]
    refine ⟨a,?_⟩
    intro u h _ l
    rw [reverse_cost w x y u 0]
    exact c u h l

theorem sortedCert (hf : checkFaces w = true)
    {x y z a b c : ℤ} (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (t : possible x y z a b c) (xy : x ≤ y) (yz : y ≤ z) : faceCost w x y z a b c ≤ 0 := by
  have original := t
  obtain ⟨s,A,B,C,_⟩ := t
  unfold smallSide at A B C
  have sum : x+y+z ≤ 46 := by omega
  have f := every_use hf hx.1 hx.2
  unfold line at f
  have g := every_use f hy.1 hy.2
  rw [ite_eq_left xy] at g
  have h := every_use g hz.1 hz.2
  rw [ite_eq_left (And.intro yz sum)] at h
  have one (u v m n : ℤ) (p : smallSide u v m n) : m ∈ ([1,2] : List ℤ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact p.imp_right And.left
  have i := List.all_eq_true.mp h a (one _ _ _ _ A)
  have j := List.all_eq_true.mp i b (one _ _ _ _ B)
  have k := List.all_eq_true.mp j c (one _ _ _ _ C)
  exact of_decide_eq_true k original

theorem faceCert (hf : checkFaces w = true)
    {x y z a b c : ℤ} (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (t : possible x y z a b c) : faceCost w x y z a b c ≤ 0 := by
  have first {u v d r s l : ℤ} (hu : stop w u) (hv : stop w v) (hd : stop w d)
      (p : possible u v d r s l) (uv : u ≤ v) (ud : u ≤ d) :
      faceCost w u v d r s l ≤ 0 := by
    rcases le_total v d with le|le
    · exact sortedCert w hf hu hv hd p uv le
    · rw [swapCost w]
      exact sortedCert w hf hu hd hv (swapPossible p) ud le
  by_cases h : x ≤ y ∧ x ≤ z
  · exact first hx hy hz t h.1 h.2
  rw [cycleCost w]
  by_cases q : y ≤ z
  · exact first hy hz hx (cyclePossible t) q (by omega)
  rw [cycleCost w]
  exact first hz hx hy (cyclePossible (cyclePossible t)) (by omega) (by omega)

theorem sortedTetra (hk : checkTetra w = true)
    {x y z t : ℤ} (hx : stop w x) (hy : stop w y) (hz : stop w z) (ht : stop w t)
    (tot : x+y+z+t ≤ 46) (xy : x ≤ y) (yz : y ≤ z) (zt : z ≤ t) : tetra w x y z t ≤ 0 := by
  have f := every_use hk hx.1 hx.2
  have g := every_use f hy.1 hy.2
  rw [ite_eq_left xy] at g
  have h := every_use g hz.1 hz.2
  rw [ite_eq_left yz] at h
  exact of_decide_eq_true (every_use h ht.1 ht.2) zt tot

theorem rotTetra (x y z t : ℤ) : tetra w x y z t = tetra w y z t x := by
  unfold tetra dense
  rw [cycleCost w x y z,swapCost w z x t,swapCost w x y t,cycleCost w x t y]
  ring

theorem rotTail (x y z t : ℤ) : tetra w x y z t = tetra w x z t y := by
  unfold tetra dense
  rw [cycleCost w y z t,cycleCost w z x t,swapCost w x t z,swapCost w x y z,cycleCost w t x y]
  ring

theorem swapTail (x y z t : ℤ) : tetra w x y z t = tetra w x y t z := by
  unfold tetra dense
  rw [swapCost w y z t,swapCost w z x t,cycleCost w z t x]
  ring

theorem tetraCert (hk : checkTetra w = true)
    {x y z t : ℤ} (hx : stop w x) (hy : stop w y) (hz : stop w z) (ht : stop w t)
    (tot : x+y+z+t ≤ 46) : tetra w x y z t ≤ 0 := by
  have two {a b c d : ℤ} (ha : stop w a) (hb : stop w b) (hc : stop w c) (hd : stop w d)
      (s : a+b+c+d ≤ 46) (ab : a ≤ b) (bc : b ≤ c) (bd : b ≤ d) :
      tetra w a b c d ≤ 0 := by
    rcases le_total c d with l|l
    · exact sortedTetra w hk ha hb hc hd s ab bc l
    rw [swapTail w]
    exact sortedTetra w hk ha hb hd hc (by omega) ab bd l
  have one {a b c d : ℤ} (ha : stop w a) (hb : stop w b) (hc : stop w c) (hd : stop w d)
      (s : a+b+c+d ≤ 46) (ab : a ≤ b) (ac : a ≤ c) (ad : a ≤ d) :
      tetra w a b c d ≤ 0 := by
    by_cases h : b ≤ c ∧ b ≤ d
    · exact two ha hb hc hd s ab h.1 h.2
    rw [rotTail w]
    by_cases q : c ≤ d
    · exact two ha hc hd hb (by omega) ac q (by omega)
    rw [rotTail w]
    exact two ha hd hb hc (by omega) ad (by omega) (by omega)
  by_cases h : x ≤ y ∧ x ≤ z ∧ x ≤ t
  · exact one hx hy hz ht tot h.1 h.2.1 h.2.2
  rw [rotTetra w]
  by_cases q : y ≤ z ∧ y ≤ t
  · exact one hy hz ht hx (by omega) q.1 q.2 (by omega)
  rw [rotTetra w]
  by_cases p : z ≤ t
  · exact one hz ht hx hy (by omega) p (by omega) (by omega)
  rw [rotTetra w]
  exact one ht hx hy hz (by omega) (by omega) (by omega) (by omega)

theorem valid_of_checked (he : checkEdges w = true) (hf : checkFaces w = true)
    (hk : checkTetra w = true) : Valid w := by
  have edges := edgeCert w he
  refine ⟨fun x h => (edges x h).1,?_,?_,?_,?_,?_⟩
  · intro x m hx low high
    obtain ⟨l,r,_⟩ := (edges x hx).2
    unfold positive vertex at l r ⊢
    dsimp only at l r ⊢
    by_cases sign : 0 ≤ (w.rows[x.toNat]?.getD default).mass
    · have := mul_le_mul_of_nonneg_right high sign
      linarith only [r,this]
    · have := mul_le_mul_of_nonpos_right low (le_of_not_ge sign)
      linarith only [l,this]
  · exact fun x y hx hy => (pairCert w he x y hx hy).1
  · exact fun _ _ _ _ hx hy hz ht => tetraCert w hk hx hy hz ht
  · exact fun x y c hx hy => (pairCert w he x y hx hy).2 c
  · exact fun _ _ _ _ _ _ hx hy hz p => faceCert w hf hx hy hz p

end LeapsInBounds.Proofs.BookRamseyB3.At38
