module

public import LeapsInBounds.Proofs.BookRamseyB3.EdgeBounds
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
A parameter restriction for strongly regular graphs (6k-3, 2k, 1, k).
The rational projection onto the eigenvalue -k has rank 4n/(3(k+1)).
-/
namespace LeapsInBounds.Proofs.BookRamseyB3
open LeapsInBounds.Proofs.BookRamseyWeighted

theorem projection {n k : ℕ} (hn : (n:ℤ) = 6*(k:ℤ) - 3)
    (A : Fin n → Fin n → ℤ) (sym : ∀ i j, A i j = A j i)
    (zero : ∀ i, A i i = 0) (reg : ∀ i, deg A i = 2*(k:ℤ))
    (rel : ∀ i j, common A i j = (if i = j then (k:ℤ) else 0) - ((k:ℤ)-1)*A i j + k) :
    3*(k+1) ∣ 4*n := by
  let P : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
    ((if i = j then 3 else 0) - 3 * (A i j : ℚ) + 1) / (3*((k:ℚ)+1))
  have pe (i j : Fin n) : P i j = ((if i = j then 3 else 0) - 3 * (A i j : ℚ) + 1) / (3*((k:ℚ)+1)) := rfl
  have sq : P * P = P := by
    ext i j
    have step (v : Fin n) : P i v * P v j =
        ((if i = v then (if i = j then 9 else 0) - 9*(A i j : ℚ) + 3 else 0) +
          (if v = j then 3 - 9*(A i j : ℚ) else 0) + 9*((A i v * A v j : ℤ) : ℚ) -
           3*(A i v : ℚ) - 3*(A j v : ℚ) + 1) / (3*((k:ℚ)+1))^2 := by
      rw [pe,pe,sym j v,div_mul_div_comm,← pow_two]
      by_cases ik : i = v
      · subst v
        by_cases ij : i = j
        · subst j
          norm_num [zero]
        · simp [ij,zero]
          ring
      by_cases kj : v = j
      · subst v
        simp [ik,zero]
        ring
      simp [ik,kj]
      ring
    rw [Matrix.mul_apply]
    simp only [step, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Int.cast_sum, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change ((_ : ℚ) + _ + 9*(common A i j : ℚ) - 3*(deg A i : ℚ) - 3*(deg A j : ℚ) + _) / _ = _
    rw [reg,reg,rel,pe]
    have hnq : (n:ℚ) = 6*(k:ℚ)-3 := by exact_mod_cast hn
    have hp : (0:ℚ) < (k:ℚ)+1 := by positivity
    by_cases ij : i = j <;> norm_num [ij,hnq] <;> field_simp <;> ring
  have tr : P.trace = 4*(n:ℚ)/(3*((k:ℚ)+1)) := by
    simp [Matrix.trace,Matrix.diag,pe,zero]
    ring
  have idem : IsIdempotentElem P.toLin' := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, sq]
  have val := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr idem).trace
  rw [Matrix.trace_toLin'_eq,tr] at val
  let d := Module.finrank ℚ (LinearMap.range P.toLin')
  refine ⟨d,?_⟩
  have eq : 4*(n:ℚ) = (3*((k:ℚ)+1)) * (d:ℚ) := by
    change 4*(n:ℚ)/(3*((k:ℚ)+1)) = (d : ℚ) at val
    rw [mul_comm (3*((k:ℚ)+1))]
    exact (div_eq_iff (by positivity)).mp val
  exact_mod_cast eq

theorem regular_constraint {n k : ℕ} {b : ℤ} {A : Fin n → Fin n → ℤ}
    (hn : (n:ℤ) = 6*(k:ℤ) - 3) (hb : b = 3*(k:ℤ) - 5)
    (h : Avoiding 2 b A) (reg : ∀ i, deg A i = 2*(k:ℤ))
    (atMostOne : ∀ i j, A i j = 1 → common A i j ≤ 1) :
    3*(k+1) ∣ 4*n := by
  have nn (i j : Fin n) : 0 ≤ deficit 2 b A i j - A i j := by
    have pos := deficit_nonnegative h i j
    rcases h.binary i j with e | e
    · omega
    have := atMostOne i j e
    have := red_common h i j e
    omega
  have eq : (∑ i, ∑ j, (deficit 2 b A i j - A i j)) = 0 := by
    have t := global_deficit_sum 2 b h.symm
    have id (i : Fin n) : beta n 2 b (deg A i) = deg A i := by rw [reg]; unfold beta;rw [hn,hb];ring
    simp_rw [id] at t
    unfold rowDeficit deg at t
    simp only [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr t
  have tight (i j : Fin n) : deficit 2 b A i j - A i j = 0 := by
    have nn' (v : Fin n) : 0 ≤ ∑ w, (deficit 2 b A v w - A v w) :=
      Finset.sum_nonneg fun w _ => nn v w
    have rw0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => nn' v)).mp eq i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => nn i w)).mp rw0 j (Finset.mem_univ j)
  refine projection hn A h.symm h.loopless reg ?_
  intro i j
  have he := tight i j
  unfold deficit at he
  rw [reg,reg,hn,hb] at he
  by_cases ij : i = j <;> simp only [ij,ite_true,ite_false] at he ⊢ <;> linarith only [he]

end LeapsInBounds.Proofs.BookRamseyB3
