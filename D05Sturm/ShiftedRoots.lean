module

public import D05Sturm.RootCounts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! Distinct positive quartic roots correspond to opposite pairs of real octic roots. -/

@[expose] public section

noncomputable section

namespace D05Sturm

open Polynomial

def shiftedPoly (p : ℚ[X]) : ℝ[X] := (asReal p).comp (X ^ 2)

theorem shiftedPoly_realRootCount (p : ℚ[X]) (h0 : (asReal p).eval 0 ≠ 0) :
    (shiftedPoly p).roots.toFinset.card = 2 * positiveRootCount (asReal p) := by
  classical
  let t := (asReal p).roots.toFinset.filter (fun x => 0 < x)
  have hp : asReal p ≠ 0 := by intro h; exact h0 (by simp [h])
  have hq : shiftedPoly p ≠ 0 := by
    intro h
    have he := congrArg (eval 0) h
    simp [shiftedPoly, eval_comp] at he
    exact h0 he
  have ht (x : ℝ) : x ∈ t ↔ (asReal p).eval x = 0 ∧ 0 < x := by
    simp only [t, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  have heq : (shiftedPoly p).roots.toFinset =
      (t.image Real.sqrt) ∪ (t.image (fun x => -Real.sqrt x)) := by
    ext x
    simp only [Multiset.mem_toFinset, mem_roots hq, IsRoot.def,
      Finset.mem_union, Finset.mem_image, ht]
    simp only [shiftedPoly, eval_comp, eval_pow, eval_X]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := by intro h; subst x; exact h0 (by simpa using hx)
      have hy : (asReal p).eval (x ^ 2) = 0 ∧ 0 < x ^ 2 := ⟨hx, sq_pos_of_ne_zero hx0⟩
      by_cases hh : 0 ≤ x
      · exact Or.inl ⟨x ^ 2, hy, Real.sqrt_sq hh⟩
      · exact Or.inr ⟨x ^ 2, hy, by rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (le_of_not_ge hh), neg_neg]⟩
    · rintro (⟨y, ⟨hy, hpos⟩, rfl⟩ | ⟨y, ⟨hy, hpos⟩, rfl⟩)
      · rw [Real.sq_sqrt hpos.le]; exact hy
      · rw [neg_sq, Real.sq_sqrt hpos.le]; exact hy
  have hi : Set.InjOn Real.sqrt (t : Set ℝ) := by
    intro a ha b hb hab
    have ha' := (ht a).1 ha
    have hb' := (ht b).1 hb
    rw [← Real.sq_sqrt ha'.2.le, ← Real.sq_sqrt hb'.2.le, hab]
  have hi' : Set.InjOn (fun x => -Real.sqrt x) (t : Set ℝ) := by
    intro a ha b hb hab
    exact hi ha hb (neg_injective hab)
  have hdis : Disjoint (t.image Real.sqrt) (t.image (fun x => -Real.sqrt x)) := by
    rw [Finset.disjoint_left]
    intro x hpos hneg
    rcases Finset.mem_image.1 hpos with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hneg with ⟨b, _, h⟩
    exact (not_lt_of_ge (neg_nonpos.mpr (Real.sqrt_nonneg b)))
      (h.symm ▸ Real.sqrt_pos.2 ((ht a).1 ha).2)
  rw [heq, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hi,
    Finset.card_image_of_injOn hi', two_mul]
  rfl


theorem shiftedPoly_left_eval (z : ℂ) :
    ((shiftedPoly qLeft).map Complex.ofRealHom).eval z = A (6 / 25) z := by
  rw [A_left]
  norm_num [shiftedPoly, asReal, qLeft, quartic, pLeft, Polynomial.map_comp, Polynomial.map_map]

theorem shiftedPoly_left_realRootCount :
    (shiftedPoly qLeft).roots.toFinset.card = 8 := by
  rw [shiftedPoly_realRootCount qLeft (by norm_num [asReal, qLeft, quartic]), qLeft_positiveRootCount]

theorem shiftedPoly_middle_eval (z : ℂ) :
    ((shiftedPoly qMiddle).map Complex.ofRealHom).eval z = A (3 / 10) z := by
  rw [A_middle]
  norm_num [shiftedPoly, asReal, qMiddle, quartic, pMiddle, Polynomial.map_comp, Polynomial.map_map]

theorem shiftedPoly_middle_realRootCount :
    (shiftedPoly qMiddle).roots.toFinset.card = 4 := by
  rw [shiftedPoly_realRootCount qMiddle (by norm_num [asReal, qMiddle, quartic]), qMiddle_positiveRootCount]

theorem shiftedPoly_right_eval (z : ℂ) :
    ((shiftedPoly qRight).map Complex.ofRealHom).eval z = A (12 / 25) z := by
  rw [A_right]
  norm_num [shiftedPoly, asReal, qRight, quartic, pRight, Polynomial.map_comp, Polynomial.map_map]

theorem shiftedPoly_right_realRootCount :
    (shiftedPoly qRight).roots.toFinset.card = 8 := by
  rw [shiftedPoly_realRootCount qRight (by norm_num [asReal, qRight, quartic]), qRight_positiveRootCount]

end D05Sturm
