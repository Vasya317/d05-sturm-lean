module

public import D05Sturm.Membership
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.NormNum

/-! The exact mathematical conclusions of the D05 manuscript. -/

@[expose] public section

namespace D05Sturm

open Polynomial

theorem omegaSet_not_upper : ¬ IsUpperSet omegaSet := by
  intro h
  exact middle_not_mem (h (by norm_num : (6 / 25 : ℝ) ≤ 3 / 10) left_mem)

theorem omegaSet_not_interval : ¬ Set.OrdConnected omegaSet := by
  intro h
  exact middle_not_mem (h.out left_mem right_mem
    (show (3 / 10 : ℝ) ∈ Set.Icc (6 / 25) (12 / 25) from ⟨by norm_num, by norm_num⟩))

theorem omegaSet_tail : Set.Ici (11 / 25 : ℝ) ⊆ omegaSet :=
  fun _ hw => tail_mem_omegaSet _ hw

theorem main :
    (∃ p : ℝ[X], p.natDegree = 8 ∧ ∀ z, (p.map Complex.ofRealHom).eval z = F z) ∧
    (∀ z, F (-z) = F z) ∧ (∀ z, F z = 0 → |z.im| ≤ (11 / 25 : ℝ)) ∧
    (6 / 25 : ℝ) ∈ omegaSet ∧ (3 / 10 : ℝ) ∉ omegaSet ∧ (12 / 25 : ℝ) ∈ omegaSet ∧
    (shiftedPoly qLeft).roots.toFinset.card = 8 ∧
    (shiftedPoly qMiddle).roots.toFinset.card = 4 ∧
    (shiftedPoly qRight).roots.toFinset.card = 8 ∧
    Set.Ici (11 / 25 : ℝ) ⊆ omegaSet ∧ ¬ IsUpperSet omegaSet ∧ ¬ Set.OrdConnected omegaSet :=
  ⟨⟨fPoly, fPoly_degree, fPoly_eval⟩, F_neg, F_zero_in_strip, left_mem, middle_not_mem, right_mem,
    shiftedPoly_left_realRootCount, shiftedPoly_middle_realRootCount, shiftedPoly_right_realRootCount,
    omegaSet_tail, omegaSet_not_upper, omegaSet_not_interval⟩

end D05Sturm
