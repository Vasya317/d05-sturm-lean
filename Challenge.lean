module

public import D05Sturm.RealPolynomial
public import D05Sturm.SturmEndpoints
public import D05Sturm.ShiftOperator
public import Mathlib.Order.Interval.Set.Defs

/-! Paper-facing statements. The intentional placeholders never enter the library or Solution. -/

set_option warningAsError false

namespace D05Companion

open D05Sturm Polynomial

public theorem theorem_2_1 :
    (∃ p : ℝ[X], p.natDegree = 8 ∧ ∀ z, (p.map Complex.ofRealHom).eval z = F z) ∧
    (∀ z, F (-z) = F z) ∧ (∀ z, F z = 0 → |z.im| ≤ (11 / 25 : ℝ)) ∧
    (6 / 25 : ℝ) ∈ omegaSet ∧ (3 / 10 : ℝ) ∉ omegaSet ∧ (12 / 25 : ℝ) ∈ omegaSet ∧
    (shiftedPoly qLeft).roots.toFinset.card = 8 ∧
    (shiftedPoly qMiddle).roots.toFinset.card = 4 ∧
    (shiftedPoly qRight).roots.toFinset.card = 8 ∧
    Set.Ici (11 / 25 : ℝ) ⊆ omegaSet ∧ ¬ IsUpperSet omegaSet ∧ ¬ Set.OrdConnected omegaSet := by
  sorry

public theorem middle_nonreal_count :
    (((shiftedPoly qMiddle).map Complex.ofRealHom).roots.toFinset.filter
      (fun z => z.im ≠ 0)).card = 4 := by
  sorry

public theorem left_sturm_table :
    SturmEndpointRow qLeft [1, -1, 1, -1, 1] [1, 1, 1, 1, 1] 4 0 := by
  sorry

public theorem middle_sturm_table :
    SturmEndpointRow qMiddle [1, -1, 1, -1, -1] [1, 1, 1, 1, -1] 3 1 := by
  sorry

public theorem right_sturm_table :
    SturmEndpointRow qRight [1, -1, 1, -1, 1] [1, 1, 1, 1, 1] 4 0 := by
  sorry

public theorem imaginary_shift_cosine :
    ∀ (w : ℝ) (z : ℂ), A w z = cosineDerivativeEval (fPoly.map Complex.ofRealHom) w z := by
  sorry

public theorem arbitrary_shift_quartic :
    ∀ w : ℝ, ∃ p : ℝ[X], p.natDegree = 4 ∧
      ∀ z : ℂ, A w z = (p.map Complex.ofRealHom).eval (z ^ 2) := by
  sorry

public theorem initial_zero_list (z : ℂ) : F z = 0 ↔
    ((z = ((1 / 50 : ℝ) : ℂ) + Complex.I * ((7 / 25 : ℝ) : ℂ) ∨
      z = ((1 / 50 : ℝ) : ℂ) - Complex.I * ((7 / 25 : ℝ) : ℂ)) ∨
     (z = -((1 / 50 : ℝ) : ℂ) + Complex.I * ((7 / 25 : ℝ) : ℂ) ∨
      z = -((1 / 50 : ℝ) : ℂ) - Complex.I * ((7 / 25 : ℝ) : ℂ))) ∨
    ((z = ((3 / 5 : ℝ) : ℂ) + Complex.I * ((11 / 25 : ℝ) : ℂ) ∨
      z = ((3 / 5 : ℝ) : ℂ) - Complex.I * ((11 / 25 : ℝ) : ℂ)) ∨
     (z = -((3 / 5 : ℝ) : ℂ) + Complex.I * ((11 / 25 : ℝ) : ℂ) ∨
      z = -((3 / 5 : ℝ) : ℂ) - Complex.I * ((11 / 25 : ℝ) : ℂ))) := by
  sorry

end D05Companion
