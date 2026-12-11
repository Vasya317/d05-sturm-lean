module

public import D05Sturm

/-! The exact proof implementation exported to Comparator. -/

namespace D05Companion

open D05Sturm Polynomial

public theorem theorem_2_1 :
    (∃ p : ℝ[X], p.natDegree = 8 ∧ ∀ z, (p.map Complex.ofRealHom).eval z = F z) ∧
    (∀ z, F (-z) = F z) ∧ (∀ z, F z = 0 → |z.im| ≤ (11 / 25 : ℝ)) ∧
    (6 / 25 : ℝ) ∈ omegaSet ∧ (3 / 10 : ℝ) ∉ omegaSet ∧ (12 / 25 : ℝ) ∈ omegaSet ∧
    (shiftedPoly qLeft).roots.toFinset.card = 8 ∧
    (shiftedPoly qMiddle).roots.toFinset.card = 4 ∧
    (shiftedPoly qRight).roots.toFinset.card = 8 ∧
    Set.Ici (11 / 25 : ℝ) ⊆ omegaSet ∧ ¬ IsUpperSet omegaSet ∧ ¬ Set.OrdConnected omegaSet :=
  D05Sturm.main

public theorem middle_nonreal_count :
    (((shiftedPoly qMiddle).map Complex.ofRealHom).roots.toFinset.filter
      (fun z => z.im ≠ 0)).card = 4 :=
  middle_nonrealRootCount

public theorem left_sturm_table :
    SturmEndpointRow qLeft [1, -1, 1, -1, 1] [1, 1, 1, 1, 1] 4 0 :=
  qLeft_published_endpoints

public theorem middle_sturm_table :
    SturmEndpointRow qMiddle [1, -1, 1, -1, -1] [1, 1, 1, 1, -1] 3 1 :=
  qMiddle_published_endpoints

public theorem right_sturm_table :
    SturmEndpointRow qRight [1, -1, 1, -1, 1] [1, 1, 1, 1, 1] 4 0 :=
  qRight_published_endpoints

public theorem imaginary_shift_cosine :
    ∀ (w : ℝ) (z : ℂ), A w z = cosineDerivativeEval (fPoly.map Complex.ofRealHom) w z :=
  A_eq_cosineDerivativeEval

public theorem arbitrary_shift_quartic :
    ∀ w : ℝ, ∃ p : ℝ[X], p.natDegree = 4 ∧
      ∀ z : ℂ, A w z = (p.map Complex.ofRealHom).eval (z ^ 2) := by
  intro w
  exact ⟨generalQuartic w, generalQuartic_degree w, A_general_quartic w⟩

public theorem initial_zero_list (z : ℂ) : F z = 0 ↔
    ((z = ((1 / 50 : ℝ) : ℂ) + Complex.I * ((7 / 25 : ℝ) : ℂ) ∨
      z = ((1 / 50 : ℝ) : ℂ) - Complex.I * ((7 / 25 : ℝ) : ℂ)) ∨
     (z = -((1 / 50 : ℝ) : ℂ) + Complex.I * ((7 / 25 : ℝ) : ℂ) ∨
      z = -((1 / 50 : ℝ) : ℂ) - Complex.I * ((7 / 25 : ℝ) : ℂ))) ∨
    ((z = ((3 / 5 : ℝ) : ℂ) + Complex.I * ((11 / 25 : ℝ) : ℂ) ∨
      z = ((3 / 5 : ℝ) : ℂ) - Complex.I * ((11 / 25 : ℝ) : ℂ)) ∨
     (z = -((3 / 5 : ℝ) : ℂ) + Complex.I * ((11 / 25 : ℝ) : ℂ) ∨
      z = -((3 / 5 : ℝ) : ℂ) - Complex.I * ((11 / 25 : ℝ) : ℂ))) :=
  F_zero_iff z

end D05Companion
