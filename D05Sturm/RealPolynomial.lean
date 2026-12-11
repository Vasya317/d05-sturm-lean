module

public import D05Sturm.ShiftedRoots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-! Polynomial representations of the displayed factors and the three shifts. -/

@[expose] public section

noncomputable section

namespace D05Sturm

open Polynomial

def pairPoly (a b : ℝ) : ℝ[X] :=
  ((X - C a) ^ 2 + C b ^ 2) * ((X + C a) ^ 2 + C b ^ 2)

def fPoly : ℝ[X] := pairPoly (1 / 50) (7 / 25) * pairPoly (3 / 5) (11 / 25)

theorem fPoly_eval (z : ℂ) : (fPoly.map Complex.ofRealHom).eval z = F z := by
  simp [fPoly, pairPoly, F, quarticPair]

private theorem quadratic_zero_iff (a b : ℝ) (z : ℂ) :
    (z - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 = 0 ↔
      z = (a : ℂ) + Complex.I * (b : ℂ) ∨ z = (a : ℂ) - Complex.I * (b : ℂ) := by
  have he : (z - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 =
      (z - ((a : ℂ) + Complex.I * (b : ℂ))) * (z - ((a : ℂ) - Complex.I * (b : ℂ))) := by
    calc
      _ = (z - (a : ℂ)) ^ 2 - (Complex.I * (b : ℂ)) ^ 2 := by
        rw [mul_pow, Complex.I_sq]
        ring
      _ = _ := by ring
  rw [he, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem F_zero_iff (z : ℂ) : F z = 0 ↔
    ((z = ((1 / 50 : ℝ) : ℂ) + Complex.I * ((7 / 25 : ℝ) : ℂ) ∨
      z = ((1 / 50 : ℝ) : ℂ) - Complex.I * ((7 / 25 : ℝ) : ℂ)) ∨
     (z = -((1 / 50 : ℝ) : ℂ) + Complex.I * ((7 / 25 : ℝ) : ℂ) ∨
      z = -((1 / 50 : ℝ) : ℂ) - Complex.I * ((7 / 25 : ℝ) : ℂ))) ∨
    ((z = ((3 / 5 : ℝ) : ℂ) + Complex.I * ((11 / 25 : ℝ) : ℂ) ∨
      z = ((3 / 5 : ℝ) : ℂ) - Complex.I * ((11 / 25 : ℝ) : ℂ)) ∨
     (z = -((3 / 5 : ℝ) : ℂ) + Complex.I * ((11 / 25 : ℝ) : ℂ) ∨
      z = -((3 / 5 : ℝ) : ℂ) - Complex.I * ((11 / 25 : ℝ) : ℂ))) := by
  simp only [F, quarticPair, mul_eq_zero]
  have hl := quadratic_zero_iff (-(1 / 50)) (7 / 25) z
  have hr := quadratic_zero_iff (-(3 / 5)) (11 / 25) z
  simp only [Complex.ofReal_neg, sub_neg_eq_add] at hl hr
  rw [quadratic_zero_iff, quadratic_zero_iff, hl, hr]

theorem pairPoly_degree (a b : ℝ) : (pairPoly a b).natDegree = 4 := by
  unfold pairPoly
  compute_degree!

theorem fPoly_degree : fPoly.natDegree = 8 := by
  have hn (a b : ℝ) : pairPoly a b ≠ 0 := by
    intro h
    have hd := pairPoly_degree a b
    rw [h, natDegree_zero] at hd
    cases hd
  rw [fPoly, natDegree_mul (hn _ _) (hn _ _), pairPoly_degree, pairPoly_degree]

theorem shiftedPoly_degree (q : ℚ[X]) (h : q.natDegree = 4) : (shiftedPoly q).natDegree = 8 := by
  rw [shiftedPoly, natDegree_comp, asReal, natDegree_map_eq_of_injective (Rat.castHom ℝ).injective,
    h, natDegree_pow, natDegree_X]

theorem qDegree_of_chain (q : ℚ[X]) (h : (qChain q).map natDegree = [4, 3, 2, 1, 0]) :
    q.natDegree = 4 := by
  simpa [qChain] using congrArg List.head? h

end D05Sturm
