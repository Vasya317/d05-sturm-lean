module

public import D05Sturm.Specializations
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-! Every member of the shifted family is a real quartic in the square. -/

@[expose] public section

noncomputable section

namespace D05Sturm

open Polynomial

def pairSecond (a b : ℝ) : ℝ := 2 * (b ^ 2 - a ^ 2)
def pairConstant (a b : ℝ) : ℝ := (a ^ 2 + b ^ 2) ^ 2

def f6 : ℝ := pairSecond (1 / 50) (7 / 25) + pairSecond (3 / 5) (11 / 25)

def f4 : ℝ := pairConstant (1 / 50) (7 / 25) + pairConstant (3 / 5) (11 / 25) +
  pairSecond (1 / 50) (7 / 25) * pairSecond (3 / 5) (11 / 25)

def f2 : ℝ := pairSecond (1 / 50) (7 / 25) * pairConstant (3 / 5) (11 / 25) +
  pairConstant (1 / 50) (7 / 25) * pairSecond (3 / 5) (11 / 25)

def f0 : ℝ := pairConstant (1 / 50) (7 / 25) * pairConstant (3 / 5) (11 / 25)

private theorem pair_eval (a b : ℝ) (z : ℂ) :
    quarticPair a b z = z ^ 4 + (pairSecond a b : ℂ) * z ^ 2 + (pairConstant a b : ℂ) := by
  simp [quarticPair, pairSecond, pairConstant]
  ring

theorem F_even_expansion (z : ℂ) :
    F z = z ^ 8 + (f6 : ℂ) * z ^ 6 + (f4 : ℂ) * z ^ 4 + (f2 : ℂ) * z ^ 2 + f0 := by
  simp only [F, pair_eval, f6, f4, f2, f0, Complex.ofReal_add, Complex.ofReal_mul]
  ring

def generalQuartic (w : ℝ) : ℝ[X] := X ^ 4 + C (f6 - 28 * w ^ 2) * X ^ 3 +
  C (f4 - 15 * f6 * w ^ 2 + 70 * w ^ 4) * X ^ 2 +
  C (f2 - 6 * f4 * w ^ 2 + 15 * f6 * w ^ 4 - 28 * w ^ 6) * X +
  C (f0 - f2 * w ^ 2 + f4 * w ^ 4 - f6 * w ^ 6 + w ^ 8)

theorem generalQuartic_degree (w : ℝ) : (generalQuartic w).natDegree = 4 := by
  unfold generalQuartic
  compute_degree!

theorem A_general_quartic (w : ℝ) (z : ℂ) :
    A w z = ((generalQuartic w).map Complex.ofRealHom).eval (z ^ 2) := by
  simp [A, F_even_expansion, generalQuartic]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, I_pow_six, I_pow_eight]
  ring

end D05Sturm
