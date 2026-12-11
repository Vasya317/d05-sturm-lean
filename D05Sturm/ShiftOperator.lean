module

public import D05Sturm.RealPolynomial
public import Mathlib.Algebra.Polynomial.Taylor
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! The finite Taylor-series meaning of the paper's `cos(w D)`. -/

@[expose] public section

noncomputable section

namespace D05Sturm

open Polynomial Function

def cosineWeight (w : ℝ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then (-1 : ℂ) ^ (n / 2) * (w : ℂ) ^ n else 0

def cosineDerivativeEval (p : ℂ[X]) (w : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (p.natDegree + 1),
    (cosineWeight w n / (n.factorial : ℂ)) * ((derivative^[n]) p).eval z

private theorem cosineWeight_eq (w : ℝ) (n : ℕ) :
    ((Complex.I * (w : ℂ)) ^ n + (-(Complex.I * (w : ℂ))) ^ n) / 2 = cosineWeight w n := by
  let k := n / 2
  by_cases hn : n % 2 = 0
  · have he : n = 2 * k := by dsimp [k]; omega
    rw [cosineWeight, ite_eq_left hn]
    change ((Complex.I * (w : ℂ)) ^ n + (-(Complex.I * (w : ℂ))) ^ n) / 2 =
      (-1 : ℂ) ^ k * (w : ℂ) ^ n
    rw [he]
    simp only [pow_mul, neg_sq, mul_pow, Complex.I_sq]
    ring
  · have he : n = 2 * k + 1 := by dsimp [k]; omega
    rw [cosineWeight, ite_eq_right hn, he]
    simp only [pow_succ, pow_mul, mul_neg]
    ring

private theorem eval_hasseDeriv (p : ℂ[X]) (z : ℂ) (n : ℕ) :
    (p.hasseDeriv n).eval z = ((derivative^[n]) p).eval z / (n.factorial : ℂ) := by
  have h := congrFun (factorial_smul_hasseDeriv (R := ℂ) (k := n)) p
  rw [LinearMap.smul_apply] at h
  have he := congrArg (Polynomial.eval z) h
  change (n.factorial • (p.hasseDeriv n)).eval z = ((derivative^[n]) p).eval z at he
  rw [eval_smul, nsmul_eq_mul] at he
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply (eq_div_iff hn).2
  simpa only [mul_comm] using he

private theorem eval_taylor_sum (p : ℂ[X]) (z h : ℂ) :
    p.eval (z + h) = ∑ n ∈ Finset.range (p.natDegree + 1), (p.hasseDeriv n).eval z * h ^ n := by
  calc
    p.eval (z + h) = (taylor z p).eval h := by rw [taylor_eval, add_comm]
    _ = _ := by
      rw [eval_eq_sum_range, natDegree_taylor]
      simp only [taylor_coeff]

theorem cosineDerivativeEval_eq_shift_average (p : ℂ[X]) (w : ℝ) (z : ℂ) :
    cosineDerivativeEval p w z =
      (p.eval (z + Complex.I * (w : ℂ)) + p.eval (z - Complex.I * (w : ℂ))) / 2 := by
  rw [sub_eq_add_neg, eval_taylor_sum, eval_taylor_sum, ← Finset.sum_add_distrib, div_eq_mul_inv,
    Finset.sum_mul, cosineDerivativeEval]
  apply Finset.sum_congr rfl
  intro n _
  rw [← cosineWeight_eq, eval_hasseDeriv]
  ring

theorem A_eq_cosineDerivativeEval (w : ℝ) (z : ℂ) :
    A w z = cosineDerivativeEval (fPoly.map Complex.ofRealHom) w z := by
  rw [cosineDerivativeEval_eq_shift_average, fPoly_eval, fPoly_eval]
  rfl

end D05Sturm
