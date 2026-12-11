module

public import D05Sturm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The three exact quartic specializations of the shifted octic in D05. -/

@[expose] public section

namespace D05Sturm

def pLeft {K : Type*} [Field K] (t : K) : K :=
  t ^ 4 - 2237 / 1250 * t ^ 3 + 161441 / 250000 * t ^ 2 -
    5715517 / 97656250 * t + 173989 / 976562500

def pMiddle {K : Type*} [Field K] (t : K) : K :=
  t ^ 4 - 3371 / 1250 * t ^ 3 + 1333057 / 1250000 * t ^ 2 -
    267506531 / 1953125000 * t + 906531301 / 9765625000000

def pRight {K : Type*} [Field K] (t : K) : K :=
  t ^ 4 - 1657 / 250 * t ^ 3 + 5734597 / 1250000 * t ^ 2 -
    194818069 / 244140625 * t + 1243480589 / 122070312500

theorem I_pow_six : Complex.I ^ 6 = -1 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
  norm_num

theorem I_pow_eight : Complex.I ^ 8 = 1 := by
  rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Complex.I_sq]
  norm_num

theorem A_left (z : ℂ) : A (6 / 25) z = pLeft (z ^ 2) := by
  simp only [A, F, quarticPair, pLeft, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, I_pow_six, I_pow_eight]
  ring

theorem A_middle (z : ℂ) : A (3 / 10) z = pMiddle (z ^ 2) := by
  simp only [A, F, quarticPair, pMiddle, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, I_pow_six, I_pow_eight]
  ring

theorem A_right (z : ℂ) : A (12 / 25) z = pRight (z ^ 2) := by
  simp only [A, F, quarticPair, pRight, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, I_pow_six, I_pow_eight]
  ring

end D05Sturm
