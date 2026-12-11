module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact factorization and imaginary shifts in D05, equations (1) and (2). -/

@[expose] public section

noncomputable section

namespace D05Sturm

def quarticPair (a b : ℝ) (z : ℂ) : ℂ :=
  ((z - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2) *
    ((z + (a : ℂ)) ^ 2 + (b : ℂ) ^ 2)

def F (z : ℂ) : ℂ :=
  quarticPair (1 / 50) (7 / 25) z * quarticPair (3 / 5) (11 / 25) z

def A (w : ℝ) (z : ℂ) : ℂ :=
  (F (z + Complex.I * (w : ℂ)) + F (z - Complex.I * (w : ℂ))) / 2

def AllRealZeros (f : ℂ → ℂ) : Prop := ∀ z, f z = 0 → z.im = 0

def omegaSet : Set ℝ := {w | 0 ≤ w ∧ AllRealZeros (A w)}

theorem quarticPair_neg (a b : ℝ) (z : ℂ) :
    quarticPair a b (-z) = quarticPair a b z := by
  unfold quarticPair
  ring

theorem F_neg (z : ℂ) : F (-z) = F z := by
  simp only [F, quarticPair_neg]

theorem quarticPair_conj (a b : ℝ) (z : ℂ) :
    starRingEnd ℂ (quarticPair a b z) = quarticPair a b (starRingEnd ℂ z) := by
  simp [quarticPair]

theorem F_conj (z : ℂ) : starRingEnd ℂ (F z) = F (starRingEnd ℂ z) := by
  simp only [F, map_mul, quarticPair_conj]

theorem A_neg (w : ℝ) (z : ℂ) : A w (-z) = A w z := by
  unfold A
  rw [show -z + Complex.I * (w : ℂ) = -(z - Complex.I * (w : ℂ)) by ring,
      show -z - Complex.I * (w : ℂ) = -(z + Complex.I * (w : ℂ)) by ring,
      F_neg, F_neg, add_comm]

theorem A_conj (w : ℝ) (z : ℂ) : starRingEnd ℂ (A w z) = A w (starRingEnd ℂ z) := by
  simp only [A, map_div₀, map_add, map_sub, map_mul, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, F_conj, neg_mul, sub_neg_eq_add]
  simp only [add_comm, sub_eq_add_neg]

theorem shiftedQuadratic_im (a b : ℝ) (z : ℂ)
    (h : (z - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 = 0) : z.im = b ∨ z.im = -b := by
  have hp : (z - (a : ℂ) - Complex.I * (b : ℂ)) *
      (z - (a : ℂ) + Complex.I * (b : ℂ)) = 0 := by
    calc
      _ = (z - (a : ℂ)) ^ 2 - (Complex.I * (b : ℂ)) ^ 2 := by ring
      _ = (z - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      _ = 0 := h
  rcases mul_eq_zero.mp hp with hp | hp
  · left
    simpa [Complex.mul_im] using congrArg Complex.im (sub_eq_zero.mp hp)
  · right
    have h' := congrArg Complex.im hp
    simp [Complex.mul_im] at h'
    exact eq_neg_of_add_eq_zero_left h'

theorem quarticPair_im (a b : ℝ) (z : ℂ) (h : quarticPair a b z = 0) :
    z.im = b ∨ z.im = -b := by
  rcases mul_eq_zero.mp h with h | h
  · exact shiftedQuadratic_im a b z h
  · exact shiftedQuadratic_im (-a) b z (by simpa only [Complex.ofReal_neg, sub_neg_eq_add] using h)

theorem F_zero_in_strip (z : ℂ) (h : F z = 0) : |z.im| ≤ (11 / 25 : ℝ) := by
  rcases mul_eq_zero.mp h with h | h
  · rcases quarticPair_im _ _ _ h with hz | hz <;> rw [hz] <;> norm_num
  · rcases quarticPair_im _ _ _ h with hz | hz <;> rw [hz] <;> norm_num

end D05Sturm
