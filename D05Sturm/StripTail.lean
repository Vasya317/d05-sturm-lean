module

public import D05Sturm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A comparison of the two shifted moduli proves the entire real-rooted tail. -/

@[expose] public section

namespace D05Sturm

private theorem quadratic_normSq (a b : ℝ) (z : ℂ) :
    Complex.normSq ((z - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2) =
      ((z.re - a) ^ 2 + (z.im - b) ^ 2) *
      ((z.re - a) ^ 2 + (z.im + b) ^ 2) := by
  rw [show (z - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 =
    (z - (a : ℂ) - Complex.I * (b : ℂ)) * (z - (a : ℂ) + Complex.I * (b : ℂ)) by
      calc
        _ = (z - (a : ℂ)) ^ 2 - (Complex.I * (b : ℂ)) ^ 2 := by
          rw [mul_pow, Complex.I_sq]; ring
        _ = _ := by ring]
  rw [Complex.normSq_mul]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

private theorem quadratic_shift_lt (a b w : ℝ) (z : ℂ)
    (hy : 0 < z.im) (hw : 0 < w) (hb : 0 ≤ b) (hbw : b ≤ w) :
    Complex.normSq ((z - Complex.I * (w : ℂ) - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2) <
    Complex.normSq ((z + Complex.I * (w : ℂ) - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2) := by
  simp only [quadratic_normSq, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, zero_add, sub_self]
  have hd : 0 ≤ (w - b) * (w + b) :=
    mul_nonneg (sub_nonneg.mpr hbw) (add_nonneg hw.le hb)
  have hs : 0 < z.im ^ 2 + w ^ 2 + (z.re - a) ^ 2 - b ^ 2 := by
    nlinarith [sq_pos_of_pos hy, sq_nonneg (z.re - a)]
  have hp := mul_pos (mul_pos (mul_pos (by norm_num : (8 : ℝ) > 0) hy) hw) hs
  apply sub_pos.mp
  convert hp using 1; ring

private theorem normSq_mul_lt {a b c d : ℂ}
    (hab : Complex.normSq a < Complex.normSq b)
    (hcd : Complex.normSq c < Complex.normSq d) :
    Complex.normSq (a * c) < Complex.normSq (b * d) := by
  rw [Complex.normSq_mul, Complex.normSq_mul]
  exact (mul_le_mul_of_nonneg_right hab.le (Complex.normSq_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hcd ((Complex.normSq_nonneg _).trans_lt hab))

private theorem quartic_shift_lt (a b w : ℝ) (z : ℂ)
    (hy : 0 < z.im) (hw : 0 < w) (hb : 0 ≤ b) (hbw : b ≤ w) :
    Complex.normSq (quarticPair a b (z - Complex.I * (w : ℂ))) <
      Complex.normSq (quarticPair a b (z + Complex.I * (w : ℂ))) := by
  unfold quarticPair
  apply normSq_mul_lt (quadratic_shift_lt a b w z hy hw hb hbw)
  simpa only [Complex.ofReal_neg, sub_neg_eq_add] using quadratic_shift_lt (-a) b w z hy hw hb hbw

theorem A_ne_zero_of_im_pos (w : ℝ) (hw : (11 / 25 : ℝ) ≤ w) (z : ℂ)
    (hy : 0 < z.im) : A w z ≠ 0 := by
  have hw' : 0 < w := (by norm_num : (0 : ℝ) < 11 / 25).trans_le hw
  have hlt : Complex.normSq (F (z - Complex.I * (w : ℂ))) <
      Complex.normSq (F (z + Complex.I * (w : ℂ))) := by
    unfold F
    exact normSq_mul_lt
      (quartic_shift_lt _ _ w z hy hw' (by norm_num) ((by norm_num : (7 / 25 : ℝ) ≤ 11 / 25).trans hw))
      (quartic_shift_lt _ _ w z hy hw' (by norm_num) hw)
  intro hz
  unfold A at hz
  have he := (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hz
  rw [zero_mul] at he
  rw [eq_neg_of_add_eq_zero_left he, Complex.normSq_neg] at hlt
  exact (lt_irrefl _) hlt

theorem tail_mem_omegaSet (w : ℝ) (hw : (11 / 25 : ℝ) ≤ w) : w ∈ omegaSet := by
  refine ⟨(by norm_num : (0 : ℝ) ≤ 11 / 25).trans hw, fun z hz => ?_⟩
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have hc : A w (starRingEnd ℂ z) = 0 := by rw [← A_conj, hz, map_zero]
    have hp : 0 < (starRingEnd ℂ z).im := by simpa using neg_pos.mpr hi
    exact False.elim (A_ne_zero_of_im_pos w hw _ hp hc)
  · exact hi
  · exact False.elim (A_ne_zero_of_im_pos w hw z hi hz)

end D05Sturm
