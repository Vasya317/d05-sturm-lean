module

public import D05Sturm.SturmCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Apply the real Sturm theorem to chains certified over the rationals. -/

@[expose] public section

noncomputable section

namespace D05Sturm

open Polynomial

def asReal (p : ℚ[X]) : ℝ[X] := p.map (Rat.castHom ℝ)

theorem chain_asReal (p : ℚ[X])
    (hd : (qChain p).map natDegree = [4, 3, 2, 1, 0]) (hu : IsUnit (qLast p)) :
    Sturm.sturmSeq (asReal p) = (qChain p).map asReal := by
  simp only [qChain, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  obtain ⟨_, h1, h2, h3, _⟩ := hd
  have nz1 : asReal (qDeriv p) ≠ 0 := by
    intro he
    have h := (Polynomial.map_eq_zero_iff (Rat.castHom ℝ).injective).1 he
    rw [h, natDegree_zero] at h1
    cases h1
  have nz2 : asReal (qSecond p) ≠ 0 := by
    intro he
    have h := (Polynomial.map_eq_zero_iff (Rat.castHom ℝ).injective).1 he
    rw [h, natDegree_zero] at h2
    cases h2
  have nz3 : asReal (qThird p) ≠ 0 := by
    intro he
    have h := (Polynomial.map_eq_zero_iff (Rat.castHom ℝ).injective).1 he
    rw [h, natDegree_zero] at h3
    cases h3
  have nz4 : asReal (qLast p) ≠ 0 := (hu.map (Polynomial.mapRingHom (Rat.castHom ℝ))).ne_zero
  have hder : derivative (asReal p) = asReal (qDeriv p) := by
    simp only [asReal, qDeriv, derivative_map]
  have h2' : -(asReal p % asReal (qDeriv p)) = asReal (qSecond p) := by
    simp only [asReal, qSecond, Polynomial.map_neg, Polynomial.map_mod]
  have h3' : -(asReal (qDeriv p) % asReal (qSecond p)) = asReal (qThird p) := by
    simp only [asReal, qThird, Polynomial.map_neg, Polynomial.map_mod]
  have h4' : -(asReal (qSecond p) % asReal (qThird p)) = asReal (qLast p) := by
    simp only [asReal, qLast, Polynomial.map_neg, Polynomial.map_mod]
  have h5' : -(asReal (qThird p) % asReal (qLast p)) = 0 := by
    have hm : qThird p % qLast p = 0 := EuclideanDomain.mod_eq_zero.mpr hu.dvd
    simp only [asReal, ← Polynomial.map_mod, hm, Polynomial.map_zero, neg_zero]
  rw [Sturm.sturmSeq, hder, Sturm.sturmAux_cons nz1, h2', Sturm.sturmAux_cons nz2,
    h3', Sturm.sturmAux_cons nz3, h4', Sturm.sturmAux_cons nz4, h5', Sturm.sturmAux_zero]
  rfl

theorem asReal_squarefree (p : ℚ[X]) (hu : IsUnit (qLast p)) : Squarefree (asReal p) := by
  apply PerfectField.separable_iff_squarefree.mp
  apply (separable_def _).mpr
  rw [asReal, derivative_map]
  exact (qCoprime_of_qLast_unit p hu).map (Polynomial.mapRingHom (Rat.castHom ℝ))

private theorem eval_asReal (p : ℚ[X]) (x : ℚ) :
    (asReal p).eval (x : ℝ) = (↑(p.eval x) : ℝ) := by
  exact (eval_map (Rat.castHom ℝ) (x : ℝ)).trans (eval₂_at_apply (Rat.castHom ℝ) x)

theorem sign_eval_asReal (p : ℚ[X]) (x : ℚ) :
    SignType.sign ((asReal p).eval (x : ℝ)) = SignType.sign (p.eval x) := by
  rw [eval_asReal]
  simp only [sign_apply, Rat.cast_pos, Rat.cast_lt_zero]

private theorem sturm_variations (p : ℚ[X]) (x : ℚ)
    (hd : (qChain p).map natDegree = [4, 3, 2, 1, 0]) (hu : IsUnit (qLast p)) :
    Sturm.signVarAt (Sturm.sturmSeq (asReal p)) (x : ℝ) =
      Sturm.signChanges ((qChain p).map (fun q => SignType.sign (q.eval x))) := by
  rw [chain_asReal p hd hu, Sturm.signVarAt_eq_signChanges, List.map_map]
  congr 1
  exact List.map_congr_left (fun q _ => sign_eval_asReal q x)


def positiveRootCount (p : ℝ[X]) : ℕ :=
  (p.roots.toFinset.filter (fun x => 0 < x)).card

private theorem quartic_eval_asReal (a b c d : ℚ) (x : ℝ) :
    (asReal (quartic a b c d)).eval x =
      x ^ 4 - (a : ℝ) * x ^ 3 + (b : ℝ) * x ^ 2 - (c : ℝ) * x + (d : ℝ) := by
  simp [asReal, quartic]

private theorem quartic_pos_atLarge (a b c d : ℚ) (ha : (a : ℝ) ≤ 8) (hb : 0 ≤ (b : ℝ))
    (hbc : (c : ℝ) ≤ b * 8) (hd : 0 < (d : ℝ)) (x : ℝ) (hx : 8 ≤ x) :
    0 < (asReal (quartic a b c d)).eval x := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 8).trans hx
  have h1 := mul_nonneg (pow_nonneg hx0 3) (sub_nonneg.mpr (ha.trans hx))
  have h2 := mul_nonneg hx0 (sub_nonneg.mpr (hbc.trans (mul_le_mul_of_nonneg_left hx hb)))
  rw [quartic_eval_asReal]
  calc
    0 < x ^ 3 * (x - (a : ℝ)) + x * ((b : ℝ) * x - (c : ℝ)) + (d : ℝ) :=
      add_pos_of_nonneg_of_pos (add_nonneg h1 h2) hd
    _ = _ := by ring

private theorem sturm_positive (p : ℚ[X]) (hd : (qChain p).map natDegree = [4, 3, 2, 1, 0])
    (hu : IsUnit (qLast p)) (h0 : (asReal p).eval 0 ≠ 0)
    (h8 : ∀ x : ℝ, 8 ≤ x → 0 < (asReal p).eval x) :
    positiveRootCount (asReal p) =
      Sturm.signChanges ((qChain p).map (fun q => SignType.sign (q.eval 0))) -
        Sturm.signChanges ((qChain p).map (fun q => SignType.sign (q.eval 8))) := by
  have hs := Sturm.sturm _ (asReal_squarefree p hu) (by norm_num : (0 : ℝ) < 8)
    h0 (ne_of_gt (h8 8 le_rfl))
  rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, show (8 : ℝ) = ((8 : ℚ) : ℝ) by norm_num,
    sturm_variations p 0 hd hu, sturm_variations p 8 hd hu] at hs
  rw [hs]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Rat.cast_zero, Rat.cast_ofNat,
    and_congr_right_iff]
  intro hx
  refine ⟨fun hxpos => ⟨hxpos, ?_⟩, And.left⟩
  by_contra ht
  have he := (mem_roots (asReal_squarefree p hu).ne_zero).1 hx
  exact (ne_of_gt (h8 x (le_of_lt (lt_of_not_ge ht)))) he

theorem qLeft_positiveRootCount : positiveRootCount (asReal qLeft) = 4 := by
  rw [sturm_positive _ qLeft_chain_degrees qLeft_last_unit]
  · rw [qLeft_chain_signsAtZero, qLeft_chain_signsAtEight]
    decide
  · norm_num [qLeft, quartic_eval_asReal]
  · intro x hx
    apply quartic_pos_atLarge _ _ _ _ _ _ _ _ x hx <;> norm_num

theorem qMiddle_positiveRootCount : positiveRootCount (asReal qMiddle) = 2 := by
  rw [sturm_positive _ qMiddle_chain_degrees qMiddle_last_unit]
  · rw [qMiddle_chain_signsAtZero, qMiddle_chain_signsAtEight]
    decide
  · norm_num [qMiddle, quartic_eval_asReal]
  · intro x hx
    apply quartic_pos_atLarge _ _ _ _ _ _ _ _ x hx <;> norm_num

theorem qRight_positiveRootCount : positiveRootCount (asReal qRight) = 4 := by
  rw [sturm_positive _ qRight_chain_degrees qRight_last_unit]
  · rw [qRight_chain_signsAtZero, qRight_chain_signsAtEight]
    decide
  · norm_num [qRight, quartic_eval_asReal]
  · intro x hx
    apply quartic_pos_atLarge _ _ _ _ _ _ _ _ x hx <;> norm_num

end D05Sturm
