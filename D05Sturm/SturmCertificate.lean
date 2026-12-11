module

public import D05Sturm.Specializations
public import Formalizations.Analysis.Polynomial.RealRoots.Sturm
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact rational signed-remainder chains used in the published certificate. -/

@[expose] public section

noncomputable section

namespace D05Sturm

open Polynomial

def quartic (a b c d : ℚ) : ℚ[X] :=
  X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C c * X + C d

def qLeft : ℚ[X] := quartic (2237 / 1250) (161441 / 250000)
  (5715517 / 97656250) (173989 / 976562500)

def qMiddle : ℚ[X] := quartic (3371 / 1250) (1333057 / 1250000)
  (267506531 / 1953125000) (906531301 / 9765625000000)

def qRight : ℚ[X] := quartic (1657 / 250) (5734597 / 1250000)
  (194818069 / 244140625) (1243480589 / 122070312500)

def qDeriv (p : ℚ[X]) : ℚ[X] := derivative p
def qSecond (p : ℚ[X]) : ℚ[X] := -(p % qDeriv p)
def qThird (p : ℚ[X]) : ℚ[X] := -(qDeriv p % qSecond p)
def qLast (p : ℚ[X]) : ℚ[X] := -(qSecond p % qThird p)

def qChain (p : ℚ[X]) : List ℚ[X] := [p, qDeriv p, qSecond p, qThird p, qLast p]


private theorem signed_remainder_eq {p q k r : ℚ[X]}
    (hq : q ≠ 0) (hdeg : r.degree < q.degree) (h : p = q * k - r) :
    -(p % q) = r := by
  have hdvd : q ∣ p - (-r) := ⟨k, by rw [h]; ring⟩
  have hr : (-r) % q = -r := (mod_eq_self_iff hq).2 (by simpa using hdeg)
  rw [mod_eq_of_dvd_sub hdvd, hr, neg_neg]

private def sLeft1 : ℚ[X] := C (4 : ℚ) * X ^ 3 + C (-6711 / 1250 : ℚ) * X ^ 2 + C (161441 / 125000 : ℚ) * X + C (-5715517 / 97656250 : ℚ)

private def sLeft2 : ℚ[X] := C (6940457 / 25000000 : ℚ) * X ^ 2 + C (-1257027953 / 12500000000 : ℚ) * X + C (12437633529 / 1953125000000 : ℚ)

private def sLeft3 : ℚ[X] := C (828402768035302424 / 3763276825691328125 : ℚ) * X + C (-14765205772420796408 / 470409603211416015625 : ℚ)

private def sLeft4 : ℚ[X] := C (194899989813946950830191281851112286310139561 / 83770891856512582460774600236850070312500000000 : ℚ)

private theorem derLeft : qDeriv qLeft = sLeft1 := by
  apply Polynomial.funext
  intro x
  simp [qDeriv, qLeft, quartic, sLeft1, derivative_sub, derivative_add, derivative_mul]
  ring

private theorem remLeft2 : -(qLeft % sLeft1) = sLeft2 := by
  apply signed_remainder_eq (k := C (1 / 4 : ℚ) * X + C (-2237 / 20000 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sLeft1] at hc
  · have hq : sLeft1.degree = 3 := by unfold sLeft1; compute_degree!
    have hr : sLeft2.degree = 2 := by unfold sLeft2; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [qLeft, quartic, sLeft1, sLeft2]
    ring

private theorem remLeft3 : -(sLeft1 % sLeft2) = sLeft3 := by
  apply signed_remainder_eq (k := C (100000000 / 6940457 : ℚ) * X + C (-680142547940000 / 48169943368849 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sLeft2] at hc
  · have hq : sLeft2.degree = 2 := by unfold sLeft2; compute_degree!
    have hr : sLeft3.degree = 1 := by unfold sLeft3; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [sLeft1, sLeft2, sLeft3]
    ring

private theorem remLeft4 : -(sLeft2 % sLeft3) = sLeft4 := by
  apply signed_remainder_eq (k := C (334321420643931623993 / 265088885771296775680 : ℚ) * X + C (-3801911123687563598770127686841625641319 / 13725022921771021510373310502805515520000 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sLeft3] at hc
  · have hq : sLeft3.degree = 1 := by unfold sLeft3; compute_degree!
    have hr : sLeft4.degree = 0 := by unfold sLeft4; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [sLeft2, sLeft3, sLeft4]
    ring

private theorem qLeft_chain : qChain qLeft = [qLeft, sLeft1, sLeft2, sLeft3, sLeft4] := by
  have h2 : qSecond qLeft = sLeft2 := by rw [qSecond, derLeft, remLeft2]
  have h3 : qThird qLeft = sLeft3 := by rw [qThird, derLeft, h2, remLeft3]
  have h4 : qLast qLeft = sLeft4 := by rw [qLast, h2, h3, remLeft4]
  rw [qChain, derLeft, h2, h3, h4]

private def sMiddle1 : ℚ[X] := C (4 : ℚ) * X ^ 3 + C (-10113 / 1250 : ℚ) * X ^ 2 + C (1333057 / 625000 : ℚ) * X + C (-267506531 / 1953125000 : ℚ)

private def sMiddle2 : ℚ[X] := C (20760353 / 25000000 : ℚ) * X ^ 2 + C (-16048518991 / 62500000000 : ℚ) * X + C (898138390797 / 39062500000000 : ℚ)

private def sMiddle3 : ℚ[X] := C (130746946774951298 / 1346850802139403125 : ℚ) * X + C (-88885671111913734677 / 1683563502674253906250 : ℚ)

private def sMiddle4 : ℚ[X] := C (-43059916805571817041269482125665152792844761641 / 333882111151795852051197856872750078125000000000 : ℚ)

private theorem derMiddle : qDeriv qMiddle = sMiddle1 := by
  apply Polynomial.funext
  intro x
  simp [qDeriv, qMiddle, quartic, sMiddle1, derivative_sub, derivative_add, derivative_mul]
  ring

private theorem remMiddle2 : -(qMiddle % sMiddle1) = sMiddle2 := by
  apply signed_remainder_eq (k := C (1 / 4 : ℚ) * X + C (-3371 / 20000 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sMiddle1] at hc
  · have hq : sMiddle1.degree = 3 := by unfold sMiddle1; compute_degree!
    have hr : sMiddle2.degree = 2 := by unfold sMiddle2; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [qMiddle, quartic, sMiddle1, sMiddle2]
    ring

private theorem remMiddle3 : -(sMiddle1 % sMiddle2) = sMiddle3 := by
  apply signed_remainder_eq (k := C (100000000 / 20760353 : ℚ) * X + C (-3557048238140000 / 430992256684609 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sMiddle2] at hc
  · have hq : sMiddle2.degree = 2 := by unfold sMiddle2; compute_degree!
    have hr : sMiddle3.degree = 1 := by unfold sMiddle3; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [sMiddle1, sMiddle2, sMiddle3]
    ring

private theorem remMiddle4 : -(sMiddle2 % sMiddle3) = sMiddle4 := by
  apply signed_remainder_eq (k := C (8947551389039092506977 / 1045975574199610384000 : ℚ) * X + C (171567345965867164347728342347873533769299 / 85473820454859738125106651359424020000000 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sMiddle3] at hc
  · have hq : sMiddle3.degree = 1 := by unfold sMiddle3; compute_degree!
    have hr : sMiddle4.degree = 0 := by unfold sMiddle4; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [sMiddle2, sMiddle3, sMiddle4]
    ring

private theorem qMiddle_chain : qChain qMiddle = [qMiddle, sMiddle1, sMiddle2, sMiddle3, sMiddle4] := by
  have h2 : qSecond qMiddle = sMiddle2 := by rw [qSecond, derMiddle, remMiddle2]
  have h3 : qThird qMiddle = sMiddle3 := by rw [qThird, derMiddle, h2, remMiddle3]
  have h4 : qLast qMiddle = sMiddle4 := by rw [qLast, h2, h3, remMiddle4]
  rw [qChain, derMiddle, h2, h3, h4]

private def sRight1 : ℚ[X] := C (4 : ℚ) * X ^ 3 + C (-4971 / 250 : ℚ) * X ^ 2 + C (5734597 / 625000 : ℚ) * X + C (-194818069 / 244140625 : ℚ)

private def sRight2 : ℚ[X] := C (29715541 / 5000000 : ℚ) * X ^ 2 + C (-200150611477 / 62500000000 : ℚ) * X + C (312865695621 / 976562500000 : ℚ)

private def sRight3 : ℚ[X] := C (300918048703776390872 / 507245735824150390625 : ℚ) * X + C (-10000355556006007247288 / 63405716978018798828125 : ℚ)

private def sRight4 : ℚ[X] := C (245281540440760879747183011310639875250459379370993 / 2210734180558797364127825294453567502939062500000000 : ℚ)

private theorem derRight : qDeriv qRight = sRight1 := by
  apply Polynomial.funext
  intro x
  simp [qDeriv, qRight, quartic, sRight1, derivative_sub, derivative_add, derivative_mul]
  ring

private theorem remRight2 : -(qRight % sRight1) = sRight2 := by
  apply signed_remainder_eq (k := C (1 / 4 : ℚ) * X + C (-1657 / 4000 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sRight1] at hc
  · have hq : sRight1.degree = 3 := by unfold sRight1; compute_degree!
    have hr : sRight2.degree = 2 := by unfold sRight2; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [qRight, quartic, sRight1, sRight2]
    ring

private theorem remRight3 : -(sRight1 % sRight2) = sRight3 := by
  apply signed_remainder_eq (k := C (20000000 / 29715541 : ℚ) * X + C (-154945771050400 / 51941963348393 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sRight2] at hc
  · have hq : sRight2.degree = 2 := by unfold sRight2; compute_degree!
    have hr : sRight3.degree = 1 := by unfold sRight3; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [sRight1, sRight2, sRight3]
    ring

private theorem remRight4 : -(sRight2 % sRight3) = sRight4 := by
  apply signed_remainder_eq (k := C (192935442687458684451625 / 19258755117041689015808 : ℚ) * X + C (-198108816129500202715903475656106841625533699 / 72441337628550672027740579248654499936307200 : ℚ))
  · intro hn
    have hc := congrArg (fun p : ℚ[X] => p.eval 0) hn
    norm_num [sRight3] at hc
  · have hq : sRight3.degree = 1 := by unfold sRight3; compute_degree!
    have hr : sRight4.degree = 0 := by unfold sRight4; compute_degree!
    rw [hq, hr]
    decide
  · apply Polynomial.funext
    intro x
    simp [sRight2, sRight3, sRight4]
    ring

private theorem qRight_chain : qChain qRight = [qRight, sRight1, sRight2, sRight3, sRight4] := by
  have h2 : qSecond qRight = sRight2 := by rw [qSecond, derRight, remRight2]
  have h3 : qThird qRight = sRight3 := by rw [qThird, derRight, h2, remRight3]
  have h4 : qLast qRight = sRight4 := by rw [qLast, h2, h3, remRight4]
  rw [qChain, derRight, h2, h3, h4]


theorem qLeft_chain_degrees : (qChain qLeft).map natDegree = [4, 3, 2, 1, 0] := by
  rw [qLeft_chain]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [qLeft, sLeft1, sLeft2, sLeft3, sLeft4, quartic]; compute_degree!

theorem qLeft_chain_signsAtZero :
    (qChain qLeft).map (fun p => SignType.sign (p.eval 0)) = [1, -1, 1, -1, 1] := by
  rw [qLeft_chain]
  norm_num [qLeft, sLeft1, sLeft2, sLeft3, sLeft4, quartic, sign_apply]

theorem qMiddle_chain_degrees : (qChain qMiddle).map natDegree = [4, 3, 2, 1, 0] := by
  rw [qMiddle_chain]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [qMiddle, sMiddle1, sMiddle2, sMiddle3, sMiddle4, quartic]; compute_degree!

theorem qMiddle_chain_signsAtZero :
    (qChain qMiddle).map (fun p => SignType.sign (p.eval 0)) = [1, -1, 1, -1, -1] := by
  rw [qMiddle_chain]
  norm_num [qMiddle, sMiddle1, sMiddle2, sMiddle3, sMiddle4, quartic, sign_apply]

theorem qRight_chain_degrees : (qChain qRight).map natDegree = [4, 3, 2, 1, 0] := by
  rw [qRight_chain]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [qRight, sRight1, sRight2, sRight3, sRight4, quartic]; compute_degree!

theorem qRight_chain_signsAtZero :
    (qChain qRight).map (fun p => SignType.sign (p.eval 0)) = [1, -1, 1, -1, 1] := by
  rw [qRight_chain]
  norm_num [qRight, sRight1, sRight2, sRight3, sRight4, quartic, sign_apply]


private theorem coprime_of_signed_step {p q : ℚ[X]} (h : IsCoprime q (-(p % q))) :
    IsCoprime p q := by
  have he : p / q * q + p % q = p := by simpa only [mul_comm] using EuclideanDomain.div_add_mod p q
  have hc : IsCoprime (p / q * q + p % q) q :=
    by simpa only [neg_neg] using (h.neg_right.mul_add_right_right (p / q)).symm
  rwa [he] at hc

theorem qCoprime_of_qLast_unit (p : ℚ[X]) (h : IsUnit (qLast p)) :
    IsCoprime p (qDeriv p) := by
  apply coprime_of_signed_step
  apply coprime_of_signed_step
  apply coprime_of_signed_step
  change IsCoprime (qThird p) (qLast p)
  obtain ⟨u, hu⟩ := h
  exact ⟨0, ↑u⁻¹, by simp [← hu]⟩

theorem qLeft_chain_signsAtEight :
    (qChain qLeft).map (fun p => SignType.sign (p.eval 8)) = [1, 1, 1, 1, 1] := by
  rw [qLeft_chain]
  norm_num [qLeft, sLeft1, sLeft2, sLeft3, sLeft4, quartic, sign_apply]

theorem qLeft_last_unit : IsUnit (qLast qLeft) := by
  have he : qLast qLeft = sLeft4 := by
    have hc := congrArg List.getLast? qLeft_chain
    simpa [qChain] using hc
  rw [he, sLeft4, isUnit_C]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem qMiddle_chain_signsAtEight :
    (qChain qMiddle).map (fun p => SignType.sign (p.eval 8)) = [1, 1, 1, 1, -1] := by
  rw [qMiddle_chain]
  norm_num [qMiddle, sMiddle1, sMiddle2, sMiddle3, sMiddle4, quartic, sign_apply]

theorem qMiddle_last_unit : IsUnit (qLast qMiddle) := by
  have he : qLast qMiddle = sMiddle4 := by
    have hc := congrArg List.getLast? qMiddle_chain
    simpa [qChain] using hc
  rw [he, sMiddle4, isUnit_C]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem qRight_chain_signsAtEight :
    (qChain qRight).map (fun p => SignType.sign (p.eval 8)) = [1, 1, 1, 1, 1] := by
  rw [qRight_chain]
  norm_num [qRight, sRight1, sRight2, sRight3, sRight4, quartic, sign_apply]

theorem qRight_last_unit : IsUnit (qLast qRight) := by
  have he : qLast qRight = sRight4 := by
    have hc := congrArg List.getLast? qRight_chain
    simpa [qChain] using hc
  rw [he, sRight4, isUnit_C]
  exact isUnit_iff_ne_zero.mpr (by norm_num)


theorem qLeft_chain_leadingSigns :
    (qChain qLeft).map (fun p => SignType.sign p.leadingCoeff) = [1, 1, 1, 1, 1] := by
  rw [qLeft_chain]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hd : qLeft.natDegree = 4 := by dsimp only [qLeft, quartic]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [qLeft, quartic, coeff_C_mul, sign_apply]
  · have hd : sLeft1.natDegree = 3 := by dsimp only [sLeft1]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sLeft1, coeff_C_mul, sign_apply]
  · have hd : sLeft2.natDegree = 2 := by dsimp only [sLeft2]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sLeft2, coeff_C_mul, sign_apply]
  · have hd : sLeft3.natDegree = 1 := by dsimp only [sLeft3]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sLeft3, coeff_C_mul, sign_apply]
  · have hd : sLeft4.natDegree = 0 := by dsimp only [sLeft4]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sLeft4, coeff_C_mul, sign_apply]

theorem qMiddle_chain_leadingSigns :
    (qChain qMiddle).map (fun p => SignType.sign p.leadingCoeff) = [1, 1, 1, 1, -1] := by
  rw [qMiddle_chain]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hd : qMiddle.natDegree = 4 := by dsimp only [qMiddle, quartic]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [qMiddle, quartic, coeff_C_mul, sign_apply]
  · have hd : sMiddle1.natDegree = 3 := by dsimp only [sMiddle1]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sMiddle1, coeff_C_mul, sign_apply]
  · have hd : sMiddle2.natDegree = 2 := by dsimp only [sMiddle2]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sMiddle2, coeff_C_mul, sign_apply]
  · have hd : sMiddle3.natDegree = 1 := by dsimp only [sMiddle3]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sMiddle3, coeff_C_mul, sign_apply]
  · have hd : sMiddle4.natDegree = 0 := by dsimp only [sMiddle4]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sMiddle4, coeff_C_mul, sign_apply]

theorem qRight_chain_leadingSigns :
    (qChain qRight).map (fun p => SignType.sign p.leadingCoeff) = [1, 1, 1, 1, 1] := by
  rw [qRight_chain]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hd : qRight.natDegree = 4 := by dsimp only [qRight, quartic]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [qRight, quartic, coeff_C_mul, sign_apply]
  · have hd : sRight1.natDegree = 3 := by dsimp only [sRight1]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sRight1, coeff_C_mul, sign_apply]
  · have hd : sRight2.natDegree = 2 := by dsimp only [sRight2]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sRight2, coeff_C_mul, sign_apply]
  · have hd : sRight3.natDegree = 1 := by dsimp only [sRight3]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sRight3, coeff_C_mul, sign_apply]
  · have hd : sRight4.natDegree = 0 := by dsimp only [sRight4]; compute_degree!
    rw [leadingCoeff, hd]
    norm_num [sRight4, coeff_C_mul, sign_apply]

end D05Sturm
