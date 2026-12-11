module

public import D05Sturm.RealPolynomial
public import D05Sturm.StripTail
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum

/-! Distinct complex roots certify the in-out-in pattern, including the negative case. -/

@[expose] public section

noncomputable section

namespace D05Sturm

open Polynomial

private theorem mem_real_root_image {p : ℝ[X]} (hp : p ≠ 0) (z : ℂ) :
    z ∈ p.roots.toFinset.image Complex.ofReal ↔ (p.map Complex.ofRealHom).eval z = 0 ∧ z.im = 0 := by
  classical
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Multiset.mem_toFinset, mem_roots hp, IsRoot.def] at hx
    refine ⟨?_, Complex.ofReal_im _⟩
    rw [eval_map]
    change p.eval₂ Complex.ofRealHom (Complex.ofRealHom x) = 0
    rw [eval₂_at_apply Complex.ofRealHom x, hx, map_zero]
  · intro ⟨hz, hi⟩
    have he : (z.re : ℂ) = z := Complex.ext (Complex.ofReal_re _) (hi.symm)
    refine ⟨z.re, ?_, he⟩
    rw [← he, eval_map] at hz
    change p.eval₂ Complex.ofRealHom (Complex.ofRealHom z.re) = 0 at hz
    rw [eval₂_at_apply Complex.ofRealHom z.re, map_eq_zero] at hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz)

theorem allRealZeros_of_full_real_count (p : ℝ[X]) (hp : p ≠ 0)
    (hc : p.roots.toFinset.card = p.natDegree) :
    AllRealZeros (fun z => (p.map Complex.ofRealHom).eval z) := by
  classical
  let pc := p.map Complex.ofRealHom
  have hn : pc ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hs : p.roots.toFinset.image Complex.ofReal ⊆ pc.roots.toFinset := by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((mem_real_root_image hp z).mp hz).1)
  have hcard : pc.roots.toFinset.card ≤ (p.roots.toFinset.image Complex.ofReal).card := by
    rw [Finset.card_image_of_injective _ Complex.ofReal_injective, hc,
      ← natDegree_map_eq_of_injective Complex.ofRealHom.injective p]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have he := Finset.eq_of_subset_of_card_le hs hcard
  intro z hz
  apply ((mem_real_root_image hp z).mp ?_).2
  rw [he]
  exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)

theorem shiftedPoly_complex_nodup (q : ℚ[X]) (h0 : (asReal q).eval 0 ≠ 0)
    (hs : Squarefree (asReal q)) : ((shiftedPoly q).map Complex.ofRealHom).roots.Nodup := by
  classical
  let qr := asReal q
  let qc := qr.map Complex.ofRealHom
  let p := (shiftedPoly q).map Complex.ofRealHom
  have hcomp : p = qc.comp (X ^ 2) := by simp [p, qc, qr, shiftedPoly, Polynomial.map_comp]
  have hn : p ≠ 0 := by
    intro hz
    have he := congrArg (eval 0) hz
    rw [hcomp] at he
    simp only [eval_comp, eval_pow, eval_X, zero_pow (by decide : (2 : ℕ) ≠ 0), eval_zero] at he
    change (qr.map Complex.ofRealHom).eval (Complex.ofRealHom 0) = 0 at he
    rw [eval_map, eval₂_at_apply Complex.ofRealHom (0 : ℝ), map_eq_zero] at he
    exact h0 he
  have hsep : qr.Separable := PerfectField.separable_iff_squarefree.mpr hs
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  apply le_of_not_gt
  intro h
  obtain ⟨hz, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp h
  rw [IsRoot.def, hcomp, eval_comp, eval_pow, eval_X, eval_map] at hz
  have hz0 : z ≠ 0 := by
    intro hz'
    subst z
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz
    change qr.eval₂ Complex.ofRealHom (Complex.ofRealHom 0) = 0 at hz
    rw [eval₂_at_apply Complex.ofRealHom (0 : ℝ), map_eq_zero] at hz
    exact h0 hz
  have hqdz := hsep.eval₂_derivative_ne_zero Complex.ofRealHom hz
  rw [IsRoot.def, hcomp, derivative_comp, eval_mul, eval_comp, eval_pow, eval_X] at hd
  dsimp only [qc] at hd
  rw [derivative_map, eval_map, derivative_X_pow] at hd
  norm_num at hd
  exact hd.elim hz0 hqdz

theorem not_allRealZeros_of_distinct_complex_count (p : ℝ[X]) (hp : p ≠ 0)
    (hnd : (p.map Complex.ofRealHom).roots.Nodup) (hc : p.roots.toFinset.card < p.natDegree) :
    ¬ AllRealZeros (fun z => (p.map Complex.ofRealHom).eval z) := by
  classical
  intro ha
  let pc := p.map Complex.ofRealHom
  have hn : pc ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hs : pc.roots.toFinset ⊆ p.roots.toFinset.image Complex.ofReal := by
    intro z hz
    have he : pc.eval z = 0 := (mem_roots hn).mp (Multiset.mem_toFinset.mp hz)
    exact (mem_real_root_image hp z).mpr ⟨he, ha z he⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective, Multiset.toFinset_card_of_nodup hnd,
    ← (IsAlgClosed.splits pc).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective Complex.ofRealHom.injective p] at hcard
  exact (not_le_of_gt hc) hcard

private theorem nonzero_shifted (q : ℚ[X]) (hd : q.natDegree = 4) : shiftedPoly q ≠ 0 := by
  intro h
  have hd' := shiftedPoly_degree q hd
  rw [h, natDegree_zero] at hd'
  cases hd'

theorem left_mem : (6 / 25 : ℝ) ∈ omegaSet := by
  have hd := qDegree_of_chain qLeft qLeft_chain_degrees
  refine ⟨by norm_num, ?_⟩
  have h := allRealZeros_of_full_real_count _ (nonzero_shifted qLeft hd)
    (shiftedPoly_left_realRootCount.trans (shiftedPoly_degree _ hd).symm)
  simpa only [shiftedPoly_left_eval] using h

theorem middle_not_mem : (3 / 10 : ℝ) ∉ omegaSet := by
  have hd := qDegree_of_chain qMiddle qMiddle_chain_degrees
  intro hm
  have h := not_allRealZeros_of_distinct_complex_count _ (nonzero_shifted qMiddle hd)
    (shiftedPoly_complex_nodup qMiddle (by norm_num [asReal, qMiddle, quartic])
      (asReal_squarefree _ qMiddle_last_unit))
    (by rw [shiftedPoly_middle_realRootCount, shiftedPoly_degree _ hd]; decide)
  exact h (by simpa only [shiftedPoly_middle_eval] using hm.2)

theorem right_mem : (12 / 25 : ℝ) ∈ omegaSet := by
  have hd := qDegree_of_chain qRight qRight_chain_degrees
  refine ⟨by norm_num, ?_⟩
  have h := allRealZeros_of_full_real_count _ (nonzero_shifted qRight hd)
    (shiftedPoly_right_realRootCount.trans (shiftedPoly_degree _ hd).symm)
  simpa only [shiftedPoly_right_eval] using h

def distinctNonrealRootCount (p : ℝ[X]) : ℕ :=
  (((p.map Complex.ofRealHom).roots.toFinset).filter (fun z => z.im ≠ 0)).card

theorem distinctNonrealRootCount_eq (p : ℝ[X]) (hp : p ≠ 0)
    (hn : (p.map Complex.ofRealHom).roots.Nodup) :
    distinctNonrealRootCount p = p.natDegree - p.roots.toFinset.card := by
  classical
  let pc := p.map Complex.ofRealHom
  let re := p.roots.toFinset.image Complex.ofReal
  have hp' : pc ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hsub : re ⊆ pc.roots.toFinset := by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hp').mpr ((mem_real_root_image hp z).mp hz).1)
  have heq : pc.roots.toFinset.filter (fun z => z.im ≠ 0) = pc.roots.toFinset \ re := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, re, mem_real_root_image hp,
      Multiset.mem_toFinset, mem_roots hp', IsRoot.def, pc]
    tauto
  unfold distinctNonrealRootCount
  change (pc.roots.toFinset.filter _).card = _
  rw [heq, Finset.card_sdiff_of_subset hsub, Multiset.toFinset_card_of_nodup hn,
    ← (IsAlgClosed.splits pc).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective Complex.ofRealHom.injective p]
  dsimp only [re]
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective]

theorem middle_nonrealRootCount : distinctNonrealRootCount (shiftedPoly qMiddle) = 4 := by
  have hd := qDegree_of_chain qMiddle qMiddle_chain_degrees
  rw [distinctNonrealRootCount_eq _ (nonzero_shifted qMiddle hd)
      (shiftedPoly_complex_nodup qMiddle (by norm_num [asReal, qMiddle, quartic])
        (asReal_squarefree _ qMiddle_last_unit)),
    shiftedPoly_degree _ hd, shiftedPoly_middle_realRootCount]

end D05Sturm
