module

public import D05Sturm.RootCounts
public import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic.NormNum

/-! The published exact sign and variation rows at the two one-sided limits. -/

@[expose] public section

noncomputable section

namespace D05Sturm

open Filter Polynomial
open scoped Topology

private theorem eval_sign_near_zero (p : ℝ[X]) (h : SignType.sign (p.eval 0) ≠ 0) :
    ∀ᶠ x in 𝓝[Set.Ioi 0] (0 : ℝ), SignType.sign (p.eval x) = SignType.sign (p.eval 0) := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  rcases lt_trichotomy (p.eval 0) 0 with hp | hp | hp
  · filter_upwards [Filter.Tendsto.eventually_lt_const hp p.continuousAt] with x hx
    simp only [sign_neg hx, sign_neg hp]
  · exact False.elim (h (by simp [hp]))
  · filter_upwards [Filter.Tendsto.eventually_const_lt hp p.continuousAt] with x hx
    simp only [sign_pos hx, sign_pos hp]

private theorem eval_sign_atTop (p : ℝ[X]) :
    ∀ᶠ x in atTop, SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd]
    simp
  have hp : p ≠ 0 := by intro h; exact hd (by simp [h])
  have hd' : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  rcases lt_trichotomy p.leadingCoeff 0 with hs | hs | hs
  · filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos hd' hs.le).eventually_lt_atBot 0]
      with x hx
    simp only [sign_neg hx, sign_neg hs]
  · exact False.elim (hp (leadingCoeff_eq_zero.mp hs))
  · filter_upwards [(p.tendsto_atTop_of_leadingCoeff_nonneg hd' hs.le).eventually_gt_atTop 0]
      with x hx
    simp only [sign_pos hx, sign_pos hs]

private theorem eventually_map_eq {α β γ : Type*} (l : Filter α) (f : α → β → γ)
    (g : β → γ) (L : List β) (h : ∀ p ∈ L, ∀ᶠ x in l, f x p = g p) :
    ∀ᶠ x in l, L.map (f x) = L.map g := by
  induction L with
  | nil => exact Eventually.of_forall (fun _ => rfl)
  | cons p L ih =>
    filter_upwards [h p (by simp), ih (fun q hq => h q (by simp [hq]))] with x hp hL
    simp only [List.map_cons, hp, hL]

def SturmEndpointRow (p : ℚ[X]) (atZero atInfty : List SignType) (vZero vInfty : ℕ) : Prop :=
  let signs := fun x : ℝ => (Sturm.sturmSeq (asReal p)).map (fun q => SignType.sign (q.eval x))
  (∀ᶠ x in 𝓝[Set.Ioi 0] (0 : ℝ), signs x = atZero) ∧
  (∀ᶠ x in atTop, signs x = atInfty) ∧
  Sturm.signChanges atZero = vZero ∧ Sturm.signChanges atInfty = vInfty

private theorem sturm_endpoint_row (p : ℚ[X]) (s0 sInf : List SignType) (v0 vInf : ℕ)
    (hd : (qChain p).map natDegree = [4, 3, 2, 1, 0]) (hu : IsUnit (qLast p))
    (hz : (qChain p).map (fun q => SignType.sign (q.eval 0)) = s0) (hnz : 0 ∉ s0)
    (hi : (qChain p).map (fun q => SignType.sign q.leadingCoeff) = sInf)
    (hv0 : Sturm.signChanges s0 = v0) (hvInf : Sturm.signChanges sInf = vInf) :
    SturmEndpointRow p s0 sInf v0 vInf := by
  unfold SturmEndpointRow
  rw [chain_asReal p hd hu]
  refine ⟨?_, ?_, hv0, hvInf⟩
  · rw [← hz]
    simp only [List.map_map]
    apply eventually_map_eq
    intro q hq
    have he : SignType.sign ((asReal q).eval 0) = SignType.sign (q.eval 0) := by
      simpa using sign_eval_asReal q 0
    rw [← he]
    apply eval_sign_near_zero
    rw [he]
    intro h0
    apply hnz
    rw [← hz, ← h0]
    exact List.mem_map_of_mem hq
  · rw [← hi]
    simp only [List.map_map]
    apply eventually_map_eq
    intro q _
    have he : SignType.sign (asReal q).leadingCoeff = SignType.sign q.leadingCoeff := by
      simp [asReal, leadingCoeff_map, sign_apply]
    rw [← he]
    exact eval_sign_atTop (asReal q)

theorem qLeft_published_endpoints :
    SturmEndpointRow qLeft [1, -1, 1, -1, 1] [1, 1, 1, 1, 1] 4 0 := by
  exact sturm_endpoint_row _ _ _ _ _ qLeft_chain_degrees qLeft_last_unit
    qLeft_chain_signsAtZero (by decide) qLeft_chain_leadingSigns (by decide) (by decide)

theorem qMiddle_published_endpoints :
    SturmEndpointRow qMiddle [1, -1, 1, -1, -1] [1, 1, 1, 1, -1] 3 1 := by
  exact sturm_endpoint_row _ _ _ _ _ qMiddle_chain_degrees qMiddle_last_unit
    qMiddle_chain_signsAtZero (by decide) qMiddle_chain_leadingSigns (by decide) (by decide)

theorem qRight_published_endpoints :
    SturmEndpointRow qRight [1, -1, 1, -1, 1] [1, 1, 1, 1, 1] 4 0 := by
  exact sturm_endpoint_row _ _ _ _ _ qRight_chain_degrees qRight_last_unit
    qRight_chain_signsAtZero (by decide) qRight_chain_leadingSigns (by decide) (by decide)

end D05Sturm
