import D05Sturm

open D05Sturm

-- Consume the public library, not the Comparator's Challenge module.
example : (6 / 25 : ℝ) ∈ omegaSet ∧ (3 / 10 : ℝ) ∉ omegaSet ∧
    (12 / 25 : ℝ) ∈ omegaSet :=
  ⟨left_mem, middle_not_mem, right_mem⟩

-- Application of the tail to a shift not in the three-point witness.
example : (1 / 2 : ℝ) ∈ omegaSet := by
  apply tail_mem_omegaSet
  norm_num

example : (shiftedPoly qMiddle).roots.toFinset.card = 4 :=
  shiftedPoly_middle_realRootCount
