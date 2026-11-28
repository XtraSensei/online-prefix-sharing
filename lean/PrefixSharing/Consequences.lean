import PrefixSharing.Statements
import PrefixSharing.OrderedLayouts
import PrefixSharing.Accounting

/-! Statements from Sections 5 and 6 whose algebra or order selection can
be completed directly on the concrete objectives. -/
namespace PrefixSharing
open Finset Set Real
noncomputable section

/-- The last optimization in Appendix E.1: saturate a nonnegative miss
fraction at zero. The peak is attained exactly at T=2C. -/
theorem capacity_peak {C T : ℝ} (_hC : 0 < C) (hT : 0 < T) :
    (C/T)*max 0 (1-C/T) ≤ 1/4 ∧
    ((C/T)*max 0 (1-C/T) = 1/4 ↔ T = 2*C) := by
  by_cases h : 0 ≤ 1-C/T
  · rw [max_eq_right h]
    constructor
    · nlinarith [sq_nonneg (C/T-1/2)]
    constructor
    · intro he
      have hv : (C/T-1/2)^2 = 0 := by nlinarith
      rw [pow_two] at hv
      have h' : C/T=1/2 := by rcases mul_eq_zero.mp hv with z | z <;> linarith
      have hc := (div_eq_iff hT.ne').mp h'
      linarith
    · intro ht
      have h' : C/T = 1/2 := (div_eq_iff hT.ne').mpr (by linarith)
      rw [h']; norm_num
  · rw [max_eq_left (le_of_not_ge h)]
    simp only [mul_zero]
    constructor
    · norm_num
    constructor
    · norm_num
    · intro ht
      have he : C/T = 1/2 := (div_eq_iff hT.ne').mpr (by linarith)
      linarith

/-- Taking a minimum over *legal* realized orders turns the online mean
bound into the basic offline single-order estimate of Theorem 6.1. -/
theorem best_weighted_le_clock (w : ℕ → ℝ) (hw : ∀ a, 0 < w a) (I : Finset Request)
    (k : ℕ) (hk : ∀ X ∈ I, X.card ≤ k) :
    bestWeighted I w ≤ ((k+1:ℝ)/2) * weightedOpt w I := by
  let U := I.biUnion id
  let law := race (fun a => (w a)^2) (fun a => sq_pos_of_pos (hw a)) U.card U
  have below : BddBelow {z | ∃ o, isOrder I o ∧ z = singleCost w I o} := by
    refine ⟨0,?_⟩
    rintro _ ⟨o,_,rfl⟩
    exact sum_nonneg (fun q _ => (hw (q.headD 0)).le)
  have order (i : Fin law.count) : isOrder I (law.outcome i) :=
    race_support (fun a => sq_pos_of_pos (hw a)) U.card U le_rfl i
  calc
    _ = law.mean (fun _ => bestWeighted I w) := (law.mean_const _).symm
    _ ≤ law.mean (singleCost w I) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (law.nonneg i)
      exact csInf_le below ⟨law.outcome i,order i,rfl⟩
    _ ≤ _ := exponential_clock_upper w hw I k hk

/-- Worst-case version of the coarse weighted bound, before the separate
sharp root-child correction in the paper. -/
theorem weighted_gap_coarse (k : ℕ) : weightedGap k ≤ (k+1:ℝ)/2 := by
  let S := {v : ℝ | ∃ (I : Finset Request) (w : ℕ → ℝ), (∀ a, 0 < w a) ∧
    (∀ X ∈ I, X.card ≤ k) ∧ 0 < weightedOpt w I ∧ v = bestWeighted I w / weightedOpt w I}
  change sSup S ≤ _
  rcases Set.eq_empty_or_nonempty S with h|h
  · rw [h,Real.sSup_empty]; positivity
  · apply csSup_le h
    rintro v ⟨I,w,hw,hk,hpos,rfl⟩
    exact (div_le_iff₀ hpos).mpr (best_weighted_le_clock w hw I k hk)

end
end PrefixSharing
