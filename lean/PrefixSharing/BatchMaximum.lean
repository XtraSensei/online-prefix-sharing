import PrefixSharing.WindowConstants
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Appendix E.2. Substitute y=1/x in the fixed-batch objective. The sign
of the derivative is the sign of 1+1/a-(exp y+y). -/
namespace PrefixSharing
open Set Real
noncomputable section

theorem batch_stationary_root {a : ℝ} (ha : 0 < a) :
    ∃! y : ℝ, 0 < y ∧ exp y + y = 1+1/a := by
  let f (z : ℝ) := exp z + z
  have mono : StrictMono f := fun _ _ h => add_lt_add (exp_lt_exp.mpr h) h
  have hpos : 0 < 1/a := one_div_pos.mpr ha
  have atLeft : f 0 < 1+1/a := by simpa [f] using hpos
  have atRight : 1+1/a < f (1/a) := by
    unfold f; linarith [Real.one_lt_exp_iff.mpr hpos]
  have continuous : Continuous f := continuous_exp.add continuous_id
  have target : 1+1/a ∈ Icc (f 0) (f (1/a)) := ⟨atLeft.le,atRight.le⟩
  obtain ⟨y,_,root⟩ := intermediate_value_Icc hpos.le continuous.continuousOn target
  have hy : 0 < y := mono.lt_iff_lt.mp (atLeft.trans_eq root.symm)
  exact ⟨y,⟨hy,root⟩,fun z hz => mono.injective (hz.2.trans root.symm)⟩

private def objective (a z : ℝ) := (1-a*z)*(1-exp (-z))

private theorem batch_deriv {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (objective a) (a*exp (-z)*(1+1/a-(exp z+z))) z := by
  have h₁ := (hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).const_mul a)
  have h₂ := (hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).neg.exp)
  convert h₁.mul h₂ using 1
  · rfl
  · simp only [Pi.sub_apply,Pi.neg_apply,id_eq,mul_one,zero_sub,mul_neg,neg_neg]
    rw [exp_neg]
    field_simp
    ring

theorem batch_maximum_at_root {a y : ℝ} (ha : 0 < a) (hy : 0 < y)
    (root : exp y + y = 1+1/a) :
    a < 1/y ∧ batchObj a (1/y) = batchConstant a := by
  have hbound : y < 1/a := by linarith [one_lt_exp_iff.mpr hy]
  have domain : a < 1/y := (lt_div_iff₀ hy).mpr (by
    have h := (lt_div_iff₀ ha).mp hbound; linarith)
  have differentiable : Differentiable ℝ (objective a) := fun z => (batch_deriv ha z).differentiableAt
  have growing : MonotoneOn (objective a) (Iic y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) differentiable.continuous.continuousOn
      differentiable.differentiableOn
    intro z hz
    have zy : z ≤ y := interior_subset hz
    rw [(batch_deriv ha z).deriv]
    exact mul_nonneg (mul_pos ha (exp_pos _)).le (by linarith [exp_le_exp.mpr zy])
  have falling : AntitoneOn (objective a) (Ici y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) differentiable.continuous.continuousOn
      differentiable.differentiableOn
    intro z hz
    have yz : y ≤ z := interior_subset hz
    rw [(batch_deriv ha z).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos ha (exp_pos _)).le (by linarith [exp_le_exp.mpr yz])
  have global (z : ℝ) : objective a z ≤ objective a y := by
    rcases le_total z y with hz|hz
    · exact growing (mem_Iic.mpr hz) (mem_Iic.mpr (le_refl y)) hz
    · exact falling (mem_Ici.mpr (le_refl y)) (mem_Ici.mpr hz) hz
  have sub (x : ℝ) : batchObj a x = objective a (1/x) := by
    simp only [batchObj,objective,div_eq_mul_inv,neg_mul,one_mul]
  have elem : batchObj a (1/y) ∈ batchObj a '' Ioi a := ⟨_,domain,rfl⟩
  have upper : ∀ v ∈ batchObj a '' Ioi a, v ≤ batchObj a (1/y) := by
    rintro _ ⟨x,_,rfl⟩
    simpa only [sub,one_div,inv_inv] using global (1/x)
  exact ⟨domain,le_antisymm (le_csSup ⟨_,upper⟩ elem)
    (csSup_le ⟨_,elem⟩ upper)⟩

end
end PrefixSharing
