import PrefixSharing.OrderedLayouts

/-! The finite race of Section 6.1 uses the actual density and survival
functions of the independent exponential clocks. Times are discarded after
recording the next winner. -/
namespace PrefixSharing
open Finset Set Real MeasureTheory ProbabilityTheory
noncomputable section

theorem exponential_survival {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    1 - cdf (expMeasure r) t = exp (-(r*t)) := by
  rw [cdf_expMeasure_eq hr,ite_eq_left ht]; ring

/-- Integrate the density of clock b times the product of survival
probabilities of all other clocks. This is precisely its first-place mass
in the finite race, even for unequal positive weights. -/
theorem first_clock_mass (r : ℕ → ℝ) (hr : ∀ a, 0 < r a) (U : Request)
    {b : ℕ} (hb : b ∈ U) :
    (∫ t in Ioi (0:ℝ), (exponentialPDF (r b) t).toReal *
        ∏ a ∈ U.erase b, (1 - cdf (expMeasure (r a)) t)) = r b / totalRate r U := by
  have rates : (∑ a ∈ U.erase b, r a) + r b = totalRate r U := by
    unfold totalRate
    simpa only [sum_coe_sort] using sum_erase_add _ r hb
  calc
    _ = ∫ t in Ioi (0:ℝ), r b * exp (-totalRate r U*t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 ≤ t := (show 0 < t from ht).le
      have sumE : (∑ a ∈ U.erase b, -(r a*t)) = -((∑ a ∈ U.erase b, r a)*t) := by
        rw [sum_mul,sum_neg_distrib]
      simp only [exponentialPDF_of_nonneg ht', ENNReal.toReal_ofReal (mul_nonneg (hr _).le (exp_pos _).le),
        exponential_survival (hr _) ht', ← exp_sum, mul_assoc,← exp_add, sumE]
      rw [← rates]
      ring_nf
    _ = _ := exponential_first_density (totalRate_pos hr ⟨b,hb⟩)

end
end PrefixSharing
