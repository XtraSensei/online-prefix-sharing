import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix A.2. Independent full tapes for each fixed normalized encoding,
the two-sided Hoeffding estimate, and a single table valid for all encodings. -/
namespace PrefixSharing
open Finset Set Real MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section

def tapeTableSize (x : ℕ) := (2+x)^6

/-- The costs are tape coordinates of one fixed encoding. Only independence
across tapes is needed. Different encodings may use the very same tapes. -/
theorem tape_hoeffding {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (positive : 0 < N) (x : ℝ) (hx : 0 < x) (Z : Fin N → Ω → ℝ)
    (meas : ∀ i, AEMeasurable (Z i) μ) (indep : iIndepFun Z μ)
    (range : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Icc 0 x) :
    μ.real {ω | 1/x < |(∑ i, (Z i ω - ∫ t, Z i t ∂μ))/(N:ℝ)|} ≤
      2 * exp (-2 * N/x^4) := by
  let Y (i : Fin N) (ω : Ω) := Z i ω - ∫ t, Z i t ∂μ
  let V : ℝ≥0 := (‖x-(0:ℝ)‖₊/2)^2
  have subg (i : Fin N) : HasSubgaussianMGF (Y i) V μ :=
    hasSubgaussianMGF_of_mem_Icc (meas i) (range i)
  have independence : iIndepFun Y μ :=
    indep.comp (fun i z => z - ∫ t, Z i t ∂μ) (fun _ => measurable_id.sub_const _)
  have h := HasSubgaussianMGF.sum_of_iIndepFun independence (s := univ) (fun i _ => subg i)
  let S (ω : Ω) := ∑ i, Y i ω
  have hn : (0:ℝ) < N := by exact_mod_cast positive
  have hε : 0 ≤ (N:ℝ)/x := (div_pos hn hx).le
  have hsum : (↑(∑ _i : Fin N, V) : ℝ) = N * (x/2)^2 := by simp [V,Real.norm_eq_abs,abs_of_pos hx]
  have he : -((N:ℝ)/x)^2/(2*(N*(x/2)^2)) = -2*N/x^4 := by
    field_simp
  have hi : μ.real {ω | (N:ℝ)/x ≤ S ω} ≤ exp (-2*N/x^4) := by
    simpa only [S,hsum,he] using h.measure_ge_le hε
  have lo : μ.real {ω | (N:ℝ)/x ≤ -S ω} ≤ exp (-2*N/x^4) := by
    simpa only [S,Pi.neg_apply,hsum,he] using h.neg.measure_ge_le hε
  have inclusion : {ω | 1/x < |S ω / (N:ℝ)|} ⊆
      {ω | (N:ℝ)/x ≤ S ω} ∪ {ω | (N:ℝ)/x ≤ -S ω} := by
    intro ω hw
    change 1/x < |S ω / (N:ℝ)| at hw
    rw [abs_div,abs_of_pos hn] at hw
    have ht := (lt_div_iff₀ hn).mp hw
    rw [one_div,inv_mul_eq_div] at ht
    rcases lt_abs.mp ht with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  apply (measureReal_mono inclusion).trans
  apply (measureReal_union_le _ _).trans
  linarith

theorem table_power {x : ℕ} (hx : 0 < x) :
    (x:ℝ)^2 ≤ (tapeTableSize x:ℝ)/(x:ℝ)^4 := by
  have pos : (0:ℝ) < x := by exact_mod_cast hx
  apply (le_div_iff₀ (pow_pos pos 4)).mpr
  have h : (x:ℝ)^6 ≤ (2+x:ℝ)^6 := pow_le_pow_left₀ pos.le (by linarith) _
  unfold tapeTableSize
  push_cast
  linarith only [h, show (x:ℝ)^2*x^4=x^6 by ring]

/-- An explicit sufficient size threshold: 2 ≤ x and 8 C₀² ≤ x.
It implies the eventual bound for each fixed absolute encoding constant. -/
theorem table_union_small {x : ℕ} {C : ℝ} (hx : 2 ≤ x) (hc : 0 ≤ C) (hlarge : 8*C^2 ≤ x) :
    exp (C*x*log (2+x:ℝ)) * (2*exp (-2*(tapeTableSize x:ℝ)/(x:ℝ)^4)) < 1 := by
  have hxr : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hn : 0 < x := by omega
  have hpos : (0:ℝ) < 2+x := by positivity
  let s := Real.sqrt (2+x:ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s^2 = 2+x := Real.sq_sqrt hpos.le
  have hlog : log (2+x:ℝ) ≤ 2*s := by
    have h := log_le_sub_one_of_pos hs
    dsimp [s] at h ⊢
    rw [Real.log_sqrt hpos.le] at h
    linarith
  have hCl : C*log (2+x:ℝ) ≤ x := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hc, sq_nonneg (s-4*C)]
  have hT := table_power hn
  have hexp : C*x*log (2+x:ℝ)+ -2*(tapeTableSize x:ℝ)/(x:ℝ)^4 ≤ -(x:ℝ)^2 := by
    rw [mul_div_assoc]
    nlinarith [mul_le_mul_of_nonneg_right hCl (Nat.cast_nonneg x)]
  have hi : 2 < exp ((x:ℝ)^2) := by
    nlinarith [Real.add_one_le_exp ((x:ℝ)^2),mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) hxr]
  calc
    _ = 2 * exp (C*x*log (2+x:ℝ) + -2*(tapeTableSize x:ℝ)/(x:ℝ)^4) := by rw [exp_add]; ring
    _ ≤ 2 * exp (-(x:ℝ)^2) := by gcongr
    _ < 1 := by rw [exp_neg]; exact (mul_inv_lt_iff₀ (exp_pos _)).mpr (by linarith)

theorem universal_tape_table {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {x : ℕ} {C : ℝ} (hx : 2 ≤ x) (hc : 0 ≤ C)
    (large : 8*C^2 ≤ x) (encodings : (Fintype.card ι:ℝ) ≤ exp (C*x*log (2+x:ℝ)))
    (Z : ι → Fin (tapeTableSize x) → Ω → ℝ)
    (meas : ∀ e i, AEMeasurable (Z e i) μ) (indep : ∀ e, iIndepFun (Z e) μ)
    (range : ∀ e i, ∀ᵐ ω ∂μ, Z e i ω ∈ Icc 0 (x:ℝ)) :
    ∃ ω, ∀ e, |(∑ i, (Z e i ω - ∫ t, Z e i t ∂μ))/(tapeTableSize x:ℝ)| ≤ 1/(x:ℝ) := by
  classical
  let bad (e : ι) := {ω | 1/(x:ℝ) < |(∑ i, (Z e i ω - ∫ t, Z e i t ∂μ))/(tapeTableSize x:ℝ)|}
  have hpos : 0 < tapeTableSize x := by unfold tapeTableSize; positivity
  have he (e : ι) : μ.real (bad e) ≤ 2*exp (-2*(tapeTableSize x:ℝ)/(x:ℝ)^4) :=
    tape_hoeffding μ hpos x (by exact_mod_cast (show 0 < x by omega)) (Z e) (meas e) (indep e) (range e)
  have hsum := Finset.sum_le_sum (s := (univ : Finset ι)) (fun e _ => he e)
  have hs := (measureReal_iUnion_fintype_le (μ := μ) bad).trans hsum
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have hl : μ.real (⋃ e, bad e) < 1 :=
    (hs.trans (mul_le_mul_of_nonneg_right encodings (by positivity))).trans_lt
      (table_union_small hx hc large)
  by_contra! all
  have huniv : (⋃ e, bad e) = Set.univ := by
    apply Set.eq_univ_of_forall; intro ω
    obtain ⟨e,he'⟩ := all ω
    exact Set.mem_iUnion.mpr ⟨e,he'⟩
  simp [huniv] at hl

end
end PrefixSharing
