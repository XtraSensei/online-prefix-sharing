import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Theorem 5.5 and Appendix E.2: the actual two extremal objectives. -/
namespace PrefixSharing
open Set Real

noncomputable section
def batchObj (a x : ℝ) := (1-a/x) * (1-exp (-1/x))
def rollObj (a u : ℝ) := (1/2 : ℝ) * (u/(a+u))^2 * (1-exp (-2/u))
def batchConstant (a : ℝ) := sSup (batchObj a '' Ioi a)
def rollConstant (a : ℝ) := sSup (rollObj a '' Ioi 0)
def colorObj (a : ℝ) (j : ℕ) := (j:ℝ) / (2 * (j+1) * (1+a*j))
def colorConstant (a : ℝ) := sSup {v | ∃ j : ℕ, 1 ≤ j ∧ v = colorObj a j}

theorem color_half : colorConstant (1/2) = 1/6 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, 1, by decide, rfl⟩
    · rintro v ⟨j,hj,rfl⟩
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      have hprod : (0:ℝ) ≤ ((j:ℝ)-1)*(j-2) := by
        rcases eq_or_lt_of_le hj with h | h
        · subst j; norm_num
        · have ht : (2:ℝ) ≤ j := by exact_mod_cast h
          exact mul_nonneg (by linarith) (by linarith)
      unfold colorObj
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨j,hj,rfl⟩
      unfold colorObj
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg (j:ℝ), Nat.cast_nonneg (α := ℝ) j]
    · exact ⟨1, by decide, by norm_num [colorObj]⟩

private theorem ratio_bounds {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 < u/(a+u) ∧ u/(a+u) < 1 := by
  exact ⟨div_pos hu (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

private theorem roll_positive {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 < rollObj a u := by
  have he : exp (-2/u) < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hu)
  unfold rollObj
  positivity

/-- The compactness step is necessary to turn a pointwise strict inequality
into a strict inequality of suprema. The two estimates localize a maximizer. -/
private theorem roll_envelopes {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    rollObj a u ≤ u/a ∧ rollObj a u ≤ 1/u := by
  obtain ⟨hd,h1⟩ := ratio_bounds ha hu
  have hsq : (u/(a+u))^2 ≤ 1 := by nlinarith [sq_nonneg (u/(a+u)), mul_nonneg hd.le (sub_nonneg.mpr h1.le)]
  have hf : 0 ≤ 1-exp (-2/u) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hu.le))
  have hev : 1-exp (-2/u) ≤ 2/u := by
    have h := add_one_le_exp ((-2)/u)
    rw [neg_div] at h ⊢
    linarith
  constructor
  · calc
      rollObj a u ≤ (1/2:ℝ) * (u/(a+u))^2 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [exp_pos (-2/u)]) (by positivity)
      _ ≤ u/(a+u) := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr h1.le)]
      _ ≤ u/a := div_le_div_of_nonneg_left hu.le ha (by linarith)
  · calc
      rollObj a u ≤ (1/2:ℝ) * 1 * (1-exp (-2/u)) := by
        unfold rollObj
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hf
      _ ≤ 1/u := by linarith [show 2/u = 2*(1/u) by ring]

theorem roll_attained {a : ℝ} (ha : 0 < a) :
    ∃ u > 0, ∀ v > 0, rollObj a v ≤ rollObj a u := by
  let z := rollObj a a
  have hz : 0 < z := roll_positive ha ha
  let lo := min a (a*z)
  let hi := max a (1/z)
  have hlo : 0 < lo := lt_min ha (mul_pos ha hz)
  have haI : a ∈ Icc lo hi := ⟨min_le_left .., le_max_left ..⟩
  have hcont : ContinuousOn (rollObj a) (Icc lo hi) := by
    intro x hx
    have hx' : 0 < x := hlo.trans_le hx.1
    have hn : a+x ≠ 0 := ne_of_gt (by linarith)
    unfold rollObj
    fun_prop (disch := first | exact hn | exact hx'.ne')
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a,haI⟩ hcont
  refine ⟨u,hlo.trans_le hu.1,?_⟩
  intro v hv
  by_cases hl : lo ≤ v
  · by_cases hh : v ≤ hi
    · exact hm ⟨hl,hh⟩
    · apply le_trans _ (hm haI)
      apply (roll_envelopes ha hv).2.trans
      have h : 1/z ≤ v := (le_max_right ..).trans (le_of_not_ge hh)
      have hzv := (div_le_iff₀ hz).mp h
      exact (div_le_iff₀ hv).mpr (by nlinarith)
  · apply le_trans _ (hm haI)
    apply (roll_envelopes ha hv).1.trans
    apply (div_le_iff₀ ha).mpr
    have h : v ≤ a*z := (le_of_not_ge hl).trans (min_le_right ..)
    nlinarith

/-- Strict chord inequality for 1-exp(-y), evaluated at x=a+u as in E.2. -/
theorem roll_lt_batch_at {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    rollObj a u < batchObj a (a+u) := by
  let d := u/(a+u)
  obtain ⟨hd,h1⟩ := ratio_bounds ha hu
  have hd' : 0 < d := hd
  have h1' : d < 1 := h1
  have hs : d/2 + (1-d/2) = 1 := by ring
  have hh := strictConvexOn_exp.2 (mem_univ (-2/u)) (mem_univ 0)
    (ne_of_lt (div_neg_of_neg_of_pos (by norm_num : (-2:ℝ)<0) hu))
    (show 0 < d/2 by positivity) (show 0 < 1-d/2 by linarith) hs
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hh
  have arg : d/2 * (-2/u) = -1/(a+u) := by
    dsimp [d]; field_simp
  rw [arg] at hh
  have lhs : d/2 * (1-exp (-2/u)) < 1-exp (-1/(a+u)) := by linarith
  have fact : 1-a/(a+u) = d := by dsimp [d]; field_simp; ring
  unfold rollObj batchObj
  rw [fact]
  change (1/2:ℝ)*d^2*(1-exp (-2/u)) < _
  nlinarith [mul_lt_mul_of_pos_left lhs hd']

theorem strict_window_constants {a : ℝ} (ha : 0 < a) : rollConstant a < batchConstant a := by
  obtain ⟨u,hu,hm⟩ := roll_attained ha
  have hb : BddAbove (batchObj a '' Ioi a) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hx' : 0 < x := ha.trans hx
    have h₁ : 0 ≤ 1-a/x := sub_nonneg.mpr ((div_le_one hx').mpr (le_of_lt hx))
    have h₂ : 1-a/x ≤ 1 := by linarith [div_pos ha hx']
    exact (mul_le_mul_of_nonneg_left (by linarith [exp_pos (-1/x)] : 1-exp (-1/x) ≤ 1) h₁).trans (by simpa using h₂)
  calc
    rollConstant a ≤ rollObj a u := csSup_le ⟨_,u,hu,rfl⟩ (by rintro _ ⟨v,hv,rfl⟩; exact hm v hv)
    _ < batchObj a (a+u) := roll_lt_batch_at ha hu
    _ ≤ batchConstant a := le_csSup hb ⟨a+u, by simpa using hu, rfl⟩

end
end PrefixSharing
