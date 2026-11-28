import PrefixSharing.Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corollary 6.3. Keep the explicit dependency on Theorem 6.2. The proof
only solves its two inequalities and accounts for the constant floor at one. -/
namespace PrefixSharing
open Real Filter
noncomputable section

def targetOrderScale (L : ℕ → ℕ) := ∃ A : ℝ, 0 < A ∧
  ∀ᶠ k : ℕ in atTop, multiGap k (L k) ≤ A*((k:ℝ)/(log k)^2)
def enoughOrders (L : ℕ → ℕ) := ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ k : ℕ in atTop, δ*(log k)^2 ≤ log (L k)

theorem representation_threshold (bounds : MultiOrder) (L : ℕ → ℕ) (listSize : ∀ k, 0 < L k) :
    targetOrderScale L ↔ enoughOrders L := by
  obtain ⟨c,C,hc,hC,lowerUpper⟩ := bounds
  have grows : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · rintro ⟨A,hA,good⟩
    refine ⟨c/(2*A),by positivity,?_⟩
    filter_upwards [good,grows.eventually_ge_atTop (max 1 (2*A/c)),eventually_ge_atTop 1]
      with k hg high hk
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have high1 : (1:ℝ) ≤ log k := (le_max_left ..).trans high
    have large : 2*A/c ≤ log k := (le_max_right ..).trans high
    have dp : 0 < (log k)^2 := by positivity
    have lp : (0:ℝ) < 1 + log (L k) := by
      have hz : (1:ℝ) ≤ L k := by exact_mod_cast listSize k
      linarith [log_nonneg hz]
    have low := (lowerUpper k (L k) (by omega) (listSize k)).1
    have link : (c*k)/(1+log (L k)) ≤ (A*k)/(log k)^2 := by
      rw [mul_div_assoc,mul_div_assoc]
      exact ((mul_le_mul_of_nonneg_left (le_max_right ..) hc.le).trans low).trans hg
    have cross := (div_le_div_iff₀ lp dp).mp link
    have simple : c*(log k)^2 ≤ A*(1+log (L k)) := by
      apply (mul_le_mul_iff_left₀ kp).mp
      nlinarith only [cross]
    have big : 2*A ≤ c*(log k)^2 := by
      have := (div_le_iff₀ hc).mp large
      nlinarith [mul_nonneg hc.le (mul_nonneg (show 0 ≤ log k by linarith) (sub_nonneg.mpr high1))]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*A)).mpr
    nlinarith
  · rintro ⟨δ,hd,good⟩
    refine ⟨C*max 4 (1/δ),mul_pos hC ((by norm_num : (0:ℝ)<4).trans_le (le_max_left ..)),?_⟩
    filter_upwards [good,grows.eventually_ge_atTop 1,eventually_ge_atTop 1] with k hg high hk
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hl : (0:ℝ) < log k := by linarith
    have dp : 0 < (log k)^2 := sq_pos_of_pos hl
    have lp : (0:ℝ) < 1 + log (L k) := by nlinarith [mul_pos hd dp]
    have scalePos := div_pos kp dp
    have envelope : (log k)^2 ≤ 4*(k:ℝ) := by
      have s := Real.sqrt_pos.mpr kp
      have h := log_le_sub_one_of_pos s
      rw [log_sqrt kp.le] at h
      have h' : log k ≤ 2*sqrt (k:ℝ) := by linarith
      nlinarith [mul_self_le_mul_self hl.le h',sq_sqrt kp.le]
    have constant : 1 ≤ 4*((k:ℝ)/(log k)^2) := by
      rw [← mul_div_assoc]; exact (one_le_div dp).mpr envelope
    have moving : (k:ℝ)/(1+log (L k)) ≤ (1/δ)*((k:ℝ)/(log k)^2) := by
      rw [one_div,inv_mul_eq_div,div_div]
      exact div_le_div_of_nonneg_left kp.le (mul_pos dp hd) (by nlinarith)
    have comparison : max 1 ((k:ℝ)/(1+log (L k))) ≤ max 4 (1/δ)*((k:ℝ)/(log k)^2) :=
      max_le (constant.trans (mul_le_mul_of_nonneg_right (le_max_left ..) scalePos.le))
        (moving.trans (mul_le_mul_of_nonneg_right (le_max_right ..) scalePos.le))
    apply (lowerUpper k (L k) (by omega) (listSize k)).2.trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left comparison hC.le

end
end PrefixSharing
