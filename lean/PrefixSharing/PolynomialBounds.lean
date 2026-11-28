import PrefixSharing.Accounting
import PrefixSharing.Omissions
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The two costs in the outer partition of Section 4.2, and the count of
promoted cells. Copies are drawn without replacement; cells partition the
distinct types. -/
namespace PrefixSharing
open Finset Real
noncomputable section

/-- The exact telescope for the nested balls, followed by arithmetic-geometric
mean. The final bound is the paper's log(m)/L outer-partition loss. -/
theorem nested_ball_average (z : ℕ → ℝ) {m : ℝ} {L : ℕ}
    (hL : 0 < L) (positive : ∀ j ≤ L, 0 < z j) (start : 1 ≤ z 0) (last : z L ≤ m) :
    1-log m/L ≤ (∑ j ∈ Finset.range L, z j / z (j+1))/(L:ℝ) := by
  have lpos : (0:ℝ) < L := by exact_mod_cast hL
  have hm : 0 < m := (positive L le_rfl).trans_le last
  have telescope (d : ℕ) (hd : d ≤ L) :
      (∏ j ∈ Finset.range d, z j / z (j+1)) = z 0 / z d := by
    induction d with
    | zero => simp [(positive 0 (Nat.zero_le L)).ne']
    | succ d ih =>
      rw [prod_range_succ,ih (by omega)]
      field_simp [(positive d (by omega)).ne', (positive (d+1) hd).ne']
  have geom := Real.geom_mean_le_arith_mean (Finset.range L) (fun _ => (1:ℝ))
    (fun j => z j / z (j+1)) (by simp) (by simpa using lpos)
    (fun j hj => div_nonneg (positive j (le_of_lt (mem_range.mp hj))).le
      (positive _ (mem_range.mp hj)).le)
  simp only [rpow_one,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,telescope L le_rfl] at geom
  have ratioPos : 0 < z 0/z L := div_pos (positive 0 (Nat.zero_le _)) (positive L le_rfl)
  have logs : -log m ≤ log (z 0/z L) := by
    rw [log_div (positive 0 (Nat.zero_le _)).ne' (positive L le_rfl).ne']
    linarith [log_nonneg start,log_le_log (positive L le_rfl) last]
  have hdiv : -log m/(L:ℝ) ≤ log (z 0/z L)/(L:ℝ) := div_le_div_of_nonneg_right logs lpos.le
  calc
    _ ≤ 1+log (z 0/z L)/(L:ℝ) := by rw [neg_div] at hdiv; linarith
    _ ≤ (z 0/z L)^((L:ℝ)⁻¹) := by
      rw [rpow_def_of_pos ratioPos,← div_eq_mul_inv]
      linarith [Real.add_one_le_exp (log (z 0/z L)/(L:ℝ))]
    _ ≤ _ := geom

/-- Missing all v copies in a size-a uniform subset of n positions. The
left-hand side is the actual hypergeometric fraction times v. -/
theorem warmup_class_bill (n v a : ℕ) (nv : v ≤ n) (an : a ≤ n) (apos : 0 < a) :
    (v:ℝ)*((n-v).choose a)/(n.choose a) ≤ n/(exp 1*a) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ap : (0:ℝ) < a := by exact_mod_cast apos
  have cp : (0:ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have hyper : (((n-v).choose a:ℝ)/(n.choose a)) ≤ (((n-v:ℕ):ℝ)/n)^a := by
    rw [div_pow, div_le_div_iff₀ cp (pow_pos np a)]
    rw [mul_comm (((n-v:ℕ):ℝ)^a) ((n.choose a):ℝ)]
    exact_mod_cast choose_avoid_integer (n-v) n a (Nat.sub_le ..) an
  have frac : ((n-v:ℕ):ℝ)/n ≤ exp (-(v:ℝ)/n) := by
    rw [Nat.cast_sub nv,sub_div,div_self np.ne']
    rw [neg_div]
    linarith [Real.add_one_le_exp (-((v:ℝ)/n))]
  have tail := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ((n-v:ℕ):ℝ)/n) frac a
  rw [← Real.exp_nat_mul] at tail
  have factor := Real.mul_exp_neg_le_exp_neg_one ((a:ℝ)*v/n)
  calc
    _ = (v:ℝ)*(((n-v).choose a:ℝ)/(n.choose a)) := by ring
    _ ≤ (v:ℝ) * exp ((a:ℝ)*(-(v:ℝ)/n)) :=
      mul_le_mul_of_nonneg_left (hyper.trans tail) (Nat.cast_nonneg v)
    _ ≤ n/(exp 1*a) := by
      rw [show (a:ℝ)*(-(v:ℝ)/n) = -((a:ℝ)*v/n) by ring]
      have hf := mul_le_mul_of_nonneg_right factor (div_pos np ap).le
      calc
        _ = ((a:ℝ)*v/n * exp (-(a*v/n))) * (n/a) := by field_simp
        _ ≤ exp (-1)*(n/a) := hf
        _ = _ := by rw [Real.exp_neg]; ring

/-- Promote a cell only after it owns at least K distinct types. The witness
sets of promoted cells are pairwise disjoint. Windows may revisit a cell. -/
theorem promoted_cell_budget {ι : Type*} [DecidableEq ι] (cells : Finset ι)
    (members : ι → Finset Request) (types : Finset Request) (K k B : ℕ)
    (big : ∀ i ∈ cells, K ≤ (members i).card)
    (apart : (cells : Set ι).PairwiseDisjoint members)
    (inside : ∀ i ∈ cells, members i ⊆ types) :
    K*cells.card ≤ types.card ∧ K*(cells.card*B*k) ≤ types.card*B*k := by
  have H : K*cells.card ≤ types.card := by
    calc
      _ = ∑ _i ∈ cells, K := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ cells, (members i).card := sum_le_sum big
      _ = (cells.biUnion members).card := (card_biUnion apart).symm
      _ ≤ _ := card_le_card (biUnion_subset_iff_forall_subset.mpr inside)
  exact ⟨H,by simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right k (Nat.mul_le_mul_right B H)⟩

end
end PrefixSharing
