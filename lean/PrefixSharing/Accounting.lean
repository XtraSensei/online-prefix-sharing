import PrefixSharing.Orders
import Mathlib.Tactic.Positivity

/-! Sections 3 and 4 average costs of cut menus; Section 6.2 and Appendix
B.3 charge exceptional paths individually with a fixed layout per type. -/
namespace PrefixSharing
open Finset
noncomputable section

/-- Average the dyadic cut bill. One denominator comes from the predictor;
the other is the number of eligible scales. Works on an arbitrary finite
subfamily, as required when the polynomial construction thins the grid. -/
theorem average_cut_bill {α : Type*} [DecidableEq α] (P : Finset (List α))
    {k d : ℕ} (lengths : ∀ p ∈ P, p.length = k) (depth : 2^d ≤ k)
    (scales : Finset ℕ) (sub : scales ⊆ range (d+1)) (nonempty : scales.Nonempty)
    (q : ℝ) (hq : 0 < q) :
    (∑ j ∈ scales, ((k:ℝ)/q) * ((2^j * (cut P (2^j)).card : ℕ):ℝ)) / scales.card
      ≤ 2 * k * (trie P).card / (q * scales.card) := by
  have hn : (0:ℝ) < scales.card := by exact_mod_cast card_pos.mpr nonempty
  have bound : (∑ j ∈ scales, ((2^j * (cut P (2^j)).card : ℕ):ℝ))
      ≤ 2*(trie P).card := by exact_mod_cast dyadic_cut_budget P lengths depth scales sub
  rw [← mul_sum]
  apply (div_le_div_iff₀ hn (mul_pos hq hn)).mpr
  have he : (k:ℝ)/q*q = k := div_mul_cancel₀ _ hq.ne'
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg k)) hn.le,
    congrArg (fun t : ℝ => t * (∑ j ∈ scales, ((2^j*(cut P (2^j)).card:ℕ):ℝ)) * scales.card) he]

def miss {β : Type*} (fail : β → Bool) (o : β) : ℝ := if fail o then 1 else 0

/-- Linearity on distinct types. No joint success event or independence of
the per-type failures is assumed. -/
theorem exception_bill {β : Type*} (law : Lottery β) (types : Finset Request)
    (fail : Request → β → Bool) (k ε : ℝ) (hk : 0 ≤ k)
    (onePath : ∀ X ∈ types, law.mean (miss (fail X)) ≤ ε) :
    law.mean (fun o => ∑ X ∈ types, miss (fail X) o * k) ≤ types.card * ε * k := by
  rw [Lottery.mean_sum]
  simp_rw [Lottery.mean_mul_right]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ hk
  simpa using sum_le_sum onePath

/-- The two exceptional suffix bills at the end of Theorem 6.2, with the
exponential tail constants exposed. Each type can pay either bill at most once. -/
theorem suffix_exception_bill {β : Type*} (law : Lottery β) (types : Finset Request)
    {k b : ℕ} (hk : 0 < k) (lengths : ∀ X ∈ types, X.card = k)
    (short long : Request → β → Bool) (C c : ℝ) (hC : 0 ≤ C)
    (hs : ∀ X ∈ types, law.mean (miss (short X)) ≤ Real.exp (-(k:ℝ)^2))
    (hl : ∀ X ∈ types, law.mean (miss (long X)) ≤ C*Real.exp (-c*b)) :
    law.mean (fun o => (∑ X ∈ types, miss (short X) o * k) +
      (∑ X ∈ types, miss (long X) o * k)) ≤
      (opt types:ℝ) * (Real.exp (-(k:ℝ)^2) + C*Real.exp (-c*b)) * k := by
  rw [Lottery.mean_add]
  apply (add_le_add (exception_bill law types short _ _ (Nat.cast_nonneg k) hs)
    (exception_bill law types long _ _ (Nat.cast_nonneg k) hl)).trans
  have hf : (0:ℝ) ≤ (Real.exp (-(k:ℝ)^2) + C*Real.exp (-c*b))*k := by positivity
  have hT : (types.card:ℝ) ≤ opt types := by exact_mod_cast types_le_opt hk lengths
  calc
    _ = (types.card:ℝ)*((Real.exp (-(k:ℝ)^2)+C*Real.exp (-c*b))*k) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hT hf

/-- Appendix B.3, conditional on training history and the test multiset.
Arbitrarily many copies reuse a frozen layout. The bill after normalization
by the actual optimum is at most k⁻⁴. -/
theorem iid_easy_bill {β : Type*} (law : Lottery β) (types : Finset Request)
    {k : ℕ} (hk : 0 < k) (lengths : ∀ X ∈ types, X.card = k)
    (fail : Request → β → Bool)
    (prob : ∀ X ∈ types, law.mean (miss (fail X)) ≤ 1/(k:ℝ)^5) :
    law.mean (fun o => ∑ X ∈ types, miss (fail X) o * k) ≤ opt types / (k:ℝ)^4 := by
  have hpos : (0:ℝ) < k := by exact_mod_cast hk
  apply (exception_bill law types fail _ _ hpos.le prob).trans
  have hm : (types.card:ℝ) ≤ opt types := by exact_mod_cast types_le_opt hk lengths
  calc
    _ = (types.card:ℝ) / (k:ℝ)^4 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hm (by positivity)

end
end PrefixSharing
