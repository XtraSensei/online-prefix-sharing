import PrefixSharing.Protocol
import PrefixSharing.Cuts
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! Section 5.2. Charge a separate descending chain to every surviving
ancestor. Nodes are the literal suffixes of reverse-stored root paths. -/
namespace PrefixSharing
open Finset

def survivingAncestors (c : Cache) (h₀ h : ℕ) : Cache :=
  (c.filter (fun v => v.length = h)).image (List.drop (h-h₀))

/-- Lemma 5.3 (surviving prefixes). Counts all groups together, including
several depth-h descendants that have the same depth-h₀ ancestor. -/
theorem surviving_prefixes (c : Cache) (closed : closedCache c)
    {C h₀ h : ℕ} (hc : c.card ≤ C) (h₀pos : 0 < h₀) (hh : h₀ ≤ h) :
    (h-h₀+1) * (survivingAncestors c h₀ h).card ≤ C := by
  classical
  let S := survivingAncestors c h₀ h
  have ex (x : S) : ∃ v ∈ c, v.length = h ∧ v.drop (h-h₀) = x.val := by
    obtain ⟨v,hv,he⟩ := mem_image.mp x.property
    exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,he⟩
  choose v mem len ancestor using ex
  let f (i : S × Fin (h-h₀+1)) : c :=
    ⟨(v i.1).drop i.2.val, closed _ (mem i.1) (mem_branch_iff.mpr
      ⟨i.2.val, by have := i.2.isLt; rw [len]; omega, rfl⟩)⟩
  have finj : Function.Injective f := by
    intro i j he
    have words : (v i.1).drop i.2.val = (v j.1).drop j.2.val := congrArg Subtype.val he
    have lengths := congrArg List.length words
    simp only [List.length_drop,len] at lengths
    have hi := i.2.isLt
    have hj := j.2.isLt
    have ij : i.2.val = j.2.val := by omega
    have project := congrArg (List.drop (h-h₀-i.2.val)) words
    rw [← ij, List.drop_drop, List.drop_drop, Nat.add_sub_of_le (show i.2.val ≤ h-h₀ by omega),
      ancestor, ancestor] at project
    exact Prod.ext (Subtype.ext project) (Fin.ext ij)
  have size := Fintype.card_le_of_injective f finj
  simp only [Fintype.card_prod, Fintype.card_coe,Fintype.card_fin] at size
  exact (Nat.mul_comm .. ▸ size).trans hc

end PrefixSharing
