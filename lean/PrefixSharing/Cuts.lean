import PrefixSharing.Trie
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace PrefixSharing
open Finset
variable {α : Type*} [DecidableEq α]

theorem mem_branch_iff {q p : List α} :
    q ∈ branch p ↔ ∃ r < p.length, q = p.drop r := by
  induction p with
  | nil => simp [branch]
  | cons x xs ih =>
    constructor
    · intro h
      rcases mem_insert.mp h with h | h
      · exact ⟨0, by simp, by simpa using h⟩
      · obtain ⟨r, hr, hq⟩ := ih.mp h
        exact ⟨r+1, by simpa, by simpa using hq⟩
    · rintro ⟨r, hr, rfl⟩
      cases r with
      | zero => simp [branch]
      | succ r =>
        exact mem_insert_of_mem (ih.mpr ⟨r, by simpa using hr, rfl⟩)

/-- All prefixes at depth k-r when the leaves have length k. -/
def cut (paths : Finset (List α)) (r : ℕ) := paths.image (List.drop r)

theorem cut_antitone (paths : Finset (List α)) : Antitone (fun r => (cut paths r).card) := by
  intro i j hij
  have he : cut paths j = (cut paths i).image (List.drop (j-i)) := by
    simp [cut, image_image, List.drop_drop, Nat.add_sub_of_le hij, Function.comp_def]
  change (cut paths j).card ≤ _
  rw [he]
  exact card_image_le

theorem cut_card_le_types (paths : Finset (List α)) (r : ℕ) :
    (cut paths r).card ≤ paths.card := card_image_le

theorem sum_cut_card (paths : Finset (List α)) (k : ℕ)
    (hlen : ∀ p ∈ paths, p.length = k) :
    ∑ r ∈ range k, (cut paths r).card = (trie paths).card := by
  classical
  have eqnodes : (range k).biUnion (cut paths) = trie paths := by
    ext q
    constructor
    · intro h
      obtain ⟨r, hr, hq⟩ := mem_biUnion.mp h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact mem_biUnion.mpr ⟨p, hp, mem_branch_iff.mpr ⟨r, hlen p hp ▸ mem_range.mp hr, rfl⟩⟩
    · intro h
      obtain ⟨p, hp, hq⟩ := mem_biUnion.mp h
      obtain ⟨r, hr, rfl⟩ := mem_branch_iff.mp hq
      exact mem_biUnion.mpr ⟨r, mem_range.mpr ((hlen p hp) ▸ hr), mem_image_of_mem _ hp⟩
  rw [← eqnodes, card_biUnion]
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro q hiq hjq
  obtain ⟨p, hp, hi'⟩ := mem_image.mp hiq
  obtain ⟨s, hs, hj'⟩ := mem_image.mp hjq
  have he := congrArg List.length (hi'.trans hj'.symm)
  simp [hlen p hp, hlen s hs] at he
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  omega

/-- Charge the band [2^j,2^(j+1)) to the width at its far endpoint. -/
theorem dyadic_bands (f : ℕ → ℕ) (hf : Antitone f) (d : ℕ) :
    ∑ j ∈ range (d+1), 2^j * f (2^j) ≤ 2 * ∑ r ∈ range (2^d), f r := by
  induction d with
  | zero =>
    simp
    have := hf (show 0 ≤ 1 by decide)
    omega
  | succ d ih =>
    set t := 2^d
    have hb : t * f (t+t) ≤ ∑ j ∈ range t, f (t+j) := by
      calc
        _ = ∑ _j ∈ range t, f (t+t) := by simp
        _ ≤ _ := sum_le_sum fun j hj => hf (by have := mem_range.mp hj; omega)
    rw [sum_range_succ, pow_succ]
    change _ + t*2*f (t*2) ≤ 2 * ∑ r ∈ range (t*2), f r
    rw [Nat.mul_two, sum_range_add f t t]
    have hterm : (t+t)*f (t+t) = 2*(t*f (t+t)) := by ring
    rw [hterm]
    omega

/-- Lemma 2.3, including arbitrary subsets of the available dyadic scales. -/
theorem dyadic_cut_budget (paths : Finset (List α)) {k d : ℕ}
    (hlen : ∀ p ∈ paths, p.length = k) (hd : 2^d ≤ k)
    (scales : Finset ℕ) (hs : scales ⊆ range (d+1)) :
    ∑ j ∈ scales, 2^j * (cut paths (2^j)).card ≤ 2 * (trie paths).card := by
  calc
    _ ≤ ∑ j ∈ range (d+1), 2^j * (cut paths (2^j)).card := sum_le_sum_of_subset hs
    _ ≤ _ := dyadic_bands _ (cut_antitone paths) d
    _ ≤ 2 * ∑ r ∈ range k, (cut paths r).card :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono hd))
    _ = _ := by rw [sum_cut_card paths k hlen]

theorem single_cut_budget (paths : Finset (List α)) {k s : ℕ}
    (hlen : ∀ p ∈ paths, p.length = k) (hs : s ≤ k) :
    s * (cut paths s).card ≤ (trie paths).card := by
  calc
    _ = ∑ _r ∈ range s, (cut paths s).card := by simp
    _ ≤ ∑ r ∈ range s, (cut paths r).card := sum_le_sum fun _ hr =>
      cut_antitone paths (mem_range.mp hr).le
    _ ≤ ∑ r ∈ range k, (cut paths r).card := sum_le_sum_of_subset (range_mono hs)
    _ = _ := sum_cut_card paths k hlen

end PrefixSharing
