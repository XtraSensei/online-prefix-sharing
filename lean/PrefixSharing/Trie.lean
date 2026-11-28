import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat

/-! Sections 2.1 and 2.3. A node is stored leaf-to-root, so deleting its head
moves up one edge. A label set is unordered; the list representing a node is ordered. -/
namespace PrefixSharing
open Finset

variable {α : Type*} [DecidableEq α]

def branch : List α → Finset (List α)
  | [] => ∅
  | x :: xs => insert (x :: xs) (branch xs)

def trie (paths : Finset (List α)) : Finset (List α) := paths.biUnion branch

def Valid (types : Finset (Finset α)) (paths : Finset (List α)) : Prop :=
  (∀ p ∈ paths, p.Nodup) ∧ paths.image List.toFinset = types

noncomputable def opt (types : Finset (Finset α)) : ℕ :=
  sInf {t | ∃ paths, Valid types paths ∧ (trie paths).card = t}

theorem empty_not_mem_branch (p : List α) : [] ∉ branch p := by
  induction p with
  | nil => simp [branch]
  | cons x p ih => simp [branch, ih]

theorem path_mem_branch {p : List α} (hp : p ≠ []) : p ∈ branch p := by
  cases p with
  | nil => contradiction
  | cons x xs => simp [branch]

theorem length_le_of_mem_branch {a p : List α} (h : a ∈ branch p) : a.length ≤ p.length := by
  induction p with
  | nil => simp [branch] at h
  | cons x p ih =>
    rcases mem_insert.mp h with rfl | h
    · exact le_rfl
    · exact le_trans (ih h) (by simp)

theorem card_branch (p : List α) : (branch p).card = p.length := by
  induction p with
  | nil => simp [branch]
  | cons x p ih =>
    have hn : x :: p ∉ branch p := by
      intro h
      have := length_le_of_mem_branch h
      simp at this
      omega
    simp [branch, hn, ih]

theorem trie_union (p q : Finset (List α)) :
    trie (p ∪ q) = trie p ∪ trie q := Finset.union_biUnion

theorem valid_witness [LinearOrder α] (types : Finset (Finset α)) :
    ∃ paths, Valid types paths := by
  classical
  refine ⟨types.image (fun s => s.sort (· ≤ ·)), ?_, ?_⟩
  · intro p hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    exact s.sort_nodup _
  · ext s
    simp

theorem optimal_layout [LinearOrder α] (types : Finset (Finset α)) :
    ∃ paths, Valid types paths ∧ (trie paths).card = opt types := by
  classical
  obtain ⟨p, hp⟩ := valid_witness types
  exact Nat.sInf_mem (s := {t | ∃ paths, Valid types paths ∧ (trie paths).card = t})
    ⟨_, p, hp, rfl⟩

theorem opt_le_layout {types : Finset (Finset α)} {paths} (h : Valid types paths) :
    opt types ≤ (trie paths).card :=
  Nat.sInf_le ⟨paths, h, rfl⟩

theorem types_le_opt [LinearOrder α] {types : Finset (Finset α)} {k : ℕ}
    (hk : 0 < k) (hlen : ∀ X ∈ types, X.card = k) : types.card ≤ opt types := by
  classical
  obtain ⟨paths, ⟨_, hs⟩, hc⟩ := optimal_layout types
  have hsub : paths ⊆ trie paths := by
    intro p hp
    refine mem_biUnion.mpr ⟨p, hp, path_mem_branch ?_⟩
    rintro rfl
    have h := hlen _ (hs ▸ mem_image.mpr ⟨[], hp, rfl⟩)
    simp at h
    omega
  calc
    types.card = (paths.image List.toFinset).card := by rw [hs]
    _ ≤ paths.card := card_image_le
    _ ≤ (trie paths).card := card_le_card hsub
    _ = opt types := hc

/-- Charge actual prefixes to the virtual tree once and the new suffix once per type. -/
theorem virtual_installation {ι : Type*} [DecidableEq ι] (seen : Finset ι)
    (layout : ι → List α) (menu : Finset (List α)) (suffix : ι → Finset (List α))
    (cover : ∀ x ∈ seen, branch (layout x) ⊆ menu ∪ suffix x) :
    (trie (seen.image layout)).card ≤ menu.card + ∑ x ∈ seen, (suffix x).card := by
  classical
  have hsub : trie (seen.image layout) ⊆ menu ∪ seen.biUnion suffix := by
    intro p hp
    obtain ⟨q, hq, hp⟩ := mem_biUnion.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    rcases mem_union.mp (cover x hx hp) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x, hx, h⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))

end PrefixSharing
