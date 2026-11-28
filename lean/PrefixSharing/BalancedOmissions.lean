import PrefixSharing.Omissions
import Mathlib.Data.Nat.Log

/-! Section 3.1. Build the specific balanced tree for an arbitrary number of
requests. Empty padding leaves cost no omitted labels and are discarded when
restricting its layouts to the real family. -/
namespace PrefixSharing
open Finset

theorem opt_monotone {I J : Finset (Finset ℕ)} (sub : I ⊆ J) : opt I ≤ opt J := by
  classical
  obtain ⟨P,V,price⟩ := optimal_layout J
  let P' := P.filter fun p => p.toFinset ∈ I
  have legal : Valid I P' := by
    constructor
    · intro p hp; exact V.1 _ (mem_filter.mp hp).1
    · ext X
      constructor
      · rintro h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hp).2
      · intro h
        obtain ⟨p,hp,he⟩ := mem_image.mp (V.2.symm ▸ sub h)
        exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,he ▸ h⟩,he⟩
  calc
    _ ≤ _ := opt_le_layout legal
    _ ≤ (trie P).card := card_le_card (biUnion_subset_biUnion_of_subset_left branch (filter_subset ..))
    _ = _ := price

namespace OmissionTree

def complete (D : ℕ → R) : ℕ → ℕ → OmissionTree
  | 0, start => .leaf (D start)
  | h+1, start => .fork (complete D h start) (complete D h (start+2^h))

theorem complete_height (D : ℕ → R) (h start : ℕ) : (complete D h start).height = h := by
  induction h generalizing start with
  | zero => rfl
  | succ h ih => simp [complete,height,ih]

theorem complete_holes (D : ℕ → R) (h start : ℕ) (E : R) :
    E ∈ (complete D h start).holes ↔ ∃ j < 2^h, E = D (start+j) := by
  induction h generalizing start with
  | zero => simp [complete,holes]
  | succ h ih =>
    rw [complete,holes,mem_union,ih,ih,pow_succ]
    constructor
    · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
      · exact ⟨j,by omega,rfl⟩
      · exact ⟨2^h+j,by omega,by rw [Nat.add_assoc]⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases low : j < 2^h
      · exact Or.inl ⟨j,low,rfl⟩
      · exact Or.inr ⟨j-2^h,by omega,by congr 1; omega⟩

theorem in_pool_iff_hole (t : OmissionTree) (x : ℕ) : x ∈ t.pool ↔ ∃ E ∈ t.holes, x ∈ E := by
  induction t with
  | leaf => simp [pool,holes]
  | fork l r il ir =>
    simp only [pool,holes,mem_union,il,ir]
    constructor
    · rintro (⟨E,hE,h⟩|⟨E,hE,h⟩)
      · exact ⟨E,Or.inl hE,h⟩
      · exact ⟨E,Or.inr hE,h⟩
    · rintro ⟨E,hE,h⟩
      exact hE.elim (fun p => Or.inl ⟨_,p,h⟩) (fun p => Or.inr ⟨_,p,h⟩)

theorem complete_pool (D : ℕ → R) (h start x : ℕ) :
    x ∈ (complete D h start).pool ↔ ∃ j < 2^h, x ∈ D (start+j) := by
  rw [in_pool_iff_hole]
  constructor
  · rintro ⟨E,hE,hx⟩
    obtain ⟨j,hj,rfl⟩ := (complete_holes ..).mp hE
    exact ⟨j,hj,hx⟩
  · rintro ⟨j,hj,hx⟩
    exact ⟨_,(complete_holes ..).mpr ⟨j,hj,rfl⟩,hx⟩

theorem complete_separated (D : ℕ → R) (disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (h start : ℕ) : (complete D h start).separated := by
  induction h generalizing start with
  | zero => trivial
  | succ h ih =>
    refine ⟨disjoint_left.mpr ?_, ih _,ih _⟩
    intro x hL hR
    obtain ⟨i,hi,hx⟩ := (complete_pool ..).mp hL
    obtain ⟨j,_,hx'⟩ := (complete_pool ..).mp hR
    exact disjoint_left.mp (disj _ _ (by omega)) hx hx'

theorem complete_mass (D : ℕ → R) (h start : ℕ) :
    (complete D h start).mass = ∑ j ∈ range (2^h), (D (start+j)).card := by
  induction h generalizing start with
  | zero => simp [complete,mass]
  | succ h ih =>
    rw [complete,mass,ih,ih,pow_succ,Nat.mul_two,sum_range_add]
    simp [Nat.add_assoc]

/-- The actual r-request group of the paper, with no assumption that r is
a power of two. The common prefix is paid once; each omission is charged
on at most ceil(log2 r) sibling branches. -/
theorem balanced_omission_group {r d : ℕ} (D : Fin r → R) (core : R)
    (each : ∀ i, (D i).card = d) (disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (free : Disjoint core (univ.biUnion D)) :
    opt (univ.image (fun i => core ∪ (univ.biUnion D \ D i))) ≤
      core.card + Nat.clog 2 r * (r*d) := by
  classical
  let H := Nat.clog 2 r
  let padded (j : ℕ) := if h : j < r then D ⟨j,h⟩ else ∅
  let t := complete padded H 0
  have fits : r ≤ 2^H := Nat.le_pow_clog (by decide) r
  have P : t.pool = univ.biUnion D := by
    ext x
    rw [complete_pool]
    constructor
    · rintro ⟨j,_,h⟩
      by_cases hj : j < r
      · exact mem_biUnion.mpr ⟨⟨j,hj⟩,mem_univ _,by simpa [padded,hj] using h⟩
      · simp [padded,hj] at h
    · intro h
      obtain ⟨i,_,hx⟩ := mem_biUnion.mp h
      exact ⟨i.val,i.isLt.trans_le fits,by simpa [padded,i.isLt] using hx⟩
  have sep : t.separated := by
    apply complete_separated
    intro i j ne
    by_cases hi : i < r <;> by_cases hj : j < r
    · simp only [padded,hi,hj,↓reduceDIte]
      apply disj; exact fun eq => ne (congrArg Fin.val eq)
    all_goals simp [padded,hi,hj]
  have total : t.mass = r*d := by
    rw [complete_mass]
    conv_lhs => rw [show 2^H = r+(2^H-r) by omega, sum_range_add]
    have first : (∑ j ∈ range r, (padded (0+j)).card) = ∑ _j ∈ range r, d := by
      apply sum_congr rfl; intro j hj; simp [padded,mem_range.mp hj,each]
    rw [first]
    simp [padded,Nat.not_lt.mpr (Nat.le_add_right ..)]
  have sub : univ.image (fun i => core ∪ (univ.biUnion D \ D i)) ⊆ t.targets core := by
    intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    apply mem_image.mpr
    exact ⟨D i,(complete_holes ..).mpr ⟨i.val,i.isLt.trans_le fits,by simp [padded,i.isLt]⟩,by rw [P]⟩
  have estimate := offline_omission_layout t sep core (P ▸ free)
  rw [total,complete_height] at estimate
  exact (opt_monotone sub).trans estimate

end OmissionTree
end PrefixSharing
