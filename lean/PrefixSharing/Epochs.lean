import PrefixSharing.Omissions
import PrefixSharing.Baseline
import Mathlib.Data.Finset.Max

/-! Section 3.1. Conditional avoidance of every old path, physically
distinct descendants within one epoch, and extraction of a fixed hard input. -/
namespace PrefixSharing
open Finset
noncomputable section

/-- Count all hidden d-subsets that avoid the new labels on at least one
previous prefix. All probabilities refer to the same uniform conditional urn. -/
theorem old_prefix_union (pool : Request) (safe : Finset Request) (d : ℕ)
    (hp : 0 < pool.card) (hd : d ≤ pool.card)
    (sub : ∀ S ∈ safe, S ⊆ pool) (fraction : ∀ S ∈ safe, 3*S.card ≤ 2*pool.card) :
    (((pool.powersetCard d).filter (fun D => ∃ S ∈ safe, D ⊆ S)).card:ℝ) /
        (pool.powersetCard d).card ≤ safe.card * (2/3:ℝ)^d := by
  classical
  have cover : (pool.powersetCard d).filter (fun D => ∃ S ∈ safe, D ⊆ S) ⊆
      safe.biUnion (fun S => S.powersetCard d) := by
    intro D hD
    obtain ⟨hpool,S,hS,inside⟩ := mem_filter.mp hD
    exact mem_biUnion.mpr ⟨S,hS,mem_powersetCard.mpr ⟨inside,(mem_powersetCard.mp hpool).2⟩⟩
  have H : (((pool.powersetCard d).filter (fun D => ∃ S ∈ safe, D ⊆ S)).card:ℝ) ≤
      ∑ S ∈ safe, ((S.powersetCard d).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  apply (div_le_div_of_nonneg_right H (Nat.cast_nonneg _)).trans
  have each := sum_le_sum (s := safe)
    (fun S hs => old_prefix_avoidance pool S d (sub S hs) hd hp (fraction S hs))
  rw [sum_const,nsmul_eq_mul] at each
  simpa only [div_eq_mul_inv,sum_mul] using each

/-- Selected groups have different previously absent depth-a prefixes. The
k-a+1 descendants per group are actual distinct newly created trie nodes. -/
theorem fresh_epoch_nodes {G : Type*} [DecidableEq G] (selected : Finset G)
    (path : G → Node) (old : Cache) (closed : closedCache old)
    {k a : ℕ} (aPos : 0 < a) (ak : a ≤ k)
    (lengths : ∀ g ∈ selected, (path g).length = k)
    (fresh : ∀ g ∈ selected, (path g).drop (k-a) ∉ old)
    (distinct : Set.InjOn (fun g => (path g).drop (k-a)) selected) :
    selected.card * (k-a+1) ≤ ((trie (selected.image path)) \ old).card := by
  classical
  let newNodes := (trie (selected.image path)) \ old
  let index := selected × Fin (k-a+1)
  let f (i : index) := (path i.1.val).drop i.2.val
  have physical (i : index) : f i ∈ newNodes := by
    have len := lengths i.1.val i.1.property
    have hj := i.2.isLt
    apply mem_sdiff.mpr
    constructor
    · exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ i.1.property,
        mem_branch_iff.mpr ⟨i.2.val,by omega,rfl⟩⟩
    · intro ho
      apply fresh i.1.val i.1.property
      apply closed _ ho
      apply mem_branch_iff.mpr
      refine ⟨k-a-i.2.val,?_,?_⟩
      · simp only [f,List.length_drop,len]; omega
      · simp only [f,List.drop_drop,Nat.add_sub_of_le (show i.2.val ≤ k-a by omega)]
  let assign (i : index) : newNodes := ⟨f i, physical i⟩
  have inject : Function.Injective assign := by
    intro i j eq
    have words : f i = f j := congrArg Subtype.val eq
    have h := congrArg List.length words
    simp only [f,List.length_drop,lengths _ i.1.property,lengths _ j.1.property] at h
    have hi := i.2.isLt
    have hj := j.2.isLt
    have ij : i.2.val = j.2.val := by omega
    have anc := congrArg (List.drop (k-a-i.2.val)) words
    simp only [f,← ij,List.drop_drop,Nat.add_sub_of_le (show i.2.val ≤ k-a by omega)] at anc
    exact Prod.ext (Subtype.ext (distinct i.1.property j.1.property anc)) (Fin.ext ij)
  simpa [index,newNodes] using Fintype.card_le_of_injective assign inject

theorem Lottery.max_dominates_mean {α : Type*} (law : Lottery α) (f : α → ℝ) :
    ∃ i, law.mean f ≤ f (law.outcome i) := by
  classical
  have hn : (univ : Finset (Fin law.count)).Nonempty := by
    by_contra! h
    have zero : (∑ i, law.mass i) = 0 := by rw [h]; simp
    linarith [law.total]
  obtain ⟨i,_,maximal⟩ := exists_max_image univ (fun j => f (law.outcome j)) hn
  refine ⟨i,?_⟩
  calc
    _ ≤ ∑ j, law.mass j * f (law.outcome i) := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (maximal j hj) (law.nonneg j)
    _ = f (law.outcome i) := by rw [← sum_mul,law.total,one_mul]

/-- Yao's averaging step. An index fixes the multiset before the internal
coins and the arrival permutation used in shuffledCost are drawn. -/
theorem fixed_hard_multiset (p : Size) (A : Lottery Policy) (inputs : Lottery (Input p))
    (legalInputs : ∀ i, normalized p (inputs.outcome i) ∧ Function.Injective (inputs.outcome i))
    {L D : ℝ} (lo : 0 ≤ L) (denom : 0 < D)
    (offlineBound : ∀ i, (offline p (inputs.outcome i):ℝ) ≤ D)
    (hard : L ≤ inputs.mean (fun I => A.mean (fun a => shuffledCost p .rolling .persistent a I))) :
    ∃ I : Input p, normalized p I ∧ Function.Injective I ∧
      (L/D)*(offline p I) ≤ A.mean (fun a => shuffledCost p .rolling .persistent a I) := by
  obtain ⟨i,h⟩ := inputs.max_dominates_mean (fun I => A.mean (fun a => shuffledCost p .rolling .persistent a I))
  refine ⟨inputs.outcome i,(legalInputs i).1,(legalInputs i).2,?_⟩
  calc
    _ ≤ (L/D)*D := mul_le_mul_of_nonneg_left (offlineBound i) (div_nonneg lo denom.le)
    _ = L := div_mul_cancel₀ _ denom.ne'
    _ ≤ _ := hard.trans h

end
end PrefixSharing
