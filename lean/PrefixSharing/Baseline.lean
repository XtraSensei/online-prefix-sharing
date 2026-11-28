import PrefixSharing.Orders


/-! Section 2.1 and the comparison of adversary classes in Theorem 3.1.
The canonical sorted layout gives an explicit legal policy for every input;
this witnesses nonemptiness of the sets defining the competitive ratios. -/
namespace PrefixSharing
open Finset
noncomputable section

private theorem getD_at {α : Type*} {l : List α} {n : ℕ} {d : α} (h : n < l.length) :
    l.getD n d = l[n] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

def fifoAction (stream : List Request) (i : ℕ) : Action :=
  ⟨i,(stream.getD i ∅).sort (· ≤ ·),[]⟩

def fifo (v : View) : Action := fifoAction v.revealed v.past.length

private theorem fifo_play (p : Size) (hp : p.valid) (stream : List Request)
    (len : stream.length = p.n) (j : ℕ) (hj : j ≤ p.n) :
    play p .rolling fifo stream j = ((List.range j).map (fifoAction stream)).reverse := by
  induction j with
  | zero => simp [play]
  | succ j ih =>
    rw [play,ih (by omega)]
    have vis : j < visible p .rolling j := by
      have := hp.2.2
      simp only [visible,lt_min_iff]; omega
    have idx : j < stream.length := by omega
    have takeIdx : j < (stream.take (visible p .rolling j)).length := by
      simpa [List.length_take,lt_min_iff] using And.intro vis idx
    have same : (stream.take (visible p .rolling j)).getD j (∅:Request) = stream.getD j ∅ := by
      rw [getD_at takeIdx,getD_at idx,List.getElem_take]
    simp only [List.getD_eq_getElem?_getD] at same
    simp [List.range_succ,fifo,fifoAction,same]

theorem fifo_trace (p : Size) (hp : p.valid) (stream : List Request) (h : stream.length = p.n) :
    chronological p .rolling fifo stream = (List.range p.n).map (fifoAction stream) := by
  simp [chronological,fifo_play p hp stream h]

theorem fifo_legal (p : Size) (hp : p.valid) : Legal p .rolling .persistent fifo := by
  intro I _
  dsimp only
  rw [fifo_trace p hp _ (by simp)]
  constructor
  · constructor
    · simp
    constructor
    · simpa [List.map_map,Function.comp_def,fifoAction] using List.nodup_range (n := p.n)
    · intro i hi
      have hl : i < p.n := by simpa using hi
      have hw := hp.2.2
      simp [fifoAction,visible,lt_min_iff,hl,hw]
  · simp [measuredCost]

theorem fifo_cost (p : Size) (hp : p.valid) (I : Input p) (valid : normalized p I) :
    shuffledCost p .rolling .persistent fifo I ≤ (p.k:ℝ) * offline p I := by
  let S := support p I
  have widths : ∀ X ∈ S, X.card = p.k := by
    intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    exact (valid i).1
  let f (X : Request) := (X.sort (· ≤ ·)).reverse
  have count : (trie (S.image f)).card ≤ p.k * S.card := by
    have unionEq : trie (S.image f) = S.biUnion (fun X => branch (f X)) := by
      ext q
      simp [trie]
    rw [unionEq]
    apply card_biUnion_le.trans
    simp [card_branch,f,Finset.sum_congr rfl widths,Nat.mul_comm]
  have each (π : Equiv.Perm (Fin p.n)) :
      ((measuredCost .persistent (chronological p .rolling fifo (List.ofFn (I ∘ π)))).getD 0 : ℕ)
      ≤ p.k * offline p I := by
    rw [fifo_trace p hp _ (by simp)]
    change (trie _).card ≤ _
    have sub : (((List.range p.n).map (fifoAction (List.ofFn (I ∘ π)))).map
        (fun a => a.order.reverse)).toFinset ⊆ S.image f := by
      intro u hu
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      have idx := List.mem_range.mp hj
      let t : Fin p.n := ⟨j,idx⟩
      refine mem_image.mpr ⟨I (π t), mem_image_of_mem I (mem_univ _), ?_⟩
      simp [fifoAction,f,t,idx]
    exact (card_le_card (biUnion_subset_biUnion_of_subset_left branch sub)).trans
      (count.trans (Nat.mul_le_mul_left _ (types_le_opt hp.2.1 widths)))
  have hn : (0:ℝ) < Fintype.card (Equiv.Perm (Fin p.n)) := by exact_mod_cast Fintype.card_pos
  unfold shuffledCost uniformMean
  apply (div_le_iff₀ hn).mpr
  have h := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin p.n)))) (fun π _ =>
    (show (((measuredCost .persistent (chronological p .rolling fifo (List.ofFn (I ∘ π)))).getD 0 : ℕ):ℝ)
      ≤ p.k * offline p I by exact_mod_cast each π))
  simpa [mul_comm (p.k * (offline p I:ℝ))] using h

private theorem fifo_bound (p : Size) (hp : p.valid) (rnd distinct : Bool) :
    (p.k:ℝ) ∈ {c : ℝ | 0 ≤ c ∧ ∃ A : Lottery Policy, lawLegal p .rolling .persistent A ∧
      (rnd = false → ∃ a, A = Lottery.pure a) ∧ RatioAtMost p .rolling .persistent distinct A c} := by
  refine ⟨Nat.cast_nonneg _,Lottery.pure fifo,fun _ => fifo_legal p hp,fun _ => ⟨_,rfl⟩,?_⟩
  intro I h _
  rw [Lottery.mean_pure]
  exact fifo_cost p hp I h

theorem persistent_ratio_comparisons (p : Size) (hp : p.valid) :
    ratio p .rolling .persistent true true ≤ ratio p .rolling .persistent true false ∧
    ratio p .rolling .persistent true false ≤ ratio p .rolling .persistent false false ∧
    ratio p .rolling .persistent false false ≤ p.k := by
  let feasible (rnd dst : Bool) := {c : ℝ | 0 ≤ c ∧ ∃ A : Lottery Policy,
    lawLegal p .rolling .persistent A ∧ (rnd = false → ∃ a, A = Lottery.pure a) ∧
    RatioAtMost p .rolling .persistent dst A c}
  have nonempty (r d : Bool) : (feasible r d).Nonempty := ⟨_,fifo_bound p hp r d⟩
  have below (r d : Bool) : BddBelow (feasible r d) := ⟨0,fun _ h => h.1⟩
  change sInf (feasible true true) ≤ sInf (feasible true false) ∧
    sInf (feasible true false) ≤ sInf (feasible false false) ∧ sInf (feasible false false) ≤ p.k
  constructor
  · apply csInf_le_csInf (below ..) (nonempty ..)
    rintro c ⟨hc,A,l,ra,h⟩
    exact ⟨hc,A,l,ra,fun I good _ => h I good (by simp)⟩
  constructor
  · apply csInf_le_csInf (below ..) (nonempty ..)
    rintro c ⟨hc,A,l,_,h⟩
    exact ⟨hc,A,l,by simp,h⟩
  · exact csInf_le (below ..) (fifo_bound p hp false false)

end
end PrefixSharing
