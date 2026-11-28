import PrefixSharing.OrderedLayouts
import PrefixSharing.Baseline

/-! A window-one online rule for a public finite alphabet, with a seed
independent of the entire input. It examines just the request being served
and the preassigned clock order. Time order and multiplicities are arbitrary. -/
namespace PrefixSharing
open Finset
noncomputable section

def clockServe (o : List ℕ) (X : Request) : Node :=
  (o.filter (fun a => a ∈ X)).reverse

/-- Lists stored by the trie run leaf-to-root. -/
def clockStream (o : List ℕ) (s : List Request) := s.map (clockServe o)

theorem clock_stream_causal (o : List ℕ) (s : List Request) (i : ℕ) :
    (clockStream o s).take i = clockStream o (s.take i) := by simp [clockStream]

theorem clock_serve_legal {o : List ℕ} (hn : o.Nodup) (X : Request) (inside : X ⊆ o.toFinset) :
    (clockServe o X).Nodup ∧ (clockServe o X).toFinset = X := by
  constructor
  · simpa only [clockServe,List.nodup_reverse] using hn.filter (fun a => decide (a ∈ X))
  · ext a
    simp only [clockServe,List.mem_toFinset,List.mem_reverse,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun ha => ⟨List.mem_toFinset.mp (inside ha),ha⟩⟩

theorem clock_stream_paths (o : List ℕ) (s : List Request) :
    (clockStream o s).toFinset = orderedPaths o s.toFinset := by
  ext v
  simp [clockStream,clockServe,orderedPaths]

/-- The *same* law on window-one service rules works for every stream on U.
U is supplied before the stream; it may strictly contain all labels used.
For equal-length bit-encoded inputs one may take U = range (n*k). -/
theorem clock_online_expected (U : Request) (w : ℕ → ℝ) (hw : ∀ a, 0 < w a) :
    let law := race (fun a => (w a)^2) (fun a => sq_pos_of_pos (hw a)) U.card U
    ∀ (s : List Request) (k : ℕ), (∀ X ∈ s, X ⊆ U ∧ X.card ≤ k) →
      (∀ i, ∀ X ∈ s, (clockServe (law.outcome i) X).Nodup ∧
          (clockServe (law.outcome i) X).toFinset = X) ∧
      law.mean (fun o => price w (trie (clockStream o s).toFinset)) ≤
        ((k+1:ℝ)/2)*weightedOpt w s.toFinset := by
  intro law s k hs
  have supported (i : Fin law.count) := race_support (fun a => sq_pos_of_pos (hw a)) U.card U le_rfl i
  have inside : s.toFinset.biUnion id ⊆ U := by
    intro x h
    obtain ⟨X,hX,hx⟩ := mem_biUnion.mp h
    exact (hs X (List.mem_toFinset.mp hX)).1 hx
  constructor
  · intro i X hX
    exact clock_serve_legal (supported i).1 X ((supported i).2.symm ▸ (hs X hX).1)
  · have equal : law.mean (fun o => price w (trie (clockStream o s).toFinset)) =
          law.mean (singleCost w s.toFinset) := by
      apply sum_congr rfl; intro i _
      obtain ⟨hn,uses⟩ := supported i
      change law.mass i * price w (trie (clockStream (law.outcome i) s).toFinset) = _
      rw [clock_stream_paths,singleCost,single_nodes_are_trie _ _ hn (uses.symm ▸ inside)]
    apply equal.trans_le
    apply clock_upper_of_marginals law w hw s.toFinset k
      (fun X hx => (hs X (List.mem_toFinset.mp hx)).2)
    intro a ha b hb different
    exact race_pair _ _ _ le_rfl (inside ha) (inside hb) different

end
end PrefixSharing
