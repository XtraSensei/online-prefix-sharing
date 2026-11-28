import PrefixSharing.ClockRace

/-! Identify the per-label words with the physical path obtained by sorting
a request, and verify every possible outcome of the exponential race. -/
namespace PrefixSharing
open Finset
noncomputable section

theorem Lottery.mix_all {α β : Type*} (law : Lottery α) (f : α → Lottery β)
    (P : β → Prop) (all : ∀ i j, P ((f (law.outcome i)).outcome j)) :
    ∀ ij, P ((law.mix f).outcome ij) := by
  intro ij
  exact all _ _

theorem race_support {r : ℕ → ℝ} (hr : ∀ a, 0 < r a) (n : ℕ) (U : Request)
    (enough : U.card ≤ n) : ∀ i,
    let o := (race r hr n U).outcome i
    o.Nodup ∧ o.toFinset = U := by
  induction n generalizing U with
  | zero =>
    have he := Finset.card_eq_zero.mp (show U.card = 0 by omega)
    subst U; simp [race,Lottery.pure]
  | succ n ih =>
    by_cases hn : U.Nonempty
    · rw [race,dite_eq_left hn]
      refine Lottery.mix_all (nextClock r hr U hn)
        (fun x => (race r hr n (U.erase x.val)).map (List.cons x.val))
        (fun o => o.Nodup ∧ o.toFinset = U) ?_
      intro i j
      let x := (nextClock r hr U hn).outcome i
      have hcard : (U.erase x.val).card ≤ n := by rw [card_erase_of_mem x.property]; omega
      obtain ⟨unique,uses⟩ := ih (U.erase x.val) hcard j
      change (x.val :: (race r hr n (U.erase x.val)).outcome j).Nodup ∧
        (x.val :: (race r hr n (U.erase x.val)).outcome j).toFinset = U
      constructor
      · apply List.nodup_cons.mpr
        refine ⟨?_,unique⟩
        intro h
        have he := List.mem_toFinset.mpr h
        simp [uses] at he
      · rw [List.toFinset_cons,uses,insert_erase x.property]
    · have he := not_nonempty_iff_eq_empty.mp hn
      subst U; simp [race,Lottery.pure]

private theorem before_append_mem {a : ℕ} (o t : List ℕ) (ha : a ∈ o) :
    beforeList a (o++t) = beforeList a o := by
  induction o with
  | nil => simp at ha
  | cons b o ih =>
    by_cases hb : b = a
    · simp [beforeList,hb]
    · simp [beforeList,hb,ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hb))]

private theorem before_append_self {a : ℕ} (o : List ℕ) (ha : a ∉ o) :
    beforeList a (o++[a]) = o := by
  induction o with
  | nil => simp [beforeList]
  | cons b o ih =>
    have hb : b ≠ a := by rintro rfl; exact ha (by simp)
    have ht : a ∉ o := fun h => ha (List.mem_cons_of_mem _ h)
    simp [beforeList,hb,ih ht]

private theorem sorted_nodes_aux (o : List ℕ) (X : Request) (hn : o.Nodup) :
    ((o.filter (fun a => a ∈ X)).toFinset.image (word o X)) =
    branch ((o.filter (fun a => a ∈ X)).reverse) := by
  induction o using List.reverseRecOn with
  | nil => simp [branch]
  | append_singleton p b ih =>
    have hn' : p.Nodup := (List.nodup_append.mp hn).1
    have hb : b ∉ p := by
      intro h; exact (List.nodup_append.mp hn).2.2 b h b (by simp) rfl
    have agree : (p.filter (fun a => a ∈ X)).toFinset.image (word (p++[b]) X) =
        (p.filter (fun a => a ∈ X)).toFinset.image (word p X) := by
      apply image_congr
      intro a ha
      have hg := (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
      simp only [word,before_append_mem p [b] hg]
    by_cases hx : b ∈ X
    · have smaller := agree.trans (ih hn')
      simp only [List.toFinset_filter] at smaller
      simpa [hx,branch,word,before_append_self p hb,List.filter_append] using
        congrArg (fun s : Cache => insert (b :: (p.filter (fun a => a ∈ X)).reverse) s) smaller
    · simpa only [List.filter_append,List.filter_cons,List.filter_nil,
        decide_eq_false_iff_not.mpr hx, Bool.false_eq_true, ↓reduceIte,List.append_nil,
        agree] using ih hn'

theorem words_are_sorted_branch (o : List ℕ) (X : Request) (hn : o.Nodup)
    (cover : X ⊆ o.toFinset) :
    words o X = branch ((o.filter (fun a => a ∈ X)).reverse) := by
  have he : (o.filter (fun a => a ∈ X)).toFinset = X := by
    ext a
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun ha => ⟨List.mem_toFinset.mp (cover ha),ha⟩⟩
  simpa only [he,words] using sorted_nodes_aux o X hn

def orderedPaths (o : List ℕ) (I : Finset Request) : Finset Node :=
  I.image fun X => (o.filter (fun a => a ∈ X)).reverse

theorem single_nodes_are_trie (o : List ℕ) (I : Finset Request) (hn : o.Nodup)
    (all : I.biUnion id ⊆ o.toFinset) : singleNodes o I = trie (orderedPaths o I) := by
  have he (X : Request) (hx : X ∈ I) := words_are_sorted_branch o X hn
    (fun _ ha => all (mem_biUnion.mpr ⟨X,hx,ha⟩))
  ext v
  simp only [singleNodes,trie,orderedPaths,mem_biUnion,mem_image]
  constructor
  · rintro ⟨X,hX,hv⟩; exact ⟨_,⟨X,hX,rfl⟩,he X hX ▸ hv⟩
  · rintro ⟨_,⟨X,hX,rfl⟩,hv⟩; exact ⟨X,hX,(he X hX).symm ▸ hv⟩

/-- The expectation is over legal global orders. Its integrand now counts
the cost of the actual sorted trie, including sharing across requests. -/
theorem sorted_clock_expected_cost (w : ℕ → ℝ) (hw : ∀ a, 0 < w a)
    (I : Finset Request) (k : ℕ) (hk : ∀ X ∈ I, X.card ≤ k) :
    let U := I.biUnion id
    let law := race (fun a => (w a)^2) (fun a => sq_pos_of_pos (hw a)) U.card U
    law.mean (fun o => price w (trie (orderedPaths o I))) ≤ ((k+1:ℝ)/2) * weightedOpt w I := by
  let U := I.biUnion id
  let law := race (fun a => (w a)^2) (fun a => sq_pos_of_pos (hw a)) U.card U
  have eq : law.mean (fun o => price w (trie (orderedPaths o I))) = law.mean (singleCost w I) := by
    unfold Lottery.mean
    apply sum_congr rfl; intro i _
    obtain ⟨hn,he⟩ := race_support (fun a => sq_pos_of_pos (hw a)) U.card U le_rfl i
    rw [singleCost,single_nodes_are_trie _ _ hn he.ge]
  exact eq.trans_le (exponential_clock_upper w hw I k hk)

end
end PrefixSharing
