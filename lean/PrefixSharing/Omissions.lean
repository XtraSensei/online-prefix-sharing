import PrefixSharing.Cuts
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3.1: the sibling-subtree construction and the old-prefix
hypergeometric calculation for the hidden-omission distribution. -/
namespace PrefixSharing
open Finset

inductive OmissionTree
  | leaf (omission : Finset ℕ)
  | fork (left right : OmissionTree)

namespace OmissionTree
abbrev R := Finset ℕ
def pool : OmissionTree → R
  | .leaf D => D
  | .fork l r => l.pool ∪ r.pool

def holes : OmissionTree → Finset R
  | .leaf D => {D}
  | .fork l r => l.holes ∪ r.holes

def mass : OmissionTree → ℕ
  | .leaf D => D.card
  | .fork l r => l.mass+r.mass

def height : OmissionTree → ℕ
  | .leaf _ => 0
  | .fork l r => max l.height r.height+1

def separated : OmissionTree → Prop
  | .leaf _ => True
  | .fork l r => Disjoint l.pool r.pool ∧ l.separated ∧ r.separated

theorem hole_subset {t : OmissionTree} {D : R} (h : D ∈ t.holes) : D ⊆ t.pool := by
  induction t with
  | leaf E => simpa [holes,pool] using (mem_singleton.mp h).le
  | fork l r il ir =>
    rcases mem_union.mp h with h | h
    · exact (il h).trans subset_union_left
    · exact (ir h).trans subset_union_right

theorem pool_card_le (t : OmissionTree) : t.pool.card ≤ t.mass := by
  induction t with
  | leaf => exact le_rfl
  | fork l r il ir => exact (card_union_le ..).trans (Nat.add_le_add il ir)

/-- Descend left by appending the right sibling's entire omission pool,
and vice versa. The prefix list is stored in reverse order. -/
def layouts (t : OmissionTree) (p : List ℕ) : Finset (List ℕ) := match t with
  | .leaf _ => {p}
  | .fork l r => l.layouts ((r.pool.sort (· ≤ ·))++p) ∪
                  r.layouts ((l.pool.sort (· ≤ ·))++p)

def targets (t : OmissionTree) (core : R) := t.holes.image (fun D => core ∪ (t.pool \ D))

private theorem fork_targets (l r : OmissionTree) (s : R) (hd : Disjoint l.pool r.pool) :
    (fork l r).targets s = l.targets (r.pool ∪ s) ∪ r.targets (l.pool ∪ s) := by
  have shift {A B D : R} (hs : D ⊆ A) (h : Disjoint A B) :
      s ∪ ((A ∪ B) \ D) = (B ∪ s) ∪ (A \ D) := by
    ext a
    simp only [mem_union,mem_sdiff]
    have hab : a ∈ A → a ∈ B → False := fun ha hb => (Finset.disjoint_left.mp h) ha hb
    have ha := @hs a
    tauto
  unfold targets
  rw [holes,pool, image_union]
  congr 1
  · apply image_congr; intro D hD
    exact shift (hole_subset hD) hd
  · apply image_congr; intro D hD
    rw [union_comm l.pool r.pool]
    exact shift (hole_subset hD) hd.symm

theorem valid_layouts (t : OmissionTree) (ht : t.separated) (p : List ℕ)
    (hn : p.Nodup) (hd : Disjoint p.toFinset t.pool) :
    Valid (t.targets p.toFinset) (t.layouts p) := by
  induction t generalizing p with
  | leaf D => simp [Valid,layouts,targets,holes,pool,hn]
  | fork l r il ir =>
    obtain ⟨hlr,hl,hr⟩ := ht
    have hdl : Disjoint p.toFinset l.pool := hd.mono_right subset_union_left
    have hdr : Disjoint p.toFinset r.pool := hd.mono_right subset_union_right
    have appendOK (A : R) (ha : Disjoint p.toFinset A) : (A.sort (· ≤ ·) ++ p).Nodup := by
      apply List.Nodup.append (sort_nodup ..) hn
      intro x hx hp
      exact disjoint_left.mp ha (List.mem_toFinset.mpr hp) (by simpa using hx)
    have vl := il hl (r.pool.sort (· ≤ ·) ++ p) (appendOK _ hdr)
      (by simpa using (disjoint_union_left.mpr ⟨hlr.symm,hdl⟩))
    have vr := ir hr (l.pool.sort (· ≤ ·) ++ p) (appendOK _ hdl)
      (by simpa using (disjoint_union_left.mpr ⟨hlr,hdr⟩))
    obtain ⟨vln,vle⟩ := vl
    obtain ⟨vrn,vre⟩ := vr
    constructor
    · intro q hq; exact (mem_union.mp hq).elim (vln q) (vrn q)
    · simp only [layouts,image_union,vle,vre,List.toFinset_append,Finset.sort_toFinset]
      exact (fork_targets l r _ hlr).symm

/-- Nodes created by one appended segment, excluding the starting prefix. -/
def segment (p : List ℕ) : List ℕ → Finset (List ℕ)
  | [] => ∅
  | a::s => insert (a::(s++p)) (segment p s)

theorem branch_append (p s : List ℕ) : branch (s++p) = segment p s ∪ branch p := by
  induction s with
  | nil => simp [segment]
  | cons a s ih => simp [branch,segment,ih]

theorem segment_card_le (p s : List ℕ) : (segment p s).card ≤ s.length := by
  induction s with
  | nil => simp [segment]
  | cons a s ih =>
    exact (card_insert_le ..).trans (Nat.add_le_add_right ih _)

def added (t : OmissionTree) (p : List ℕ) : Finset (List ℕ) := match t with
  | .leaf _ => ∅
  | .fork l r =>
    let L := l.pool.sort (· ≤ ·)
    let R' := r.pool.sort (· ≤ ·)
    (segment p R' ∪ segment p L) ∪ (l.added (R'++p) ∪ r.added (L++p))

theorem covers (t : OmissionTree) (p : List ℕ) :
    trie (t.layouts p) ⊆ t.added p ∪ branch p := by
  induction t generalizing p with
  | leaf D => simp [layouts,added,trie]
  | fork l r il ir =>
    simp only [layouts, trie_union, added]
    have h := il (r.pool.sort (· ≤ ·) ++ p)
    have g := ir (l.pool.sort (· ≤ ·) ++ p)
    rw [branch_append] at h g
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · have := h hx; simp_all only [mem_union]; tauto
    · have := g hx; simp_all only [mem_union]; tauto

theorem added_budget (t : OmissionTree) (p : List ℕ) : (t.added p).card ≤ t.height*t.mass := by
  induction t generalizing p with
  | leaf => simp [added,height]
  | fork l r il ir =>
    unfold added
    apply (card_union_le ..).trans
    have hs (A : R) : (segment p (A.sort (· ≤ ·))).card ≤ A.card := by
      simpa using segment_card_le p (A.sort (· ≤ ·))
    have hs' := (card_union_le ..).trans (Nat.add_le_add (hs r.pool) (hs l.pool))
    have hr' := (card_union_le ..).trans (Nat.add_le_add (il (r.pool.sort (· ≤ ·)++p))
      (ir (l.pool.sort (· ≤ ·)++p)))
    apply (Nat.add_le_add hs' hr').trans
    have hL := Nat.mul_le_mul_right l.mass (le_max_left l.height r.height)
    have hR := Nat.mul_le_mul_right r.mass (le_max_right l.height r.height)
    have pl := pool_card_le l
    have pr := pool_card_le r
    simp only [height,mass,Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega

/-- A physical, legal trie witness. If each of r leaves omits d labels,
mass = r*d and a balanced tree has height at most ceil(log2 r). -/
theorem offline_omission_layout (t : OmissionTree) (ht : t.separated) (core : R)
    (hd : Disjoint core t.pool) : opt (t.targets core) ≤ core.card+t.height*t.mass := by
  let p := core.sort (· ≤ ·)
  have hp : p.toFinset = core := by simp [p]
  have hv := valid_layouts t ht p (sort_nodup ..) (hp ▸ hd)
  rw [hp] at hv
  calc
    _ ≤ _ := opt_le_layout hv
    _ ≤ _ := card_le_card (covers t p)
    _ ≤ _ := card_union_le ..
    _ ≤ core.card+t.height*t.mass := by
      rw [card_branch]; have := added_budget t p
      have hlen : p.length = core.card := by simp [p]
      omega
end OmissionTree

/-- Without replacement, successive safe fractions never exceed the original
safe fraction a/p. The integer proof uses exactly the falling-factor product. -/
theorem choose_avoid_integer (a p d : ℕ) (hap : a ≤ p) (hd : d ≤ p) :
    a.choose d * p^d ≤ p.choose d * a^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hsmall : a < d+1
    · simp [Nat.choose_eq_zero_of_lt hsmall]
    · have hd' : d ≤ a := by omega
      have hp' : d ≤ p := by omega
      have hratio : (a-d)*p ≤ (p-d)*a := by
        have h₁ : a-d+d = a := Nat.sub_add_cancel hd'
        have h₂ : p-d+d = p := Nat.sub_add_cancel hp'
        nlinarith [Nat.mul_le_mul_right d hap, congrArg (· * p) h₁, congrArg (· * a) h₂]
      have hc := Nat.mul_le_mul (ih hp') hratio
      have hca := Nat.choose_succ_right_eq a d
      have hcp := Nat.choose_succ_right_eq p d
      apply Nat.le_of_mul_le_mul_left (c := d+1) _ (Nat.succ_pos d)
      calc
        (d+1)*(a.choose (d+1)*p^(d+1)) = (a.choose d * p^d)*((a-d)*p) := by
          rw [pow_succ]; nlinarith only [congrArg (·*(p^d*p)) hca]
        _ ≤ _ := hc
        _ = (d+1)*(p.choose (d+1)*a^(d+1)) := by
          rw [pow_succ]; nlinarith only [congrArg (·*(a^d*a)) hcp]

theorem old_prefix_avoidance (pool safe : Finset ℕ) (d : ℕ) (hs : safe ⊆ pool)
    (hd : d ≤ pool.card) (hp : 0 < pool.card) (bound : 3*safe.card ≤ 2*pool.card) :
    ((safe.powersetCard d).card:ℝ)/(pool.powersetCard d).card ≤ (2/3:ℝ)^d := by
  rw [card_powersetCard, card_powersetCard]
  have hchoose : (0:ℝ) < pool.card.choose d := by exact_mod_cast Nat.choose_pos hd
  have hpool : (0:ℝ) < pool.card := by exact_mod_cast hp
  calc
    _ ≤ ((safe.card:ℝ)/pool.card)^d := by
      rw [div_pow, div_le_div_iff₀ hchoose (pow_pos hpool d)]
      rw [mul_comm ((safe.card:ℝ)^d) ((pool.card.choose d):ℝ)]
      exact_mod_cast choose_avoid_integer safe.card pool.card d (card_le_card hs) hd
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_div_iff₀ hpool (by norm_num : (0:ℝ)<3)).mpr
      exact_mod_cast (by omega : safe.card*3 ≤ 2*pool.card)
end PrefixSharing
