import PrefixSharing.Protocol
import PrefixSharing.Cuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Section 6.1. Global order lists run from the earliest clock to the latest.
The word at x in X is x preceded by the members of X met before x. As in the
trie module we store that literal word in reverse. -/
namespace PrefixSharing
open Finset
noncomputable section

def beforeList (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | b::bs => if b = a then [] else b :: beforeList a bs

def word (o : List ℕ) (X : Request) (a : ℕ) : Node :=
  a :: ((beforeList a o).filter (fun b => b ∈ X)).reverse

def words (o : List ℕ) (X : Request) := X.image (word o X)
def singleNodes (o : List ℕ) (I : Finset Request) := I.biUnion (words o)
def weight (w : ℕ → ℝ) (q : Node) := w (q.headD 0)
def price (w : ℕ → ℝ) (c : Cache) := ∑ q ∈ c, weight w q
def singleCost (w : ℕ → ℝ) (I : Finset Request) (o : List ℕ) :=
  price w (singleNodes o I)
def weightedOpt (w : ℕ → ℝ) (I : Finset Request) :=
  sInf {z : ℝ | ∃ P, Valid I P ∧ z = price w (trie P)}

theorem word_insert_earlier {o : List ℕ} {A : Request} {a b : ℕ}
    (hb : b ∉ beforeList a o) : word o (insert b A) a = word o A a := by
  unfold word
  congr 2
  apply List.filter_congr
  intro y hy
  have hn : y ≠ b := by rintro rfl; exact hb hy
  simp [hn]

/-- The sorted parent path is already present. The only possible new nodes
end in b itself or in an ancestor sorting after b. -/
def promoted (o : List ℕ) (b : ℕ) (A : Request) :=
  insert b (A.filter (fun a => b ∈ beforeList a o))

def edgeNodes (o : List ℕ) : Node → Cache
  | [] => ∅
  | b :: p => (promoted o b p.toFinset).image (word o (insert b p.toFinset))

theorem word_charge (o : List ℕ) (p : Node) :
    words o p.toFinset ⊆ (branch p).biUnion (edgeNodes o) := by
  induction p with
  | nil => simp [words,branch]
  | cons b p ih =>
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    by_cases hc : a ∈ promoted o b p.toFinset
    · refine mem_biUnion.mpr ⟨b::p,by simp [branch], ?_⟩
      simpa only [edgeNodes, List.toFinset_cons] using
        mem_image_of_mem (word o (insert b p.toFinset)) hc
    · have hab : a ≠ b := by rintro rfl; exact hc (mem_insert_self ..)
      have ha' : a ∈ p.toFinset := by simpa [hab] using ha
      have hbefore : b ∉ beforeList a o := fun h => hc
        (mem_insert_of_mem (mem_filter.mpr ⟨ha',h⟩))
      have ht := ih (mem_image_of_mem (word o p.toFinset) ha')
      obtain ⟨r,hr,hrq⟩ := mem_biUnion.mp ht
      simp only [List.toFinset_cons,word_insert_earlier hbefore]
      exact mem_biUnion.mpr ⟨r,mem_insert_of_mem hr,hrq⟩

theorem charge_all (o : List ℕ) {I : Finset Request} {P : Finset Node} (h : Valid I P) :
    singleNodes o I ⊆ (trie P).biUnion (edgeNodes o) := by
  intro q hq
  obtain ⟨X,hX,hq⟩ := mem_biUnion.mp hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (h.2.symm ▸ hX)
  obtain ⟨v,hv,hq⟩ := mem_biUnion.mp (word_charge o p hq)
  exact mem_biUnion.mpr ⟨v,mem_biUnion.mpr ⟨p,hp,hv⟩,hq⟩

theorem price_mono {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) {c d : Cache} (hs : c ⊆ d) :
    price w c ≤ price w d := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hw _)

theorem price_union_le {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (c d : Cache) :
    price w (c ∪ d) ≤ price w c + price w d := by
  have he : price w (c ∪ d) + price w (c ∩ d) = price w c + price w d := sum_union_inter
  have hn : 0 ≤ price w (c ∩ d) := sum_nonneg (fun _ _ => hw _)
  unfold price at *
  linarith

theorem price_biUnion_le {ι : Type*} [DecidableEq ι] {w : ℕ → ℝ}
    (hw : ∀ a, 0 ≤ w a) (s : Finset ι) (f : ι → Cache) :
    price w (s.biUnion f) ≤ ∑ i ∈ s, price w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [price]
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (price_union_le hw ..).trans (add_le_add le_rfl ih)

def edgeBill (w : ℕ → ℝ) (o : List ℕ) : Node → ℝ
  | [] => 0
  | b::p => w b + ∑ a ∈ p.toFinset, if b ∈ beforeList a o then w a else 0

theorem edge_price_le {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (o : List ℕ) (q : Node) :
    price w (edgeNodes o q) ≤ edgeBill w o q := by
  cases q with
  | nil => simp [edgeNodes,edgeBill,price]
  | cons b p =>
    rw [edgeNodes, price, sum_image]
    · simp only [weight,word,List.headD_cons,edgeBill]
      let t := p.toFinset.filter (fun a => b ∈ beforeList a o)
      have h : ∑ a ∈ insert b t, w a ≤ w b + ∑ a ∈ t, w a := by
        by_cases hb : b ∈ t
        · rw [insert_eq_of_mem hb]; linarith [hw b]
        · rw [sum_insert hb]
      simpa [promoted,t,sum_filter] using h
    · intro a _ b' _ h
      exact List.cons.inj h |>.1

theorem sorted_edge_bound {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (o : List ℕ)
    {I : Finset Request} {P : Finset Node} (hp : Valid I P) :
    singleCost w I o ≤ ∑ q ∈ trie P, edgeBill w o q := by
  calc
    _ ≤ _ := price_mono hw (charge_all o hp)
    _ ≤ _ := price_biUnion_le hw (trie P) (edgeNodes o)
    _ ≤ _ := sum_le_sum fun q _ => edge_price_le hw o q

/-- Clock comparison for two labels. This is the AM-GM step in Theorem 6.1. -/
theorem clock_pair_charge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (b^2/(a^2+b^2)) ≤ b/2 := by
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg hb.le (sq_nonneg (a-b))]

/-- The clock mass for each pair is all the edge proof uses from the order law. -/
def ClockMarginals (law : Lottery (List ℕ)) (w : ℕ → ℝ) (U : Request) :=
  ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
    law.mean (fun o => if b ∈ beforeList a o then 1 else 0) =
      (w b)^2/((w a)^2+(w b)^2)

theorem Lottery.mean_mono {β : Type*} (law : Lottery β) {f g : β → ℝ}
    (h : ∀ x, f x ≤ g x) : law.mean f ≤ law.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (law.nonneg i)

theorem Lottery.mean_const {β : Type*} (law : Lottery β) (c : ℝ) :
    law.mean (fun _ => c) = c := by simp [Lottery.mean, ← sum_mul, law.total]

theorem Lottery.mean_sum {ι β : Type*} (law : Lottery β) (s : Finset ι) (f : ι → β → ℝ) :
    law.mean (fun o => ∑ i ∈ s, f i o) = ∑ i ∈ s, law.mean (f i) := by
  unfold Lottery.mean
  simp_rw [mul_sum]
  rw [sum_comm]

theorem Lottery.mean_add {β : Type*} (law : Lottery β) (f g : β → ℝ) :
    law.mean (fun o => f o + g o) = law.mean f + law.mean g := by
  simp [Lottery.mean,mul_add,sum_add_distrib]

theorem Lottery.mean_mul_right {β : Type*} (law : Lottery β) (f : β → ℝ) (z : ℝ) :
    law.mean (fun o => f o * z) = law.mean f * z := by
  simp [Lottery.mean,← mul_assoc,sum_mul]

theorem clock_edge_mean {law : Lottery (List ℕ)} {w : ℕ → ℝ} {U : Request}
    (hw : ∀ a, 0 < w a) (hm : ClockMarginals law w U)
    (b : ℕ) (p : List ℕ) (hn : (b::p).Nodup) (hU : (b::p).toFinset ⊆ U) :
    law.mean (fun o => edgeBill w o (b::p)) ≤ (p.length+2:ℝ)/2*w b := by
  have hne := List.nodup_cons.mp hn
  simp only [edgeBill, Lottery.mean_add, Lottery.mean_const, Lottery.mean_sum]
  have hs : ∀ a ∈ p.toFinset, law.mean (fun o => if b ∈ beforeList a o then w a else 0) ≤ w b / 2 := by
    intro a ha
    have hab : a ≠ b := by rintro rfl; exact hne.1 (List.mem_toFinset.mp ha)
    have he : (fun o => if b ∈ beforeList a o then w a else 0) =
              (fun o => (if b ∈ beforeList a o then (1:ℝ) else 0)*w a) := by
      funext o; split <;> simp
    rw [he, Lottery.mean_mul_right, hm a (hU (by simp [List.mem_toFinset.mp ha]))
      b (hU (by simp)) hab, mul_comm]
    exact clock_pair_charge (hw a) (hw b)
  have h := sum_le_sum hs
  rw [sum_const, List.toFinset_card_of_nodup hne.2, nsmul_eq_mul] at h
  linarith

theorem branch_inherits {P : Finset Node} {v : Node} (hv : v ∈ trie P)
    {I : Finset Request} (hp : Valid I P) {k : ℕ} (hk : ∀ X ∈ I, X.card ≤ k) :
    v.Nodup ∧ v.length ≤ k ∧ v.toFinset ⊆ I.biUnion id := by
  obtain ⟨p,hp',hvp⟩ := mem_biUnion.mp hv
  obtain ⟨j,_,rfl⟩ := mem_branch_iff.mp hvp
  have hn := hp.1 p hp'
  have hx : p.toFinset ∈ I := hp.2 ▸ mem_image_of_mem _ hp'
  refine ⟨hn.drop, ?_, ?_⟩
  · have he := hk _ hx
    rw [List.toFinset_card_of_nodup hn] at he
    simp only [List.length_drop]; omega
  · intro x h
    exact mem_biUnion.mpr ⟨_,hx,List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp h))⟩

/-- Sum the auxiliary edge charges, then take the infimum over actual feasible
layouts. Uniformly resolving the exponential race is handled in ClockRace. -/
theorem clock_upper_of_marginals (law : Lottery (List ℕ)) (w : ℕ → ℝ)
    (hw : ∀ a, 0 < w a) (I : Finset Request) (k : ℕ) (hk : ∀ X ∈ I, X.card ≤ k)
    (hm : ClockMarginals law w (I.biUnion id)) :
    law.mean (singleCost w I) ≤ ((k+1:ℝ)/2)*weightedOpt w I := by
  have hf : (0:ℝ) < (k+1)/2 := by positivity
  rw [mul_comm, ← div_le_iff₀ hf]
  apply le_csInf
  · obtain ⟨P,hP⟩ := valid_witness I
    exact ⟨_,P,hP,rfl⟩
  · rintro z ⟨P,hP,rfl⟩
    apply (div_le_iff₀ hf).mpr
    calc
      _ ≤ _ := law.mean_mono fun o => sorted_edge_bound (fun a => (hw a).le) o hP
      _ = _ := law.mean_sum (trie P) (fun q o => edgeBill w o q)
      _ ≤ ∑ q ∈ trie P, ((k+1:ℝ)/2) * weight w q := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hn,hl,hU⟩ := branch_inherits hq hP hk
        cases q with
        | nil => simp [edgeBill, Lottery.mean_const, weight, (hw _).le, hf.le, mul_nonneg]
        | cons b p =>
          apply (clock_edge_mean hw hm b p hn hU).trans
          apply mul_le_mul_of_nonneg_right _ (hw b).le
          have ht : p.length+1 ≤ k := by simpa using hl
          have ht' : (p.length:ℝ)+1 ≤ k := by exact_mod_cast ht
          linarith
      _ = price w (trie P) * ((k+1:ℝ)/2) := by rw [← mul_sum, mul_comm]; rfl
end
end PrefixSharing
