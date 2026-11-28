import PrefixSharing.Orders
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Exponential

/-! Exponential clocks, fixed input. The next clock with rate λ wins with
density λ*exp(-Λ*t), where Λ is the total live rate. Memorylessness allows
the finite order law to discard the waiting times. No sampled label order
or assumption about its pair probabilities is supplied to the final theorem. -/
namespace PrefixSharing
open Finset MeasureTheory Real Set
noncomputable section

theorem exponential_first_density {r total : ℝ} (ht : 0 < total) :
    (∫ t in Ioi (0:ℝ), r * exp (-total*t)) = r / total := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
  simp [div_eq_mul_inv]

theorem exponential_residual (r s t : ℝ) :
    exp (-r*(t+s)) / exp (-r*t) = exp (-r*s) := by
  rw [mul_add, exp_add]
  field_simp

def Lottery.ofFinite {ι β : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (f : ι → β) : Lottery β where
  count := Fintype.card ι
  outcome i := f ((Fintype.equivFin ι).symm i)
  mass i := p ((Fintype.equivFin ι).symm i)
  nonneg _ := hp _
  total := ((Fintype.equivFin ι).symm.sum_comp p).trans h1

theorem Lottery.mean_ofFinite {ι β : Type*} [Fintype ι] {p : ι → ℝ} {hp h1}
    (f : ι → β) (g : β → ℝ) :
    (Lottery.ofFinite p hp h1 f).mean g = ∑ i, p i * g (f i) :=
  (Fintype.equivFin ι).symm.sum_comp (fun i => p i * g (f i))

def Lottery.map {α β : Type*} (law : Lottery α) (f : α → β) : Lottery β :=
  {count := law.count, outcome := f ∘ law.outcome, mass := law.mass,
   nonneg := law.nonneg, total := law.total}

def Lottery.mix {α β : Type*} (law : Lottery α) (f : α → Lottery β) : Lottery β :=
  Lottery.ofFinite (ι := (i : Fin law.count) × Fin (f (law.outcome i)).count)
    (fun ij => law.mass ij.1 * (f (law.outcome ij.1)).mass ij.2)
    (fun _ => mul_nonneg (law.nonneg _) ((f _).nonneg _))
    (by rw [Fintype.sum_sigma]; simp_rw [← mul_sum, Lottery.total, mul_one]; exact law.total)
    (fun ij => (f (law.outcome ij.1)).outcome ij.2)

theorem Lottery.mean_mix {α β : Type*} (law : Lottery α) (f : α → Lottery β) (g : β → ℝ) :
    (law.mix f).mean g = law.mean (fun x => (f x).mean g) := by
  unfold Lottery.mix
  rw [Lottery.mean_ofFinite, Fintype.sum_sigma]
  simp [Lottery.mean, mul_assoc, mul_sum]

def totalRate (r : ℕ → ℝ) (U : Request) := ∑ a : U, r a

theorem totalRate_pos {r : ℕ → ℝ} (hr : ∀ a, 0 < r a) {U : Request} (h : U.Nonempty) :
    0 < totalRate r U := by
  obtain ⟨a,ha⟩ := h
  exact sum_pos' (fun i _ => (hr i).le) ⟨⟨a,ha⟩,mem_univ _,hr a⟩

def nextClock (r : ℕ → ℝ) (hr : ∀ a, 0 < r a) (U : Request) (h : U.Nonempty) :
    Lottery U :=
  Lottery.ofFinite (fun a : U => r a / totalRate r U)
    (fun _ => (div_pos (hr _) (totalRate_pos hr h)).le)
    (by rw [← sum_div]; exact div_self (totalRate_pos hr h).ne') id

/-- The order of a full exponential race, eliminating the winner at each step. -/
def race (r : ℕ → ℝ) (hr : ∀ a, 0 < r a) : ℕ → Request → Lottery (List ℕ)
  | 0, _ => .pure []
  | n+1, U => if h : U.Nonempty then
      (nextClock r hr U h).mix fun x =>
        (race r hr n (U.erase x.val)).map (List.cons x.val)
    else .pure []

theorem race_pair {r : ℕ → ℝ} (hr : ∀ a, 0 < r a) (n : ℕ) (U : Request)
    (hn : U.card ≤ n) {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    (race r hr n U).mean (fun o => if b ∈ beforeList a o then 1 else 0) =
    r b / (r a + r b) := by
  induction n generalizing U with
  | zero =>
    have hp := card_pos.mpr (show U.Nonempty from ⟨a,ha⟩)
    omega
  | succ n ih =>
    let t := r b/(r a+r b)
    let A : U := ⟨a,ha⟩
    let B : U := ⟨b,hb⟩
    let p := fun (x : U) => r x / totalRate r U
    have hU : U.Nonempty := ⟨a,ha⟩
    have htot : ∑ x, p x = 1 := by
      dsimp [p]; rw [← sum_div]; exact div_self (totalRate_pos hr hU).ne'
    have hpair (x : U) :
        ((race r hr n (U.erase x.val)).map (List.cons x.val)).mean
          (fun o => if b ∈ beforeList a o then 1 else 0) =
        if x = A then 0 else if x = B then 1 else t := by
      change (race r hr n (U.erase x.val)).mean
        (fun o => if b ∈ beforeList a (x.val::o) then 1 else 0) = _
      by_cases e : x = A
      · subst x; simp [A,beforeList,Lottery.mean_const]
      · have hxa : x.val ≠ a := fun eq => e (Subtype.ext eq)
        by_cases e' : x = B
        · subst x; simp [B,hxa,beforeList,Lottery.mean_const,e]
        · have hxb : x.val ≠ b := fun eq => e' (Subtype.ext eq)
          simp only [beforeList, ite_eq_right hxa,List.mem_cons,Ne.symm hxb,false_or,
            ite_eq_right e, ite_eq_right e']
          apply ih
          · rw [card_erase_of_mem x.property]; omega
          · exact mem_erase.mpr ⟨hxa.symm,ha⟩
          · exact mem_erase.mpr ⟨hxb.symm,hb⟩
    rw [race, dite_eq_left hU, Lottery.mean_mix]
    unfold nextClock
    rw [Lottery.mean_ofFinite]
    change (∑ x : U, p x * _) = t
    calc
      _ = ∑ x : U, ((p x * t + (if x=B then p B*(1-t) else 0)) -
                     (if x=A then p A*t else 0)) := by
        apply sum_congr rfl
        intro x _
        rw [hpair]
        have hAB : A ≠ B := fun e => hab (congrArg Subtype.val e)
        by_cases hA : x = A <;> by_cases hB : x = B <;>
          simp_all; ring
      _ = t + p B*(1-t) - p A*t := by
        rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, htot]
        simp
      _ = t := by
        dsimp [p,t,A,B]
        have hz := (totalRate_pos hr hU).ne'
        have hs : r a+r b ≠ 0 := (add_pos (hr a) (hr b)).ne'
        field_simp
        ring

theorem exponential_clock_upper (w : ℕ → ℝ) (hw : ∀ a, 0 < w a)
    (I : Finset Request) (k : ℕ) (hk : ∀ X ∈ I, X.card ≤ k) :
    let U := I.biUnion id
    let law := race (fun a => (w a)^2) (fun a => sq_pos_of_pos (hw a)) U.card U
    law.mean (singleCost w I) ≤ ((k+1:ℝ)/2) * weightedOpt w I := by
  apply clock_upper_of_marginals _ _ hw I k hk
  intro a ha b hb hab
  exact race_pair _ _ _ le_rfl ha hb hab

end
end PrefixSharing
