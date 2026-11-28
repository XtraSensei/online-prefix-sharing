import PrefixSharing.Statements
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Numbered refinements. These are typed statements of the paper. They are
separate from the checked proof declarations in the companion modules. -/
namespace PrefixSharing
open Finset Filter Topology Real MeasureTheory
noncomputable section

def PersistentConstants : Prop := ∀ (p : ℕ → Size), (∀ i, (p i).valid) →
  Tendsto (fun i => (p i).k) atTop atTop →
  (∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ᶠ i in atTop, diag lo hi (p i)) →
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    log 2/exp 1 - ε ≤ (log (p i).k)^2/(p i).k * ratio (p i) .rolling .persistent true true ∧
    (log (p i).k)^2/(p i).k * ratio (p i) .rolling .persistent false false ≤ log 2 + ε

def CapacityConstants : Prop := ∀ (p : ℕ → Size) (cap : ℕ → ℕ),
  diagonalSequence p cap →
  Tendsto (fun i => effective (p i) (cap i)/log (p i).k) atTop atTop →
  ∀ (ev : Eviction) (rnd : Bool) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop,
    let M := log (p i).k * log (effective (p i) (cap i)/log (p i).k)/(p i).k
    log 2/exp 1 - ε ≤ M*ratio (p i) .rolling (.finite (cap i) ev) rnd true ∧
    M*ratio (p i) .rolling (.finite (cap i) ev) rnd false ≤ log 2 + ε

def disjointRatio (p : Size) (cap : ℕ) (ev : Eviction) (rnd : Bool) :=
  sInf {c : ℝ | 0 ≤ c ∧ ∃ A : Lottery Policy, lawLegal p .rolling (.finite cap ev) A ∧
    (rnd = false → ∃ a, A = Lottery.pure a) ∧
    ∀ I : Input p, normalized p I → (support p I : Set Request).Pairwise Disjoint →
    A.mean (fun policy => shuffledCost p .rolling (.finite cap ev) policy I) ≤ c*offline p I}

/-- The positive-capacity subproblem and constant refinements of Theorem 5.5. -/
def WindowRefinements : Prop :=
  (∀ a : ℝ, 0 < a → ∃! y : ℝ, 0 < y ∧ exp y+y=1+1/a) ∧
  (∀ a y : ℝ, 0 < a → 0 < y → exp y+y=1+1/a →
    a < 1/y ∧ batchObj a (1/y) = batchConstant a) ∧
  Tendsto (fun a : ℝ => (rollConstant a-colorConstant a)*a^3) atTop (𝓝 (1/6)) ∧
  ∀ (p : ℕ → Size) (cap : ℕ → ℕ) (a : ℝ), diagonalSequence p cap →
    Tendsto (fun i => (p i).w) atTop atTop → 0 < a →
    Tendsto (fun i => (cap i:ℝ)/((p i).k*(p i).w:ℝ)) atTop (𝓝 a) →
    ∀ (ev : Eviction) (rnd : Bool),
    Tendsto (fun i => disjointRatio (p i) (cap i) ev rnd/(p i).batches) atTop (𝓝 (colorConstant a))

def MultiLeading : Prop := ∀ (k L : ℕ → ℕ), (∀ i, 0 < k i ∧ 0 < L i) →
  Tendsto (fun i => log (L i)) atTop atTop →
  Tendsto (fun i => log (L i)/(k i:ℝ)) atTop (𝓝 0) →
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∃ I : Finset Request,
    I.Nonempty ∧ (∀ X ∈ I, X.card = k i) ∧
    1/exp 1 - ε ≤ ((bestList I (L i):ℝ)/opt I) * log (L i)/k i

/-- Minimum joint cost for a realized list, with a free assignment per type. -/
def obliviousListCost (I : Finset Request) {L : ℕ} (o : Fin L → List ℕ) : ℕ :=
  sInf {v : ℕ | ∃ assign : Request → Fin L, v = listCost I o assign}

/-- One uniform seed for all finite inputs on the countable label universe.
The restrictions of every sampled total order must agree on nested alphabets.
This also covers the paper's independent mask bits on countably many labels. -/
def MultiOblivious : Prop := ∃ C : ℝ, 0 < C ∧ ∀ k L : ℕ, 0 < k → 0 < L →
  ∃ traceOrder : ℝ → Fin L → Request → List ℕ,
    (∀ ω j U, (traceOrder ω j U).Nodup ∧ (traceOrder ω j U).toFinset = U) ∧
    (∀ ω j U V, U ⊆ V → (traceOrder ω j V).filter (fun a => a ∈ U) = traceOrder ω j U) ∧
    ∀ I : Finset Request, (∀ X ∈ I, X.card = k) →
      let cost := fun ω => (obliviousListCost I (fun j => traceOrder ω j (I.biUnion id)):ℝ)
      let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
      Integrable cost μ ∧ (∫ ω, cost ω ∂μ) ≤ C*max 1 ((k:ℝ)/(1+log L))*opt I

end
end PrefixSharing
