import PrefixSharing.BitTime
import PrefixSharing.Orders
import PrefixSharing.WindowConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Typed targets, with the numbering of the English manuscript. A definition
of type Prop names a claim. The separate audit lists its available proofs. -/
namespace PrefixSharing
open Finset Filter Topology Real
noncomputable section
def diag (lo hi : ℝ) (p : Size) := lo*p.k ≤ p.batches ∧ (p.batches:ℝ) ≤ hi*p.k
def Q (k : ℕ) : ℝ := 1 + log k
def diagonalRate (k : ℕ) : ℝ := k/(Q k)^2
def J (k : ℕ) : ℕ := Nat.clog 2 (k+1)
def polyRate (k : ℕ) : ℝ := k * (log ((J k : ℝ)+2)/log 2)/(J k : ℝ)^2

/-- Theorem 3.1. An infimum over policies is taken before fixing a hard multiset. -/
def MainPersistent : Prop := ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : Size, p.valid → diag lo hi p →
    c * diagonalRate p.k ≤ ratio p .rolling .persistent true true ∧
    ratio p .rolling .persistent true true ≤ ratio p .rolling .persistent true false ∧
    ratio p .rolling .persistent true false ≤ ratio p .rolling .persistent false false ∧
    ratio p .rolling .persistent false false ≤ C * diagonalRate p.k

/-- Theorem 4.1. One polynomial and one deterministic machine serve all n,k,W. -/
def MainPolynomial : Prop := ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
  ∃ A : Policy, BitTime.Polynomial A ∧ ∃ C : ℝ, 0 < C ∧
    ∀ p : Size, p.valid → diag lo hi p →
      Legal p .rolling .persistent A ∧
      RatioAtMost p .rolling .persistent false (.pure A) (C * polyRate p.k)

def effective (p : Size) (cap : ℕ) : ℝ := min p.k (max 1 ((cap:ℝ)/p.n))
def capacityRate (p : Size) (cap : ℕ) : ℝ :=
  let S := effective p cap
  let q := log p.k
  if S ≤ q then p.k/S else p.k/(q*(1+log (S/q)))

/-- Theorem 5.1, two regimes; lower bound on distinct requests, upper on multisets. -/
def MainCapacity : Prop := ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
  ∃ (c C : ℝ) (k₀ : ℕ), 0 < c ∧ 0 < C ∧
  ∀ (p : Size) (cap : ℕ) (ev : Eviction) (rnd : Bool),
    p.valid → k₀ ≤ p.k → p.k ≤ cap → diag lo hi p →
    c * capacityRate p cap ≤ ratio p .rolling (.finite cap ev) rnd true ∧
      ratio p .rolling (.finite cap ev) rnd false ≤ C * capacityRate p cap

def diagonalSequence (p : ℕ → Size) (cap : ℕ → ℕ) :=
  (∀ i, (p i).valid ∧ (p i).k ≤ cap i) ∧
  Tendsto (fun i => (p i).k) atTop atTop ∧
  ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ᶠ i in atTop, diag lo hi (p i)

/-- Theorem 5.1(1), S → ∞ and S/log k → 0, for both eviction rules. -/
def CapacityQuarter : Prop := ∀ (p : ℕ → Size) (cap : ℕ → ℕ),
  diagonalSequence p cap → Tendsto (fun i => effective (p i) (cap i)) atTop atTop →
  Tendsto (fun i => effective (p i) (cap i) / log (p i).k) atTop (𝓝 0) →
  ∀ (ev : Eviction) (rnd distinct : Bool), Tendsto (fun i =>
    ratio (p i) .rolling (.finite (cap i) ev) rnd distinct * effective (p i) (cap i)/(p i).k)
    atTop (𝓝 (1/4))

def windowRatio (p : Size) (cap : ℕ) (win : Window) (ev : Eviction) (rnd : Bool) :=
  ratio p win (.finite cap ev) rnd false / p.batches

/-- Theorem 5.5, general overlap, positive and zero capacity ratios. -/
def Separation : Prop := ∀ (p : ℕ → Size) (cap : ℕ → ℕ) (a : ℝ),
  diagonalSequence p cap → Tendsto (fun i => (p i).w) atTop atTop →
  0 ≤ a → Tendsto (fun i => (cap i:ℝ)/((p i).k * (p i).w : ℝ)) atTop (𝓝 a) →
  ∀ rnd : Bool,
    (0 < a → Tendsto (fun i => windowRatio (p i) (cap i) .batch .controlled rnd)
        atTop (𝓝 (batchConstant a)) ∧
      (∀ ε > (0:ℝ), ∀ᶠ i in atTop,
        colorConstant a - ε ≤ windowRatio (p i) (cap i) .rolling .controlled rnd ∧
        windowRatio (p i) (cap i) .rolling .controlled rnd ≤ rollConstant a + ε) ∧
      rollConstant a < batchConstant a) ∧
    (a = 0 → ∀ ev : Eviction,
      Tendsto (fun i => windowRatio (p i) (cap i) .batch ev rnd) atTop (𝓝 1) ∧
      Tendsto (fun i => windowRatio (p i) (cap i) .rolling ev rnd) atTop (𝓝 (1/2)))

def isOrder (I : Finset Request) (o : List ℕ) :=
  o.Nodup ∧ o.toFinset = I.biUnion id

/-- Joint trie cost permits sharing between paths assigned to different orders. -/
def listCost (I : Finset Request) {L : ℕ} (orders : Fin L → List ℕ) (use : Request → Fin L) :=
  (I.biUnion (fun X => words (orders (use X)) X)).card

def bestList (I : Finset Request) (L : ℕ) :=
  sInf {z : ℕ | ∃ (orders : Fin L → List ℕ) (use : Request → Fin L),
    (∀ j, isOrder I (orders j)) ∧ z = listCost I orders use}

def multiGap (k L : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ I : Finset Request, I.Nonempty ∧ (∀ X ∈ I, X.card = k) ∧
    v = (bestList I L : ℝ)/opt I}

def bestWeighted (I : Finset Request) (w : ℕ → ℝ) : ℝ :=
  sInf {z | ∃ o, isOrder I o ∧ z = singleCost w I o}

def weightedGap (k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ (I : Finset Request) (w : ℕ → ℝ), (∀ a, 0 < w a) ∧
    (∀ X ∈ I, X.card ≤ k) ∧ 0 < weightedOpt w I ∧ v = bestWeighted I w / weightedOpt w I}

def singleMainTerm (k : ℕ) : ℝ := (k+1:ℝ)/2 - 1/(k:ℝ)

/-- Theorem 6.1, the sharp offline assertions. The online clock estimate
has its own proof declarations and its own expectation. -/
def SingleSharp : Prop :=
  (∀ k : ℕ, 2 ≤ k → singleMainTerm k ≤ multiGap k 1 ∧
    multiGap k 1 ≤ singleMainTerm k + (1/(k:ℝ))*(1/2+1/(k:ℝ))^k) ∧
  (∀ᶠ k : ℕ in atTop, singleMainTerm k ≤ multiGap k 1 ∧
    multiGap k 1 ≤ weightedGap k ∧
    weightedGap k ≤ singleMainTerm k + 2*exp (-(k:ℝ)/6)/k)

/-- Theorem 6.2, worst-case representational power of L global orders. -/
def MultiOrder : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k L : ℕ, 0 < k → 0 < L →
  c * max 1 ((k:ℝ)/(1+log L)) ≤ multiGap k L ∧
    multiGap k L ≤ C * max 1 ((k:ℝ)/(1+log L))

end
end PrefixSharing
