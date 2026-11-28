import PrefixSharing.Trie
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Operational, finite-horizon semantics of Sections 2, 3 and 5.
Copy numbers index the random permutation; a policy only receives the revealed
request sets, indexed by their observable arrival positions. -/
namespace PrefixSharing
noncomputable section
open Finset
abbrev Request := Finset ℕ
abbrev Node := List ℕ
abbrev Cache := Finset Node

structure Size where
  n : ℕ
  k : ℕ
  w : ℕ
deriving DecidableEq

def Size.valid (p : Size) := 0 < p.n ∧ 0 < p.k ∧ 0 < p.w
def Size.batches (p : Size) := (p.n + p.w - 1) / p.w
abbrev Input (p : Size) := Fin p.n → Request

def normalized (p : Size) (I : Input p) :=
  ∀ i, (I i).card = p.k ∧ ∀ x ∈ I i, x < p.n*p.k

def support (p : Size) (I : Input p) := univ.image I
def offline (p : Size) (I : Input p) := opt (support p I)

inductive Window | rolling | batch deriving DecidableEq
inductive Eviction | controlled | leafLRU deriving DecidableEq
inductive Memory | persistent | finite (slots : ℕ) (rule : Eviction) deriving DecidableEq

def visible (p : Size) (win : Window) (served : ℕ) : ℕ := min p.n <|
  match win with
  | .rolling => served + p.w
  | .batch => (served / p.w + 1) * p.w

structure Action where
  slot : ℕ                    -- position in the revealed arrival sequence
  order : List ℕ              -- root-to-leaf request layout
  keep : List Cache           -- controlled retention before successive accesses
deriving DecidableEq

structure View where
  size : Size
  revealed : List Request
  past : List Action          -- most recent action first
abbrev Policy := View → Action

def play (p : Size) (win : Window) (A : Policy) (stream : List Request) : ℕ → List Action
  | 0 => []
  | i+1 =>
    let past := play p win A stream i
    A ⟨p, stream.take (visible p win i), past⟩ :: past

def chronological (p : Size) (win : Window) (A : Policy) (stream : List Request) :=
  (play p win A stream p.n).reverse

def servedLegally (p : Size) (win : Window) (stream : List Request) (steps : List Action) :=
  steps.length = p.n ∧ (steps.map Action.slot).Nodup ∧
  ∀ i (hi : i < steps.length),
    let a := steps[i]
    a.slot < visible p win i ∧ a.order.Nodup ∧ a.order.toFinset = stream.getD a.slot ∅

/-- A stack of resident non-root nodes, most recently refreshed first. -/
abbrev Stack := List Node

def closedCache (c : Cache) := ∀ q ∈ c, branch q ⊆ c

/-- A path prefix x::p is accessed only after its parent p; the root is free. -/
def legalKeep (c old : Cache) (q : Node) (cap : ℕ) :=
  c ⊆ old ∧ closedCache c ∧ (branch q).erase q ⊆ c ∧ (insert q c).card ≤ cap

def walkControlled (cap : ℕ) (p : Node) (c : Cache) :
    List ℕ → List Cache → Option (Cache × ℕ)
  | [], [] => some (c, 0)
  | x :: xs, kept :: ks => by
    classical
    exact if legalKeep kept c (x::p) cap then do
      let (last, remaining) ← walkControlled cap (x::p) (insert (x::p) kept) xs ks
      pure (last, (if x::p ∈ kept then 0 else 1) + remaining)
    else none
  | _, _ => none

def controlledRun (cap : ℕ) : List Action → Cache → Option ℕ
  | [], _ => some 0
  | a::as, c => do
    let (c', price) ← walkControlled cap [] c a.order a.keep
    let rest ← controlledRun cap as c'
    pure (price + rest)

/-- Section 5.3 refreshes a path downwards then upwards. Ordinary page LRU
on this access sequence implements the forced leaf-LRU rule of the paper. -/
def down (p : Node) : List ℕ → List Node
  | [] => []
  | x::xs => (x::p) :: down (x::p) xs

def touch (cap : ℕ) (state : Stack × ℕ) (q : Node) : Stack × ℕ :=
  ((q :: state.1.erase q).take cap, state.2 + if q ∈ state.1 then 0 else 1)

def leafRun (cap : ℕ) (steps : List Action) : ℕ :=
  (steps.foldl (fun state a =>
    let visits := down [] a.order
    (visits ++ visits.reverse).foldl (touch cap) state) ([], 0)).2

def measuredCost (mem : Memory) (steps : List Action) : Option ℕ :=
  match mem with
  | .persistent => some (trie (steps.map (fun a => a.order.reverse)).toFinset).card
  | .finite c .controlled => controlledRun c steps ∅
  | .finite c .leafLRU => some (leafRun c steps)

def Legal (p : Size) (win : Window) (mem : Memory) (A : Policy) : Prop :=
  ∀ I : Input p, normalized p I →
    let stream := List.ofFn I
    let steps := chronological p win A stream
    servedLegally p win stream steps ∧ (measuredCost mem steps).isSome = true

def uniformMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

noncomputable def shuffledCost (p : Size) (win : Window) (mem : Memory)
    (A : Policy) (I : Input p) : ℝ :=
  uniformMean fun (π : Equiv.Perm (Fin p.n)) =>
    ((measuredCost mem (chronological p win A (List.ofFn (I ∘ π)))).getD 0 : ℕ)

/-- A finite probability law over complete deterministic strategies, drawn
independently of the permutation. Bounded alphabets and a finite horizon give
finitely many legal observable strategies after identifying equivalent actions. -/
structure Lottery (α : Type*) where
  count : ℕ
  outcome : Fin count → α
  mass : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

noncomputable def Lottery.mean {β : Type*} (law : Lottery β) (f : β → ℝ) : ℝ :=
  ∑ i, law.mass i * f (law.outcome i)

def Lottery.pure {β : Type*} (a : β) : Lottery β :=
  ⟨1, fun _ => a, fun _ => 1, by simp, by simp⟩

theorem Lottery.mean_pure {β : Type*} (a : β) (f : β → ℝ) :
    (Lottery.pure a).mean f = f a := by
  change (∑ _i : Fin 1, (1 : ℝ) * f a) = f a
  rw [Fin.sum_univ_one, one_mul]

def lawLegal (p : Size) (win : Window) (mem : Memory) (A : Lottery Policy) :=
  ∀ i, Legal p win mem (A.outcome i)

def RatioAtMost (p : Size) (win : Window) (mem : Memory) (distinct : Bool)
    (A : Lottery Policy) (c : ℝ) :=
  ∀ I : Input p, normalized p I → (distinct = true → Function.Injective I) →
    A.mean (fun a => shuffledCost p win mem a I) ≤ c * offline p I

noncomputable def ratio (p : Size) (win : Window) (mem : Memory)
    (randomized distinct : Bool) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∃ A : Lottery Policy, lawLegal p win mem A ∧
    (randomized = false → ∃ a, A = Lottery.pure a) ∧ RatioAtMost p win mem distinct A c}

end
end PrefixSharing
