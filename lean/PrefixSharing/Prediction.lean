import PrefixSharing.Protocol
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PrefixSharing
open Finset Real
noncomputable section

/-- The fixed-checkpoint swap in Lemma 2.6. Swap two future numbered positions while leaving every
observable prefix untouched. Taking g to be a fiber indicator gives the
conditional version (and allows an arbitrary realized independent tape). -/
theorem checkpoint_swap {n : ℕ} {α β : Type*} (stream : Fin n → α)
    (i u : Fin n) (hiu : i ≤ u)
    (observe : ((j : Fin n) → j < i → α) → β) (g : β → α → ℝ) :
    uniformMean (fun (π : Equiv.Perm (Fin n)) =>
      g (observe fun j _ => stream (π j)) (stream (π u))) =
    uniformMean (fun (π : Equiv.Perm (Fin n)) =>
      g (observe fun j _ => stream (π j)) (stream (π i))) := by
  classical
  let swap := Equiv.swap i u
  let change : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun π => swap.trans π
      invFun := fun π => swap.trans π
      left_inv := by intro π; ext j; simp [swap]
      right_inv := by intro π; ext j; simp [swap] }
  let f := fun (π : Equiv.Perm (Fin n)) =>
    g (observe fun j _ => stream (π j)) (stream (π i))
  unfold uniformMean
  congr 1
  calc
    _ = ∑ π, f (change π) := by
      apply sum_congr rfl
      intro π _
      have he : (fun (j : Fin n) (_ : j < i) => stream ((change π) j)) =
          (fun j _ => stream (π j)) := by
        funext j hj
        change stream (π (Equiv.swap i u j)) = _
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hj) (ne_of_lt (lt_of_lt_of_le hj hiu))]
      dsimp only [f]
      rw [he]
      simp [change, swap]
    _ = _ := change.sum_comp f

/-- Lemma 2.8, the actual residual, a cap and the descending (residual,hit)
grid. A miss pays that increment; a hit tightens the cap to its own residual. -/
def bill (cap : ℕ) : List (ℕ × Bool) → ℕ
  | [] => cap
  | (t,hit)::rest => (if hit then 0 else cap-t) + bill t rest

def descending (cap : ℕ) : List (ℕ × Bool) → Prop
  | [] => True
  | (t,_)::rest => t ≤ cap ∧ descending t rest

theorem residual_telescoping (paid cap : ℕ) (levels : List (ℕ × Bool))
    (hcap : paid ≤ cap) (hgrid : descending cap levels)
    (hitBounds : ∀ t, (t,true) ∈ levels → paid ≤ t) :
    paid ≤ bill cap levels := by
  induction levels generalizing paid cap with
  | nil => exact hcap
  | cons p rest ih =>
    obtain ⟨t,hit⟩ := p
    have hrest : ∀ t', (t',true) ∈ rest → paid ≤ t' :=
      fun _ h => hitBounds _ (List.mem_cons_of_mem _ h)
    cases hit with
    | true => simpa [bill] using ih paid t (hitBounds t (by simp)) hgrid.2 hrest
    | false =>
      have h := ih (min paid t) t (min_le_right ..) hgrid.2
        (fun t' ht => (min_le_left ..).trans (hrest t' ht))
      simp only [bill, Bool.false_eq_true, ↓reduceIte]
      have := hgrid.1
      omega

variable {ι : Type*}
/-- KL divergence from the uniform comparator supported on S. -/
def potential (S : Finset ι) (w : ι → ℝ) : ℝ :=
  -(∑ i ∈ S, log (S.card * w i)) / S.card

theorem potential_nonneg (S : Finset ι) (hne : S.Nonempty) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hm : ∑ i ∈ S, w i ≤ 1) :
    0 ≤ potential S w := by
  have hb : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  have h := sum_le_sum (s := S) (fun i hi =>
    log_le_sub_one_of_pos (mul_pos hb (hw i hi)))
  rw [sum_sub_distrib, ← mul_sum] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  unfold potential
  exact div_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hm hb.le]) hb.le

theorem initial_potential (S : Finset ι) (hne : S.Nonempty) (M : ℝ) (hM : 0 < M) :
    potential S (fun _ => 1/(S.card*M)) = log M := by
  have hb : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr hne)
  have h : (S.card:ℝ)*(1/(S.card*M)) = M⁻¹ := by field_simp
  simp only [potential, h, log_inv, sum_const, nsmul_eq_mul]
  field_simp

variable [DecidableEq ι]

/-- The actual multiplicative-weights update, including normalization. -/
def boosted (C : Finset ι) (h Z : ℝ) (w : ι → ℝ) (i : ι) :=
  w i * (if i ∈ C then h else 1) / Z

theorem potential_update (S C : Finset ι) (hne : S.Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) {h Z : ℝ} (hh : 0 < h) (hz : 0 < Z) :
    potential S (boosted C h Z w) - potential S w =
    log Z - ((S ∩ C).card : ℝ) / S.card * log h := by
  classical
  have hb : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  have localLog (i : ι) (hi : i ∈ S) :
      log (S.card * boosted C h Z w i) =
      log (S.card * w i) + (if i ∈ C then log h else 0) - log Z := by
    have hbw := (mul_pos hb (hw i hi)).ne'
    by_cases hc : i ∈ C
    · simp only [boosted, ite_eq_left hc]
      rw [← mul_div_assoc, ← mul_assoc, log_div (mul_ne_zero hbw hh.ne') hz.ne',
        log_mul hbw hh.ne']
    · simp [boosted, hc, ← mul_div_assoc, log_div hbw hz.ne']
  unfold potential
  rw [sum_congr rfl localLog, sum_sub_distrib, sum_add_distrib]
  have hfilter : S.filter (fun i => i ∈ C) = S ∩ C := by ext; simp
  rw [← sum_filter, hfilter]
  simp only [sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem calibration_drop (S C : Finset ι) (hne : S.Nonempty) (hc : (S ∩ C).Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) {h y : ℝ}
    (hh : 1 < h) (hy : 0 ≤ y) (hard : (S.card:ℝ)*y < 1/h) :
    potential S (boosted C h (1+(h-1)*y) w) - potential S w ≤
      -(log h - 1)/S.card := by
  have hb : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  have hslot : (1:ℝ) ≤ (S ∩ C).card := by exact_mod_cast card_pos.mpr hc
  have hZ : 0 < 1+(h-1)*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) hy]
  rw [potential_update S C hne w hw (by linarith) hZ]
  have hc' := (lt_div_iff₀ (by linarith : 0<h)).mp hard
  have hlog := log_le_sub_one_of_pos hZ
  have hterm : (S.card:ℝ)*log (1+(h-1)*y) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hlog hb.le) (by nlinarith [mul_nonneg hb.le hy])
  have hhlog := log_pos hh
  apply (le_div_iff₀ hb).2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hslot hhlog.le]

/-- Telescope the post-activation KL decrements inside one budget. -/
theorem budget_update_count {D : ℕ → ℝ} {updates : ℕ} {b h M : ℝ}
    (hb : 0 < b) (hinit : D 0 = log M) (hend : 0 ≤ D updates)
    (drop : ∀ j < updates, D (j+1)-D j ≤ -(log h-1)/b) :
    updates * (log h-1) ≤ b*log M := by
  have step (j : ℕ) (hj : j ≤ updates) : D j ≤ D 0 - j*((log h-1)/b) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := drop j (by omega)
      rw [neg_div] at h2
      push_cast
      linarith
  have hu := step updates le_rfl
  rw [hinit] at hu
  have h : (updates:ℝ)*(log h-1)/b ≤ log M := by
    rw [mul_div_assoc]
    linarith
  have := (div_le_iff₀ hb).mp h
  linarith
end
end PrefixSharing
