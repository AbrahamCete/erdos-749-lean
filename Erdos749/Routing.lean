import Erdos749.Fibers

open Finset MeasureTheory Real
noncomputable section
namespace Erdos749

/-!
Re-index the difference energy by sums. On a matching pair of sums we can
reverse each pair independently, exactly as required by the kernel certificate.
-/

abbrev Pair := ℕ × ℕ
abbrev pairs (F : Finset ℕ) := F ×ˢ F

def gap (p : Pair) : ℤ := p.1 - (p.2 : ℤ)
def total (p : Pair) := p.1 + p.2
def shifted (p : Pair × ℕ) := total p.1 + p.2

def pt (a : ℕ) : ℝ := a + (1:ℝ)
def den (s : ℕ) : ℝ := s + (2:ℝ)

lemma pt_ge (a : ℕ) : 1 ≤ pt a := by unfold pt; simp
lemma den_pos (s : ℕ) : 0 < den s := by unfold den; positivity

lemma pt_total (p : Pair) : pt p.1 + pt p.2 = den (total p) := by
  unfold pt den total
  push_cast
  ring

private lemma average_ite (p q r s t : Prop) [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] [Decidable t] (x y u v : ℝ)
    (a : q ↔ p) (b : r ↔ p) (c : s ↔ p) (d : t ↔ p) :
    (if p then (x+y+u+v)/4 else 0) =
    ((if q then x else 0) + (if r then y else 0) +
      (if s then u else 0) + (if t then v else 0)) / 4 := by
  by_cases h : p <;> simp [a, b, c, d, h]

private lemma reorder {α} (s : Finset α) (r : α → α) (f : α → ℝ)
    (hr : ∀ a ∈ s, r a ∈ s) (hi : ∀ a, r (r a) = a) :
    (∑ a ∈ s, f a) = ∑ a ∈ s, f (r a) := by
  symm
  exact sum_bij' (fun a _ => r a) (fun a _ => r a) hr hr
    (fun a _ => hi a) (fun a _ => hi a) (fun a _ => rfl)

private def exchange (z : Pair × Pair) : Pair × Pair :=
  ((z.1.1,z.2.2), (z.2.1,z.1.2))

private def flipL (z : Pair × Pair) : Pair × Pair := (z.1.swap,z.2)
private def flipR (z : Pair × Pair) : Pair × Pair := (z.1,z.2.swap)

private lemma swap_mem {F : Finset ℕ} {p : Pair} (h : p ∈ pairs F) :
    p.swap ∈ pairs F := by
  exact mem_product.mpr (mem_product.mp h).symm

structure Pulse where
  wave : ℝ → ℝ → ℝ → ℝ
  pairMoment : ℝ → ℝ → ℝ → ℝ → ℝ
  wave_int : ∀ {x y u v : ℝ}, 0 < mid x y u v →
    Integrable (fun t => wave x y t * wave u v t) ray
  wave_integral : ∀ {x y u v : ℝ}, 0 < mid x y u v →
    (∫ t, wave x y t * wave u v t ∂ray) = pairMoment x y u v

namespace Pulse

variable (P : Pulse)

def amp (p : Pair) := P.wave (pt p.1) (pt p.2)
def coupling (p q : Pair) :=
  P.pairMoment (pt p.1) (pt p.2) (pt q.1) (pt q.2)
def edge (p q : Pair) :=
  average P.pairMoment (pt p.1) (pt q.2) (pt q.1) (pt p.2)

lemma amp_int (p q : Pair) :
    Integrable (fun t => amp P p t * amp P q t) ray := by
  apply P.wave_int
  unfold mid pt
  positivity

lemma amp_integral (p q : Pair) :
    (∫ t, amp P p t * amp P q t ∂ray) = coupling P p q := by
  apply P.wave_integral
  unfold mid pt
  positivity

lemma rearrange (F : Finset ℕ) (i j : ℕ) :
    (∑ p ∈ pairs F, ∑ q ∈ pairs F,
      if gap p + i = gap q + j then coupling P p q else 0) =
    ∑ p ∈ pairs F, ∑ q ∈ pairs F,
      if total p + i = total q + j then edge P p q else 0 := by
  let S := pairs F ×ˢ pairs F
  let k (z : Pair × Pair) := if gap z.1 + i = gap z.2 + j then coupling P z.1 z.2 else 0
  let f (z : Pair × Pair) := k (exchange z)
  have he : ∀ z ∈ S, exchange z ∈ S := by
    simp [S, exchange, pairs, and_comm, and_assoc, and_left_comm]
  have hl : ∀ z ∈ S, flipL z ∈ S := fun _ hz =>
    mem_product.mpr ⟨swap_mem (mem_product.mp hz).1, (mem_product.mp hz).2⟩
  have hr : ∀ z ∈ S, flipR z ∈ S := fun _ hz =>
    mem_product.mpr ⟨(mem_product.mp hz).1, swap_mem (mem_product.mp hz).2⟩
  have a : ∑ z ∈ S, k z = ∑ z ∈ S, f z := reorder S exchange k he (fun z => rfl)
  have b := reorder S flipL f hl (fun z => rfl)
  have c := reorder S flipR f hr (fun z => rfl)
  have d := reorder S flipR (fun z => f (flipL z)) hr (fun z => rfl)
  let g (z : Pair × Pair) :=
    if total z.1 + i = total z.2 + j then edge P z.1 z.2 else 0
  have ptwise (z : Pair × Pair) :
      g z = (f z + f (flipL z) + f (flipR z) + f (flipL (flipR z))) / 4 := by
    unfold g f k flipL flipR exchange edge average coupling
    dsimp only [Prod.swap, gap, total]
    apply average_ite <;> omega
  suffices hh : ∑ z ∈ S, k z = ∑ z ∈ S, g z by
    simpa only [S, sum_product, k, g] using hh
  simp_rw [ptwise, ← Finset.sum_div, sum_add_distrib]
  linarith only [a,b,c,d]

lemma unshifted (F : Finset ℕ) :
    collisions (pairs F) gap (coupling P) = collisions (pairs F) total (edge P) := by
  simpa only [collisions, Nat.cast_zero, add_zero] using rearrange P F 0 0

lemma shift_rearrange {α β} [DecidableEq β] (S : Finset α) (H : ℕ)
    (label : α × ℕ → β) (k : α → α → ℝ) :
    collisions (S ×ˢ range H) label (fun p q => k p.1 q.1) =
    ∑ i ∈ range H, ∑ j ∈ range H, ∑ p ∈ S, ∑ q ∈ S,
      if label (p,i) = label (q,j) then k p q else 0 := by
  unfold collisions
  rw [sum_product_right]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_product_right]
  exact sum_comm

lemma shifted_coupling (F : Finset ℕ) (H : ℕ) :
    collisions (pairs F ×ˢ range H) (slide gap) (fun p q => coupling P p.1 q.1) =
    collisions (pairs F ×ˢ range H) shifted (fun p q => edge P p.1 q.1) := by
  rw [shift_rearrange _ _ _ (coupling P), shift_rearrange _ _ _ (edge P)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => rearrange P F i j

def diagonal (F : Finset ℕ) (t : ℝ) :=
  ∑ a ∈ F, P.wave (pt a) (pt a) t

lemma mass_diag (F : Finset ℕ) (t : ℝ) :
    mass (pairs F) gap (fun p => amp P p t) 0 = diagonal P F t := by
  rw [mass, sum_filter, sum_product]
  refine sum_congr rfl fun a ha => ?_
  refine (sum_congr rfl (g := fun b => if a = b then P.wave (pt a) (pt b) t else 0)
    (fun b _ => ite_congr ?_ (fun _ => rfl) (fun _ => rfl))).trans ?_
  · simp [gap, sub_eq_zero]
  · rw [sum_ite_eq_of_mem _ _ _ ha]

lemma diagonal_int (F : Finset ℕ) :
    Integrable (fun t => diagonal P F t ^ 2) ray := by
  simp only [diagonal, sq, Finset.sum_mul, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => amp_int P (j,j) (i,i)

lemma integrate_collisions {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (v : α → Pair) :
    Integrable (fun t => collisions S f (fun p q => amp P (v p) t * amp P (v q) t)) ray ∧
    (∫ t, collisions S f (fun p q => amp P (v p) t * amp P (v q) t) ∂ray) =
      collisions S f (fun p q => coupling P (v p) (v q)) := by
  let k (x y : α) (t : ℝ) := if f x = f y then amp P (v x) t * amp P (v y) t else 0
  have hk (x y) : Integrable (k x y) ray := by
    by_cases h : f x = f y
    · simpa only [k, h, ite_true] using amp_int P (v x) (v y)
    · simp [k, h]
  have hi (x) : Integrable (fun t => ∑ y ∈ S, k x y t) ray :=
    integrable_finsetSum _ fun y _ => hk x y
  refine ⟨integrable_finsetSum _ fun x _ => hi x, ?_⟩
  change (∫ t, ∑ x ∈ S, ∑ y ∈ S, k x y t ∂ray) = _
  rw [integral_finsetSum _ (fun x _ => hi x)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hk x y)]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : f x = f y
  · simp only [k, h, ite_true, amp_integral]
  · simp [k, h]

def diagTerm (F : Finset ℕ) := ∫ t, diagonal P F t ^ 2 ∂ray

/-- Smoothing commutes with the exchange of two opposite corners. -/
theorem integrated_smoothing (F : Finset ℕ) {L H : ℕ} (hL : 1 ≤ L) (hH : H = L^2) :
    (1-1/(L:ℝ)) * (diagTerm P F +
      collisions (pairs F ×ˢ range H) shifted (fun p q => edge P p.1 q.1) / (H:ℝ)^2) ≤
    collisions (pairs F) total (edge P) := by
  obtain ⟨int₀, id₀⟩ := integrate_collisions P (pairs F) gap (fun p => p)
  obtain ⟨int₁, id₁⟩ := integrate_collisions P (pairs F ×ˢ range H) (slide gap) Prod.fst
  rw [← unshifted, ← shifted_coupling, ← id₁]
  change _ ≤ collisions _ _ (fun p q => coupling P p q)
  rw [← id₀, diagTerm, ← integral_div, ← integral_add (diagonal_int P F) (int₁.div_const _),
    ← integral_const_mul]
  refine integral_mono (((diagonal_int P F).add (int₁.div_const _)).const_mul _) int₀ ?_
  intro t
  simpa only [mass_diag, Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.ofNat_apply] using
    diagonal_smoothing (pairs F) gap (fun p => amp P p t) hL hH

end Pulse

def cubicPulse : Pulse := ⟨wave, pairMoment, wave_int, wave_integral⟩

abbrev edge := cubicPulse.edge

def diagonal (F : Finset ℕ) (t : ℝ) :=
  ∑ a ∈ F, wave (pt a) (pt a) t

theorem diagonal_int (F : Finset ℕ) : Integrable (fun t => diagonal F t ^ 2) ray :=
  cubicPulse.diagonal_int F

def diagTerm (F : Finset ℕ) := ∫ t, diagonal F t ^ 2 ∂ray

theorem integrated_smoothing (F : Finset ℕ) {L H : ℕ} (hL : 1 ≤ L) (hH : H = L^2) :
    (1-1/(L:ℝ)) * (diagTerm F +
      collisions (pairs F ×ˢ range H) shifted (fun p q => edge p.1 q.1) / (H:ℝ)^2) ≤
    collisions (pairs F) total edge :=
  cubicPulse.integrated_smoothing F hL hH

lemma exact_edge (p q : Pair) (h : total p = total q) :
    edge p q = 315 / den (total p) :=
  exact_moment (den_pos _) (pt_total p) (by rw [h]; exact pt_total q)

def shiftLoss (H : ℕ) := 30000 * (H:ℝ) * (H+1)^2

lemma shifted_edge {F : Finset ℕ} {H : ℕ} {p q : Pair × ℕ}
    (hp : p ∈ pairs F ×ˢ range H) (hq : q ∈ pairs F ×ˢ range H)
    (h : shifted p = shifted q) :
    315 / den (shifted p) - shiftLoss H / den (shifted p)^2 ≤ edge p.1 q.1 := by
  have P (w : Pair × ℕ) (hw : w ∈ pairs F ×ˢ range H) :
      den (total w.1) ≤ den (shifted w) ∧ den (shifted w) ≤ den (total w.1) + H := by
    have hl : (w.2 : ℝ) ≤ H := by exact_mod_cast (mem_range.mp (mem_product.mp hw).2).le
    unfold shifted den
    push_cast
    constructor <;> linarith
  apply shifted_moment (pt_ge _) (pt_ge _) (pt_ge _) (pt_ge _)
  · rw [pt_total]
    exact (P p hp).1
  · rw [pt_total, h]
    exact (P q hq).1
  · rw [pt_total]
    exact (P p hp).2
  · rw [pt_total, h]
    exact (P q hq).2

end Erdos749
