import Erdos749.SoundCondition

/-! All older partial widths of one block cost a constant per surviving
later word. The old shift must be held fixed across these widths. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

variable {p n M S t w l c : ℕ} [Fact p.Prime] {T : Finset ℕ}
  {B : Finset (ZMod p)} {τ : ZMod p}

/-- All members of the group have the same low word left to hit and
see a common old auxiliary translate. -/
structure Grouped (B : Finset (ZMod p)) (n t l w : ℕ) (T : Finset ℕ) : Prop where
  old : ∃ τ : ZMod p, ∀ y ∈ T, (y:ZMod p) - τ ∈ B
  target : ∀ y ∈ T, y < n*p*w ∧ y ≤ t ∧ (t-y) % n = l

lemma short_fibres (hp : Nat.Coprime n p) (hc : 0 < n)
    (ht : ∀ i ∈ T, i < n*p*w ∧ i ≤ t ∧ (t-i) % n = l)
    (he : ∀ i ∈ T, ∀ j ∈ T, (i:ZMod p) = (j:ZMod p)) : #T ≤ w := by
  let f (i : ℕ) := i/(n*p)
  rw [← card_range w]
  have hnp : 0 < n*p := Nat.mul_pos hc (Fact.out : p.Prime).pos
  refine card_le_card_of_injOn f ?_ ?_
  · intro i hi
    rw [mem_coe,mem_range]
    exact (Nat.div_lt_iff_lt_mul hnp).mpr (by rw [mul_comm]; exact (ht i hi).1)
  · intro i hi j hj hf
    have hu := cancel_sum (l:=n) (ht i hi).2.1 (ht j hj).2.1
      ((ht i hi).2.2.trans (ht j hj).2.2.symm)
    have hv := (ZMod.natCast_eq_natCast_iff ..).mp (he i hi j hj)
    have hw : i%(n*p) = j%(n*p) := (Nat.modEq_and_modEq_iff_modEq_mul hp).mp ⟨hu,hv⟩
    change i/(n*p) = j/(n*p) at hf
    calc
      _ = i%(n*p) + n*p*(i/(n*p)) := (Nat.mod_add_div i _).symm
      _ = j%(n*p) + n*p*(j/(n*p)) := by rw [hf,hw]
      _ = _ := Nat.mod_add_div j _

theorem Grouped.constant (G : Grouped B n t l w T) (hp : Nat.Coprime n p)
    (hc : 0 < n) (hb : Trellis.Bound B B c) (s : ZMod p) :
    loadAt B T t s ≤ c*w := by
  obtain ⟨τ,hτ⟩ := G.old
  let f (y : ℕ) := (y:ZMod p)-τ
  let V := {i ∈ T | ((t-i:ℕ) : ZMod p) - s ∈ B}
  have hf (i : ℕ) (hi : i ∈ V) : f i ∈ Trellis.meet B B ((t:ZMod p)-τ-s) := by
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    simp only [Trellis.meet,mem_filter]
    refine ⟨hτ i hi,?_⟩
    convert hb using 1
    unfold f
    rw [Nat.cast_sub (G.target i hi).2.1]
    abel
  have hh : #V * 1 ≤ #(Trellis.meet B B ((t:ZMod p)-τ-s)) * w := by
    refine slices f hf ?_
    intro U hu he
    rw [mul_one]
    exact short_fibres hp hc (fun i hi => G.target i (mem_filter.mp (hu hi)).1)
      (fun i hi j hj => sub_left_injective (he i hi j hj))
  rw [mul_one] at hh
  exact hh.trans (Nat.mul_le_mul_right w (hb _))

theorem grouped_rotations {K I : Type} [Fintype I] [Fintype K]
    (T : I → K → Finset ℕ) (t : I → ℕ) (l : K → ℕ)
    (hp : Nat.Coprime n p) (hn : 0 < n) (hb : Trellis.Bound B B c)
    (hc : 0 < c) (hw : 0 < w)
    (hT : ∀ i x, Grouped B n (t i) (l x) w (T i x))
    (θ : I → ℝ) (ht : ∀ i, 0 ≤ θ i) :
    ∃ s : K → ZMod p, ∀ i, θ i * needed B (T i) (t i) s ≤
      (Real.exp (θ i)-1) * tariff B (T i) + ↑(c*w) * Real.log (Fintype.card I) :=
  rotations B T t (Nat.mul_pos hc hw)
    (fun i x s => (hT i x).constant hp hn hb s) θ ht

end Erdos749.Sound
