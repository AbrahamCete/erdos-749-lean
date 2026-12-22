import Erdos749.ReefLatch

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Polynomial

variable {p₀ : Pattern d n} {q : Pace} {P Q : ℤ[X]}

def pole (g : Pattern d n) (i : Fin n) :=
  ∏ j ∈ univ.erase i, g.part j

lemma pole_top (g : Pattern d n) (i : Fin n) :
    g.part i * pole g i = X^d-1 := by
  rw [pole,mul_prod_erase _ _ (mem_univ i),g.all]

lemma pole_factor {i j : Fin n} (g : Pattern d n) (h : j ≠ i) : g.part j ∣ pole g i :=
  dvd_prod_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩)

lemma pole_latch (g : Pattern d n) (i : Fin n) : Latch (g.part i) (pole g i) d :=
  latch_top g.pos (pole_top g i)

structure Ports (g : Pattern d n) where
  mask : Finset (Fin n)
  mult : Fin n → ℤ[X]
  open_port : ∀ i ∈ mask, ∃ k : ℕ, 0 < k ∧ Latch (g.part i) (mult i * pole g i) k

def PortWord (v : Ports p₀) (q : Pace) (f : Fin n → S) :=
  ∏ i ∈ v.mask, q.action (v.mult i) (f i)

def InRoot (p₀ : Pattern d n) (q : Pace) (i : Fin n) (x : S) :=
  x ≠ 0 ∧ q.action (p₀.part i) x = 1

lemma one_action (q : Pace) (P : ℤ[X]) : q.action P 1 = 1 := by simp [Pace.action]

lemma action_prod {ι : Type} (q : Pace) (P : ℤ[X]) (s : Finset ι) (f : ι → S) :
    q.action P (∏ i ∈ s, f i) = ∏ i ∈ s, q.action P (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [one_action]
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,q.action_mul,ih]

lemma no_leak {x : S} (hx : x ≠ 0) (h : q.action P x = 1) (hd : P ∣ Q) :
    q.action Q x = 1 := by
  obtain ⟨A,rfl⟩ := hd
  rw [q.action_mul_poly hx,h,one_action]

lemma isolate (v : Ports p₀) {i : Fin n} (hi : i ∈ v.mask) {f : Fin n → S}
    (hf : ∀ j ∈ v.mask, InRoot p₀ q j (f j)) :
    q.action (pole p₀ i) (PortWord v q f) =
      q.action (v.mult i * pole p₀ i) (f i) := by
  rw [PortWord,action_prod,prod_eq_single_of_mem i hi]
  · exact (q.action_mul_poly (hf i hi).1 _ _).symm
  intro j hj hn
  rw [← q.action_mul_poly (hf j hj).1]
  exact no_leak (hf j hj).1 (hf j hj).2
    ((pole_factor p₀ hn).trans (dvd_mul_left ..))

lemma clear_one (q : Pace) (A : Subfield S) : q.clear A 1 := by
  intro j; rw [map_one]; exact A.one_mem

lemma clear_prod {ι : Type} {A : Subfield S} {s : Finset ι} {f : ι → S}
    (h : ∀ i ∈ s, q.clear A (f i)) : q.clear A (∏ i ∈ s, f i) := by
  intro j; rw [map_prod]; exact A.prod_mem fun i hi => h i hi j

lemma add_action (q : Pace) {x : S} (hx : x ≠ 0) (P Q : ℤ[X]) :
    q.action (P + Q) x = q.action P x * q.action Q x := by
  obtain ⟨f,rfl⟩ := repr x
  rw [q.action_lift hx,q.action_lift hx,q.action_lift hx,← map_mul]
  apply lift_eq.mpr
  filter_upwards [lift_ne.mp (show lift f ≠ lift 0 from hx)] with i hi
  rw [Polynomial.eval_add,zpow_add₀ (show f i ≠ 0 from hi)]; rfl

lemma unlock {A : Subfield S} (hr : Radical A) {x : S} (hx : x ≠ 0)
    (h : q.action P x = 1) (hm : q.clear A (q.action Q x))
    (hk : 0 < k) (hc : Latch P Q k) : q.clear A x := by
  obtain ⟨U,V,he⟩ := hc
  have H := q.action_clear V hm
  have hX : q.action (C (↑k)) x = x^k := by simp [Pace.action,Pace.turn_zero]
  have hu : q.clear A (x^k) := by
    rw [← hX,← he,add_action q hx,mul_comm U,mul_comm V,q.action_mul_poly hx,h,
        one_action,one_mul,q.action_mul_poly hx]
    exact H
  intro j
  apply hr hk
  rw [← map_pow]; exact hu j

lemma Ports.read {A : Subfield S} (v : Ports p₀) (hr : Radical A)
    {f : Fin n → S} (hf : ∀ j ∈ v.mask, InRoot p₀ q j (f j))
    (h : q.clear A (PortWord v q f)) {i : Fin n} (hi : i ∈ v.mask) :
    q.clear A (f i) := by
  obtain ⟨k,hk,hc⟩ := v.open_port i hi
  apply unlock hr (hf i hi).1 (hf i hi).2 _ hk hc
  rw [← isolate v hi hf]; exact q.action_clear _ h

end Erdos749.Reef
