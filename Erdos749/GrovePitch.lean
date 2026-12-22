import Erdos749.GroveEnlarge

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Each high template need fit only the available half pitch. It is
not required to have a uniform square-root size constant. -/

variable {f V U : ℕ → ℕ} {S : Calendar} {I : Set ℕ} {F : Finset ℕ} {A : Set ℕ}

def places (f U : ℕ → ℕ) :=
  {a ∈ centers f | 2*(U a+2) ≤ 2^(room f a-1)}

def width (f : ℕ → ℕ) (a : ℕ) := room f a-1
def tilt (f : ℕ → ℕ) (a : ℕ) := mesh f a/5000

lemma pitched (hf : Monotone f) (hs : ∀ a ∈ places f U, S a ⊆ range (U a)) :
    Layout (places f U) S (width f) (tilt f) := by
  refine ⟨fun a _ => (meshes hf).gap a,?_,?_,?_⟩
  · intro a ha b hb hl
    have := (meshes hf).next _ ha.1 _ hb.1 hl
    have := room_pos f b
    unfold width tilt; omega
  · intro a ha
    have hc := (card_le_card (hs _ ha)).trans_eq (card_range _)
    exact le_trans (by omega) ha.2
  intro a ha x hx
  have hh := mem_range.mp (hs _ ha hx)
  have he := ha.2
  apply le_trans _ (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  unfold width
  omega

lemma places_mem (ha : a ∈ centers f) (h : 4*(U a+2) ≤ mesh f a) :
    a ∈ places f U := by
  refine ⟨ha,le_trans ?_ (show room f a - 1 + 1 ≤ 2^(room f a-1) from Nat.lt_two_pow_self)⟩
  unfold room
  omega

lemma of_templates (hf : Monotone f) (K : ℕ)
    (ht : ∀ {I S w j V}, Layout I S w j →
      (∀ a ∈ I, ∀ t, ways (S a) (S a) t ≤ V a) →
      ∃ A, Copies A S I ∧ Paid A I w j V K)
    (hs : ∀ a ∈ places f U, S a ⊆ range (U a))
    (hv : ∀ a ∈ places f U, ∀ t, ways (S a) (S a) t ≤ V a) :
    ∃ A, Copies A S (places f U) ∧ ∀ t, 0 < sumRep A t →
      ∃ a ∈ places f U, Inside a (width f a) t ∧
        sumRep A t ≤ K*(V a + Larch.fee f a) := by
  obtain ⟨A,hc,hp⟩ := ht (pitched hf hs) hv
  refine ⟨A,hc,fun t h => ?_⟩
  obtain ⟨a,ha,hin,hh⟩ := hp _ h
  exact ⟨a,ha,hin,hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (mesh_cost ..) _))⟩

def hosts (r u : ℕ) := places (fun _ => r) (fun _ => u)

lemma hosts_prev (hr : 1 ≤ r) (hn : r+1+4*(u+2) ≤ band n) :
    ∃ a ∈ hosts r u, a+2^(band n-r) ≤ n ∧ n < a+2*2^(band n-r) := by
  obtain ⟨a,ha,hl,hu,hb⟩ :=
    previous (f:=fun _ => r) monotone_const hr (by omega : r ≤ band n) le_rfl
  refine ⟨a,places_mem ha (U:=fun _ => u) ?_,hl,hu⟩
  unfold mesh
  exact le_trans (by omega) (Nat.lt_two_pow_self (n:=band a-r)).le

lemma hosts_freq (hr : 1 ≤ r) (u : ℕ) : ∃ᶠ a in atTop, a ∈ hosts r u := by
  rw [frequently_atTop]
  intro y
  let i := y + r + 4*(u+2)
  have hi : band (2^i) = i := band_pow i
  have ha : 2^i ∈ centers (fun _ => r) := by
    refine ⟨by positivity,?_⟩
    rw [mesh,hi]
    exact Nat.pow_dvd_pow _ (Nat.sub_le ..)
  refine ⟨2^i,(le_trans (show y ≤ i by unfold i; omega) Nat.lt_two_pow_self.le),
    places_mem ha (U:=fun _ => u) ?_⟩
  rw [mesh,hi]
  exact le_trans (by unfold i; omega) (Nat.lt_two_pow_self (n:=i-r)).le

end Erdos749.Grove
