import Erdos749.ApexMix

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

def height (d s : ℕ) := bits (d+s) + (s+1)/2
def width (d s : ℕ) := stage (height d s)
def price (d s : ℕ) := bill d (width d s) + 4*d+18
def coins (d s : ℕ) := Joint.draw d (width d s) 0

lemma linear (d s) :
    price d s ≤ 1064*d + 21200*s + 42400*bits (d+s) + 365785 := by
  unfold price bill width stage height
  omega

lemma scale (d s) :
    8*bill d (width d s) ≤ space (height d s)^2 ∧
    16*(d+1)^2 * 2^s ≤ space (height d s) := by
  constructor
  · let b := height d s
    have hh : bits (d+s) ≤ b := Nat.le_add_right _ _
    have he : d+s < 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (d+s+1)).trans_le (Nat.pow_le_pow_right (by decide) hh) |>.le
    have hv : b < 2^b := Nat.lt_two_pow_self
    have hu : 2^32 * 2^b ≤ space b ^ 2 := by
      rw [space,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    change 8*(1060*(d+(321+40*b))+4307) ≤ space b ^ 2
    norm_num only at hu
    omega
  have hh : 16*(d+1)^2 ≤ space (bits (d+s)) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : d+1 ≤ d+s+1) _)).trans (dimension _)
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [space,space,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold height;omega)

lemma budget (d s) : 2*space (height d s)^20 ≤ 2^width d s := enough _

/-- The window, the vertex and the hole degrees may all be
selected before the horizon, independently of desired accuracy. -/
structure Ready (d s : ℕ) (L : Form) : Prop where
  oracle : Oracle ∅ (price d s) d s (coins d s).p L
  window : ∀ (n : ℕ) (T : V), T.card ≤ 2^width d s →
    ∃ P, Window (bill d (width d s)) d n T (coins d s).p P

theorem supply (d s) : ∃ L, Ready d s L := by
  let z := space (height d s)
  let n := z^20
  obtain ⟨P,hP⟩ := window d n (T := range (2*n)) (s := width d s)
    (by rw [card_range];exact budget d s)
  have hg (D) (h : Check (bill d (width d s)) n (range (2*n)) D) :
      Ground D (bill d (width d s)) d s z := by
    refine ⟨(scale d s).2,tiny h.1 h.full (scale d s).1,h.full,?_⟩
    intro i hi
    change i < n at hi
    exact (h.2 i (mem_range.mpr (by omega))).2 hi
  obtain ⟨L,hL⟩ := mix hP hg
  refine ⟨L,hL,fun m T ht => ?_⟩
  exact window d m (s := width d s) ht

lemma Ready.unit {L : Form} (h : Ready d s L) (n) : cut L n (fun _ => 1) = 1 :=
  h.oracle.unit

lemma Ready.support {L : Form} (h : Ready d s L) {f g : M}
    (hu : ∀ F ⊆ range n, cap (price d s) F → f F = g F) :
    cut L n f = cut L n g := h.oracle.supported hu

lemma Ready.no_misses {L : Form} (h : Ready d s L) (ht : T ⊆ range n)
    (hu : T.Nonempty) (hx : X ⊆ range n) (ho : T.card ≤ 2^s) (hd : X.card ≤ d) :
    cut L n (vacant T X) = 0 := by
  rw [prefix_vacant L ht hx]
  exact h.oracle.holes ho hu hd

end Erdos749.Moment.Apex
