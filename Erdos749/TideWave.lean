import Erdos749.TideShutters

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! The twofold convolution is padded to length 2N+1. No primality
hypothesis and no wraparound estimate at the working horizon. -/

abbrev Loop (N : ℕ) := ZMod (2*N+1)

def wave (A : Set ℕ) {N : ℕ} (k : Loop N) : ℂ :=
  ∑ x ∈ box A N, ZMod.stdAddChar (-((x : Loop N)*k))

def deck (A : Set ℕ) (N : ℕ) (x : Loop N) :=
  ((box A N) ×ˢ (box A N)).filter fun p => ((p.1+p.2 : ℕ) : Loop N) = x

def pulse (A : Set ℕ) (N : ℕ) (x : Loop N) : ℂ :=
  ((deck A N x).card : ℂ)

theorem exact_deck (A : Set ℕ) (N : ℕ) (x : Loop N) :
    deck A N x = fibers (box A N : Set ℕ) x.val := by
  ext p
  simp only [deck, mem_filter, mem_product, mem_fibers, mem_coe]
  constructor
  · rintro ⟨⟨hx,hy⟩,rfl⟩
    have := (mem_box.mp hx).1
    have := (mem_box.mp hy).1
    exact ⟨(ZMod.val_natCast_of_lt (by omega)).symm,hx,hy⟩
  · rintro ⟨he,hx,hy⟩
    exact ⟨⟨hx,hy⟩,by rw [he,ZMod.natCast_zmod_val]⟩

lemma first (hi : i < N) : pulse A N i = sumRep A i := by
  rw [pulse,exact_deck,ZMod.val_natCast_of_lt (show i < 2*N+1 by omega),sumRep_eq]
  have he : fibers (box A N : Set ℕ) i = fibers A i := by
    ext p
    simp only [mem_fibers, mem_coe, mem_box]
    exact ⟨fun h => ⟨h.1,h.2.1.2,h.2.2.2⟩,
      fun ⟨e,hx,hy⟩ => ⟨e,⟨by omega,hx⟩,by omega,hy⟩⟩
  rw [he]

lemma pulse_le (h : ∀ t, sumRep A t ≤ C) (x : Loop N) : ‖pulse A N x‖ ≤ C := by
  rw [pulse,Complex.norm_natCast,exact_deck]
  have hh : fibers (box A N : Set ℕ) x.val ⊆ fibers A x.val := by
    intro p hp
    obtain ⟨he,hx,hy⟩ := mem_fibers.mp hp
    exact mem_fibers.mpr ⟨he,(mem_box.mp hx).2,(mem_box.mp hy).2⟩
  have hh' := h x.val
  rw [sumRep_eq] at hh'
  exact_mod_cast (card_le_card hh).trans hh'

theorem square (A : Set ℕ) {N : ℕ} (k : Loop N) :
    ZMod.dft (pulse A N) k = wave A k ^ 2 := by
  rw [ZMod.dft_apply]
  simp only [pulse,deck,smul_eq_mul,← sum_boole, mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [sum_product, wave, sq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by
    simp only [Nat.cast_add,add_mul, neg_add, AddChar.map_add_eq_mul]

lemma total (h : ∀ t, sumRep A t ≤ C) (N : ℕ) :
    ∑ k : Loop N, ‖wave A k‖ ^ 4 ≤ (2*(N : ℝ)+1)^2 * C^2 := by
  calc
    _ = ∑ k : Loop N, ‖ZMod.dft (pulse A N) k‖ ^ 2 :=
       sum_congr rfl fun _ _ => by rw [square, norm_pow, ← pow_mul]
    _ = (2*(N : ℝ)+1) * ∑ x, ‖pulse A N x‖ ^ 2 := by rw [plancherel]; push_cast; rfl
    _ ≤ (2*(N : ℝ)+1) * ∑ _ : Loop N, (C : ℝ)^2 := by
      gcongr with i
      exact pulse_le h _
    _ = _ := by simp [Loop, ZMod.card]; ring

end Erdos749.Tide
