import Erdos749.InletPeak

/-! Prefixes, not only complete dyadic shells, have near-full
coverage inside each run. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

lemma lit.shell (h : lit A s e) (hi : i < span e) :
    #(misses A (2^(s+i)) (2^(s+i+1))) * amp e ≤ 2^16*2^(s+i) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) ((h (i+1) hi).trans ?_)
  · intro t ht
    obtain ⟨hl,hu,hn⟩ := missed.mp ht
    exact missed.mpr ⟨(Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right s i)).trans hl,by rwa [← add_assoc],hn⟩
  · rw [← add_assoc,pow_succ]
    omega

lemma lit.warm (h : lit A s e) (hi : i < span e) (ha : amp e ≤ i)
    (hl : 2^(s+i) ≤ t) (hu : t ≤ 2^(s+i+1)) :
    #(misses A 0 t) * amp e ≤ 65537*t := by
  have hh : misses A 0 t ⊆ range (2^s) ∪ misses A (2^s) (2^(s+(i+1))) := by
    intro x hx
    obtain ⟨_,hx,hn⟩ := missed.mp hx
    rw [mem_union,mem_range,missed,← add_assoc]
    exact or_iff_not_imp_left.mpr fun h' => ⟨le_of_not_gt h',hx.trans_le hu,hn⟩
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card hh).trans (card_union_le ..))) ?_
  have h₁ := h (i+1) hi
  rw [← add_assoc,pow_succ] at h₁
  rw [card_range,add_mul,← add_assoc s,pow_succ]
  have h₂ : 2^s*amp e ≤ t :=
    (Power.mul (le_refl (2^s)) (ha.trans Nat.lt_two_pow_self.le) le_rfl).trans hl
  omega

lemma lit.full (h : lit A s e) (hl : 2^(s+amp e) ≤ t)
    (hu : t < endAt s e) : #(misses A 0 t) * amp e ≤ 65537*t := by
  have hp := (Nat.two_pow_pos _).trans_le hl
  have h₁ := Nat.log_mono_right (b:=2) hl
  rw [Nat.log_pow (by decide : 1 < (2:ℕ))] at h₁
  have hh := Nat.pow_log_le_self 2 hp.ne'
  have hu' := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (show 2^Nat.log 2 t < 2^(s+span e) from hh.trans_lt hu)
  let i := Nat.log 2 t - s
  have hi : s+i=Nat.log 2 t := by unfold i; omega
  exact h.warm (show i < span e by omega) (by omega) (hi.symm ▸ hh)
    (by rw [hi]; exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) t).le)

end Erdos749.Inlet
