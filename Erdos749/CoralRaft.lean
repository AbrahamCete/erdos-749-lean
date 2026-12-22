import Erdos749.CoralAgenda

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

theorem four (hR : R = 3^(m*(2*t))-1) :
    4 ∣ R := by
  let k := m*t
  have hh : (3:ℕ)^(m*(2*t)) = 9^k := by
    rw [show m*(2*t)=2*k by unfold k; ring, pow_mul]; rfl
  rw [hR,hh]
  have hi : 9^k ≡ 1 [MOD 4] := by
    simpa using (show 9 ≡ 1 [MOD 4] by decide).pow k
  exact (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ 9))).mp hi.symm

namespace Pattern
variable {p : Pattern d n} {X : Bool → Finset F}

lemma Fused.section_bound [NeZero R] (f : p.Fused m B X) (h : Fine p k)
    (hm : 0 < m) (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R)
    (b : Bool) {u : ℕ} (hu : u ≤ n) :
    Bound (low (p.route m u) (c.part (X b))) (low (p.route m u) (c.part (X b))) B := by
  obtain ⟨r,hr,he,hb⟩ := p.split h hm u
  have hl := (p.agenda h hm).divides u hu
  let _ : NeZero (p.route m u) :=
    ⟨(Nat.pos_of_dvd_of_pos (hl.trans hR.symm.dvd) (NeZero.pos _)).ne'⟩
  apply c.token_bound hr (he.trans hR.symm)
  have he' : p.snap m u = fun z : F => z^r := by
    funext z;rw [snap,hb,zpow_natCast]
  rw [← he']
  exact f.self b _ hu

lemma Fused.plain [NeZero R] (f : p.Fused m B X) (h : Fine p k)
    (hm : 0 < m) (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R) (b : Bool) :
    Bound (c.part (X b)) (c.part (X b)) B := by
  have hs := f.section_bound h hm hR c b (le_refl n)
  rw [(p.agenda h hm).finish,← hR,low_end] at hs
  exact hs

lemma Fused.volume_part [NeZero R] (f : p.Fused m B X)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R) (b : Bool) :
    R ≤ (c.part (X b)).card^2 := by
  rw [c.echo (f.volume b).2]
  exact ((hR.le).trans (Nat.sub_le ..)).trans (f.volume b).1

lemma Fused.size [NeZero R] (f : p.Fused m B X)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R) :
    R ≤ (pad (c.part (X false) ×ˢ c.part (X true))).card := by
  rw [pad,card_image_of_injective _ flat_inj,card_product]
  have hh := Nat.mul_le_mul (f.volume_part hR c false) (f.volume_part hR c true)
  rw [← mul_pow,← pow_two] at hh
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega) hh

end Pattern

end Erdos749.Coral
