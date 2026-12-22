import Erdos749.SoundShell

/-! The integer representative of an old word is authoritative at all
later places. Only its first moving place is read algebraically. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Key

open Glass

def signal (V : Key e R) (p : ℕ) := index V.W.d (V.W.H.read (V.B.pat p))

lemma phase_read (ha : a ∈ V.low A σ) :
    V.d.read (V.zed a) = V.W.H.read (V.ptr a) / V.W.d.read a :=
  phase_prod _ _ _ (read_ok ha)

lemma Slip.frame (r : V.Slip A σ S u w x a b z k) (h : V.Slot u w) :
    (x:ZMod V.s) ∈ Sound.frame (span V.h u) V.ℓ (V.signal (x%V.B.n))
      (ink S V.h u (V.B.col (x%V.B.n))) := by
  rw [r.low_mod,r.eq]
  exact frame_mem (V.zed_lt a) r.meter r.letter (r.adjust h) _ _ _
    (phase_coordinate V.W.d V.clean a (read_ok r.low))

lemma circle_wind {K : Type} [Field K] [Fintype K] {N : ℕ}
    (d : Dial K N) (hc : n.Coprime N) (z : ZMod N) :
    circle (wind d hc) z = circle d (↑n * z) := by
  let : NeZero N := ⟨(Glass.pos d).ne'⟩
  change d.read (n*z.val) = _
  rw [← circle_nat d (n*z.val),Nat.cast_mul,ZMod.natCast_zmod_val]

lemma Slip.shadow (r : V.Slip A σ S u w x a b z k) (h : V.Slot u w) :
    V.W.H.read (V.B.pat (x%V.B.n)) / V.W.d.read x ∈
      shade V.d S u (V.B.col (x%V.B.n)) := by
  obtain ⟨z,hz,he⟩ := mem_image.mp (r.frame h)
  refine mem_image.mpr ⟨z,hz,?_⟩
  apply (eq_div_iff (nz V.W.d x)).mpr
  rw [d,circle_wind,← circle_nat V.W.d x,← circle_plus,← he,add_sub_cancel,
    circle_nat,signal,read_index]
  rw [r.low_mod]
  exact read_ok r.low

lemma Slip.balance (r : V.Slip A σ S V.h w x a b z k) :
    V.W.H.read (V.ptr a) / V.W.d.read x = V.d.read b := by
  have hb : b < V.s := by rw [← show span V.h V.h = V.s from span_full _]; exact r.meter
  have he : turn V.s (V.zed a) b + (z+k*2^w)*V.s + b ≡ V.zed a [MOD V.s] := by
    rw [add_comm _ b,← add_assoc]
    exact (show _ ≡ b+turn V.s (V.zed a) b [MOD V.s] from
      Nat.add_mul_mod_self_right ..).trans (turn_back hb _)
  have hc := (V.d.same ..).mpr he
  rw [V.d.add,phase_read r.low] at hc
  rw [r.eq,cash,show span V.h V.h = V.s from span_full _,V.W.d.add]
  rw [div_mul_eq_div_div,← hc,mul_comm]
  exact mul_div_cancel_right₀ _ (nz V.d _)

def ratioAt (V : Key e R) (C : Base e) (t : ℕ) (j : Tags e) :=
  (V.W.d.read t)⁻¹ * V.W.ξ C j

lemma alive (g : Through V.W C) (hp : p ∈ C.A) (t : ℕ) :
    V.ratioAt C t (C.col p) ≠ 0 :=
  mul_ne_zero (inv_ne_zero (nz V.W.d t)) (inv_ne_zero (g.alive hp).ne_zero)

lemma cross (g : Through V.W C) (hp : p ∈ C.A) (ht : x+p ≡ t [MOD V.s])
    (P : Word) :
    V.ratioAt C t (C.col p) * V.W.H.read (P*C.pat p) =
      V.W.H.read P / V.W.d.read x := by
  have ha := (g.alive hp).ne_zero
  have hx := nz V.W.d x
  have hp' := nz V.W.d p
  rw [ratioAt,High.ξ,map_mul,g.read hp,← (V.W.d.same ..).mpr ht,V.W.d.add]
  field_simp

end Key

end Erdos749.Sound
