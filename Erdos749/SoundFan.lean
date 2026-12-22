import Erdos749.SoundCosts

/-! Removing the low and auxiliary coordinates at a prescribed sum of
representatives. The charge per label pair is the number of splittings
times the constant ordered price in the auxiliary cycle. -/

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


def fans (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (w : ℕ) (i j : Tags e) :=
  (V.low A σ ×ˢ V.low A σ).filter fun r =>
    r.1+r.2=w ∧ V.indexOf r.1=i ∧ V.indexOf r.2=j

lemma mem_fans {i j : Tags e} :
    (a,b) ∈ V.fans A σ w i j ↔ a ∈ V.low A σ ∧ b ∈ V.low A σ ∧
      a+b=w ∧ V.indexOf a=i ∧ V.indexOf b=j := by
  simp [fans,and_assoc]

lemma low_congruent (V : Key e R) (h : a+b ≡ t [MOD V.B.n]) :
    V.word a+V.word b ≡ t [MOD V.B.n] :=
  ((Nat.mod_modEq a _).add (Nat.mod_modEq b _)).trans h

lemma low_unique (ha : a ∈ V.low A σ) (hb : b ∈ V.low A σ)
    (hw : V.word a=V.word b) (he : (a:ZMod R)=(b:ZMod R)) : a=b :=
  tight_eq (mem_range.mp (V.low_inside _ _ ha)) (mem_range.mp (V.low_inside _ _ hb))
    ((Nat.modEq_and_modEq_iff_modEq_mul V.regular.symm).mp
      ⟨hw,(ZMod.natCast_eq_natCast_iff ..).mp he⟩)

lemma low_class (ha : a ∈ V.low A σ) (hb : b ∈ V.low A σ)
    (hc : V.indexOf a = V.indexOf b) (hd : V.ptr a=V.ptr b) : V.word a=V.word b :=
  V.B.unique (word_ok ha) (word_ok hb) hc hd

lemma fan_limit (hA : Trellis.Bound A A c) (V : Key e R)
    (σ : ℕ → ZMod R) (w : ℕ) (i j : Tags e) :
    #(V.fans A σ w i j) ≤ 2^(budget e)*c := by
  let U := (V.B.stock ×ˢ V.B.stock).filter fun p =>
    p.1*p.2 %ₘ V.B.f = remainder V.B V.B w i j
  have hu : #U ≤ 2^(budget e) :=
    shore V.B.st.monic V.B.tight V.B.packet V.B.packet _
  let f (z : ℕ × ℕ) := (V.ptr z.1,V.ptr z.2)
  have he (z : ℕ × ℕ) (hz : z ∈ V.fans A σ w i j) : f z ∈ U := by
    obtain ⟨a,b⟩ := z
    obtain ⟨ha,hb,rfl,rfl,rfl⟩ := mem_fans.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ptr_ok ha,ptr_ok hb⟩,
      (below_self _).product (word_ok ha) (word_ok hb) (V.low_congruent (Nat.ModEq.refl _))⟩
  apply le_trans _ (Nat.mul_le_mul_right c hu)
  rw [mul_comm]
  refine card_le_mul_card_image_of_maps_to he c ?_
  rintro ⟨P,Q⟩ _
  let p := V.B.serial i P
  let q := V.B.serial j Q
  let F (z : ℕ × ℕ) := (z.1:ZMod R)-σ p
  let T := (V.fans A σ w i j).filter fun z => f z = (P,Q)
  have hs {a b : ℕ} (h : (a,b) ∈ T) :
      a ∈ V.low A σ ∧ b ∈ V.low A σ ∧ a+b=w ∧ V.word a=p ∧ V.word b=q := by
    obtain ⟨h,hh⟩ := mem_filter.mp h
    obtain ⟨ha,hb,hw,hi,hj⟩ := mem_fans.mp h
    obtain ⟨hP,hQ⟩ := Prod.mk.inj (show (V.ptr a,V.ptr b) = (P,Q) from hh)
    subst i j P Q
    exact ⟨ha,hb,hw,(V.B.serial_pat (word_ok ha)).symm,(V.B.serial_pat (word_ok hb)).symm⟩
  apply le_trans _ (hA ((w:ZMod R)-σ p-σ q))
  refine card_le_card_of_injOn F ?_ ?_
  · rintro ⟨a,b⟩ ht
    obtain ⟨ha,hb,hw,hp,hq⟩ := hs ht
    refine Trellis.mem_meet.mpr ⟨?_,?_⟩
    · change (a:ZMod R)-σ p ∈ A
      rw [← hp]; exact (low_spec ha).2
    · rw [← hw,Nat.cast_add,← hq]
      convert (low_spec hb).2 using 1
      unfold F
      simp only
      abel
  · rintro ⟨a,b⟩ hx ⟨a',b'⟩ hy hf
    obtain ⟨ha,_,hw,hp,_⟩ := hs hx
    obtain ⟨ha',_,hw',hp',_⟩ := hs hy
    have hu := low_unique ha ha' (hp.trans hp'.symm) (sub_left_injective hf)
    exact Prod.ext hu (show b=b' by omega)

end Key

end Erdos749.Sound
