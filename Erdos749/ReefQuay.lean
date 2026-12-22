import Erdos749.ReefBuoy

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Erdos749.Reef.Dial

variable {g : Pattern d n} {U : Bool → Fin n → Finset ℕ}
    {X : Bool → Finset F} {τ : Bool → Fin n → F} {book : Finset (Bool → Ports g)}

lemma arc_up {z : Arc} (h : l ∣ a) (hz : z.valid l) : z.valid a :=
  ⟨cell_grow h hz.1,cell_grow h hz.2.1,cell_grow h hz.2.2.1,
    cell_grow h hz.2.2.2.1,hz.2.2.2.2⟩

lemma pad_in [NeZero M] {A B : Finset ℕ} {S T : Finset (ZMod M)}
    (ha : Sits M A) (hb : Sits M B) (ha' : ∀ x ∈ A, (x : ZMod M) ∈ S)
    (hb' : ∀ x ∈ B, (x : ZMod M) ∈ T) :
    ∀ x ∈ stack M A B, (x : ZMod (M*M)) ∈ Coral.pad (S ×ˢ T) := by
  intro x hx
  obtain ⟨a,hta,b,htb,rfl⟩ := stack_mem.mp hx
  refine mem_image.mpr ⟨((a : ZMod M),b),mem_product.mpr ⟨ha' _ hta,hb' _ htb⟩,?_⟩
  simp only [Coral.flat,ZMod.val_natCast_of_lt (ha _ hta),ZMod.val_natCast_of_lt (hb _ htb)]

theorem visiting [NeZero R] (hg : Fine g k) (hm : 0 < m)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R)
    (hX : Gallery m B book X) (ht : Tags m g τ) (h : Allowed g c X τ U)
    (I : Finset (Fin n))
    (hM : M = circumference (g.radix m) I) (ho : Ordinary (m*d) M) :
    ∃ P, Sits (M*M) P ∧ Complete (M*M) P ∧ Sound (M*M) P 16384 ∧
      ∀ e : Bool → Fin n → ℕ, (fun b => vent g I (e b)) ∈ book →
        let V b := clipTo M (leg (g.radix m) U I (e b) b)
        Calm (M*M) (stack M (V false) (V true)) P (128*B) := by
  obtain ⟨l,hl,hd,hj,h4⟩ := ho
  have hp : 0 < M := by rw [hM];exact circumference_pos _ _ fun i => Nat.zero_lt_of_lt (rad_gt hg hm i)
  have he : M ∣ R := hM ▸ bisects hg hm hR I
  let _ : NeZero M := ⟨hp.ne'⟩
  obtain ⟨p,hp'⟩ := sub_period hl he hj c
  have h2 : 2 ∣ M := dvd_trans (by decide : 2 ∣ 4) h4
  let P := plate (p.crown h2)
  have hc : Complete (M*M) (repsNat P) := repsNat_complete (plate_cover (p.crown_cover _ h4))
  have hs := repsNat_sits P
  refine ⟨repsNat P,hs,hc,⟨Nat.mul_pos hp hp,Separate.of_sits hs,
    hc.rich.weaken (by decide),?_⟩,?_⟩
  · exact calm_of_bound hs hs (fun _ hx => repsNat_cast hx) (fun _ hx => repsNat_cast hx)
      (plate_bound (p.crown_bound _))
  intro e hv
  let V b := clipTo M (leg (g.radix m) U I (e b) b)
  let Y b := scene m (vent g I (e b)) (X b) (τ b)
  have hy (b : Bool) : ∀ t ∈ V b, (t : ZMod M) ∈ p.part (Y b) := by
    intro t ht'
    apply p.letter.mpr
    rw [hp',hM]
    exact display hg hm hR c h I (e b) b (by simpa only [V,hM] using ht')
  have hu := p.crown_mixed h2 (X := Y false) (Y := Y true) (B := B) fun z hz =>
    hX.shows _ hv τ ht z (arc_up hd hz)
  have hs' (b : Bool) : Sits M (V b) := clip_sits hp _
  exact (calm_of_bound (stack_sits (hs' false) (hs' true)) hs
      (pad_in (hs' false) (hs' true) (hy false) (hy true))
      (fun _ hx => repsNat_cast hx) (plate_mixed hu)).weaken (by omega)

end Erdos749.Reef
