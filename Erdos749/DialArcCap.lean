import Erdos749.DialFocus
import Erdos749.HarborPhase

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}
variable {x y z : ZMod p}
variable [Fact p.Prime]

variable {a b k l H J u v s t ν : ZMod p} {c₁ c₂ : Fin T}

abbrev Point (p : ℕ) := ZMod p × ZMod p

def track (k H u : ZMod p) : Point p := (k*u+H,k*u^2)

def patch (R : ℕ) (k H a : ZMod p) :=
  (univ.filter fun u => Short (6*R) (u-a)).image (track k H)

lemma patched {z : Point p} :
    z ∈ patch R k H a ↔ ∃ u : ZMod p, Short (6*R) (u-a) ∧ track k H u=z := by
  simp only [patch,mem_image,mem_filter,mem_univ,true_and]

lemma patch_size (R : ℕ) (k H a : ZMod p) : (patch R k H a).card ≤ p := by
  apply card_image_le.trans
  simpa only [card_univ,ZMod.card] using
    (card_filter_le (univ : Finset (ZMod p)) (fun u => Short (6*R) (u-a)))

lemma collision (hk : k ≠ 0) (hn : u ≠ s)
    (he : track k H u + track l J v = track k H s + track l J t) :
    u+s=v+t := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  simp only [track] at ha hb
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero hk (sub_ne_zero.mpr hn))
  rw [mul_zero]
  linear_combination hb - (v+t)*ha

lemma reflect (hk : k ≠ 0) (hl : k+l ≠ 0)
    (he : track k H u + track l J v = track k H s + track l J t)
    (hn : u ≠ s) :
    s = (2*(k*u+l*v))/(k+l) - u := by
  have hh := collision hk hn he
  obtain ⟨ha,_⟩ := Prod.mk.inj he
  simp only [track] at ha
  rw [eq_sub_iff_add_eq,eq_div_iff hl]
  linear_combination l*hh - ha

lemma patched_meet {x z : Point p} (hx : x ∈ meet (patch R k H a) (patch R l J b) z) :
    ∃ u v, Short (6*R) (u-a) ∧ Short (6*R) (v-b) ∧ track k H u = x ∧
      track k H u + track l J v = z := by
  obtain ⟨hu,hv⟩ := mem_meet.mp hx
  obtain ⟨u,hu,hu'⟩ := patched.mp hu
  obtain ⟨v,hv,hv'⟩ := patched.mp hv
  exact ⟨u,v,hu,hv,hu',by rw [hu',hv',add_sub_cancel]⟩

lemma bound_two (a b H J : ZMod p) (R : ℕ) (hk : k ≠ 0) (hl : k+l ≠ 0) :
    Bound (patch R k H a) (patch R l J b) 2 := by
  intro z
  unfold mixed
  rcases (meet (patch R k H a) (patch R l J b) z).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  obtain ⟨u,v,_,_,_,hz⟩ := patched_meet hx
  apply le_trans (card_le_card ?_) (card_le_two (a:=track k H u)
    (b:=track k H ((2*(k*u+l*v))/(k+l) - u)))
  intro y hy
  obtain ⟨s,t,_,_,rfl,hs⟩ := patched_meet hy
  by_cases hu : u=s
  · exact mem_insert.mpr (.inl (by rw [hu]))
  exact mem_insert.mpr (.inr (mem_singleton.mpr (congrArg _ (reflect hk hl (hz.trans hs.symm) hu))))

lemma Layout.bound_one {f : Dye p T} (h : Layout p M R T) (hk : k ≠ 0)
    (ha : Labeled M R f c₁ a) (hb : Labeled M R f c₂ b) (hc : c₁ ≠ c₂) (H J l : ZMod p) :
    Bound (patch R k H a) (patch R l J b) 1 := by
  intro z
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨u,v,hu,hv,rfl,hz⟩ := patched_meet hx
  obtain ⟨s,t,hs,ht,rfl,hz'⟩ := patched_meet hy
  by_cases he : u=s
  · rw [he]
  exact (hc (h.slope_color ha hb hu hs hv ht (collision hk he (hz.trans hz'.symm)))).elim

end Erdos749.Dial
