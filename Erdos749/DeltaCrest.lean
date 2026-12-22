import Erdos749.DeltaChord

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! The exceptional mixed incidence is not an artefact of a
degree count: it actually occurs, for every large scale. -/

variable (F : Frame p n) (W : Wheel p n)

namespace Chord

variable (L : Chord p n) {t u v w : Sky p}

lemma alignment (a : Sky p) (hu : u ∈ cell p 1) (hv : v ∈ cell p 1) (ht : t ∈ cell p 1) :
    (raw p (L.s*(u+v*L.b+t*L.b^2)) t).see a =
      (u-t*L.b*L.b^p)*(raw p L.s 0).see a +
      (v+t*(L.b+L.b^p))*(raw p (L.s*L.b) 0).see a := by
  have hp (k : ℕ) (hu : u ∈ cell p k) (hv : v ∈ cell p k) (ht : t ∈ cell p k) :
      (L.s*(u+v*L.b+t*L.b^2))^(p^k) =
        L.s^(p^k)*(u+v*L.b^(p^k)+t*(L.b^(p^k))^2) := by
    change orbit p k (L.s*(u+v*L.b+t*L.b^2)) = _
    rw [map_mul,map_add,map_add,map_mul,map_mul,map_pow,turn hu,turn hv,turn ht]
    rfl
  have h₁ := hp 1 hu hv ht
  rw [pow_one] at h₁
  have h₂ := hp 2 (tiny_home hu) (tiny_home hv) (tiny_home ht)
  simp only [raw,V.see,h₁,h₂,mul_pow L.s L.b,add_zero]
  linear_combination a^2*t*L.balance

lemma placed {x : Triple p} (hx : Small x)
    (hu : Through F.a w ((raw p L.s 0).see F.a) n)
    (hv : Through F.a w ((raw p (L.s*L.b) 0).see F.a) n) :
    Through F.a w ((raw p (L.chart x).1 (L.chart x).2).see F.a) n := by
  dsimp only [chart]
  rw [L.alignment F.a hx.1 hx.2.1 hx.2.2]
  have hb : L.b^p ∈ cell p n := (cell p _).pow_mem L.hb _
  exact Through.combo hu hv
    ((cell p _).sub_mem (tiny_home hx.1)
      ((cell p _).mul_mem ((cell p _).mul_mem (tiny_home hx.2.2) L.hb) hb))
    ((cell p _).add_mem (tiny_home hx.2.1)
      ((cell p _).mul_mem (tiny_home hx.2.2) ((cell p _).add_mem L.hb hb)))

lemma full (L : Chord p n) : ∃ z, p^3-1 ≤ mixed (screen F W) (ruler F W) z * (p-1) := by
  have ha := raw_live F L.hs (zero_mem _) (Or.inl L.s0)
  have hb := raw_live F ((cell p n).mul_mem L.hs L.hb) (zero_mem _)
    (Or.inl (mul_ne_zero L.s0 L.b0))
  obtain ⟨w,hw,hu,hv⟩ := secant F ha hb W.hn
  let P := pond p (by decide : 0 < 1)
  let A := (P ×ˢ P ×ˢ P).erase (0,0,0)
  have he : A.card = p^3-1 := by simp [A,P,card_erase_of_mem,pond_size,pow_succ,mul_assoc]
  have hs {x : Triple p} (h : x ∈ A) : Small x := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_erase.mp h).2
    exact ⟨mem_pond.mp h₁,mem_pond.mp (mem_product.mp h₂).1,mem_pond.mp (mem_product.mp h₂).2⟩
  have hg (x : Ray p) (h : x ∈ A.image L.chart) : Good x n := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact L.apart (hs hy) (mem_erase.mp hy).1
  have hi : Set.InjOn L.chart (A : Set (Triple p)) :=
    fun _ hx _ hy h => L.inj (hs hx) (hs hy) h
  refine ⟨W.name w,?_⟩
  rw [← he,← card_image_of_injOn hi]
  apply charge F W hg
  intro x hx
  obtain ⟨hx₁,hx₂,hx₃⟩ := hg _ hx
  apply mem_meet.mpr
  refine ⟨screen_raw F W hx₁ hx₂ hx₃, through_ruler F W hw (raw_live F hx₁ hx₂ hx₃) ?_⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact L.placed F (hs hy) hu hv

end Chord

theorem crest (hn : 3 ≤ n) : ∃ z, mixed (screen F W) (ruler F W) z = p^2+p+1 := by
  obtain ⟨L⟩ := chord p hn
  obtain ⟨z,hz⟩ := L.full F W
  refine ⟨z,le_antisymm (screen_mixed F W z) ?_⟩
  have hp := F.hp
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p-1)
  have he : (p^2+p+1)*(p-1) = p^3-1 := by
    rw [Nat.mul_sub,mul_one,show (p^2+p+1)*p = p^3+p^2+p by ring]
    omega
  exact he.le.trans hz

end Erdos749.Delta
