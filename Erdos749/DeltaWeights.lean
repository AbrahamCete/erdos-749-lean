import Erdos749.DeltaSecant

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Each point of the blocking arm has weight one over the
prime field. This exact weight will also count exceptional hits. -/

variable (F : Frame p n) (W : Wheel p n) {x y t u : Sky p}

lemma raw_live (hx : x ∈ cell p n) (ht : t ∈ cell p 1) (hn : x ≠ 0 ∨ t ≠ 0) :
    Live n ((raw p x t).see F.a) :=
  F.live (raw_home hx (tiny_home ht)) (raw_ne (Fact.out : p.Prime).pos hn)

lemma weight (hx : x ∈ cell p n) (ht : t ∈ cell p 1) (hn : x ≠ 0 ∨ t ≠ 0)
    (hy : y ∈ cell p n) (hu : u ∈ cell p 1) (hm : y ≠ 0 ∨ u ≠ 0)
    (he : W.name ((raw p x t).see F.a) = W.name ((raw p y u).see F.a)) :
    ∃ c ∈ cell p 1, c ≠ 0 ∧ x = c*y ∧ t = c*u := by
  have ha := raw_live F hx ht hn
  have hb := raw_live F hy hu hm
  let c := (raw p x t).see F.a / (raw p y u).see F.a
  have hc : c ∈ cell p n := (W.scalars ha hb).mp he
  have hz : c ≠ 0 := div_ne_zero ha.2 hb.2
  have hh : raw p x t = (raw p y u).times c :=
    F.inj (raw_home hx (tiny_home ht)) ((raw_home hy (tiny_home hu)).scale hc)
      (by rw [see_scale]; exact (div_mul_cancel₀ _ hb.2).symm)
  have he₁ : x = c*y := congrArg V.x hh
  have he₂ : x^p = c*y^p := congrArg V.y hh
  have he₃ : x^(p^2)+t = c*(y^(p^2)+u) := congrArg V.z hh
  have hp := (Fact.out : p.Prime).pos
  by_cases hy' : y = 0
  · have hu' := hm.resolve_left (not_not.mpr hy')
    rw [he₁,hy',mul_zero,zero_pow (by positivity : p^2 ≠ 0),zero_add,zero_add] at he₃
    have hc' : c = t/u := (eq_div_iff hu').mpr he₃.symm
    exact ⟨c,hc'.symm ▸ (cell p _).div_mem ht hu,hz,he₁,he₃⟩
  rw [he₁,mul_pow] at he₂
  have he' := mul_right_cancel₀ (pow_ne_zero _ hy') he₂
  have ht' : c ∈ cell p 1 := by rw [in_cell,orbit,iterateFrobenius_def,pow_one,he']
  rw [he₁,mul_pow,show c^(p^2) = c by rw [sq,pow_mul,he',he'],mul_add] at he₃
  exact ⟨c,ht',hz,he₁,add_left_cancel he₃⟩

abbrev Ray (p : ℕ) [Fact p.Prime] := Sky p × Sky p

def sign (x : Ray p) := W.name ((raw p x.1 x.2).see F.a)

def Good (x : Ray p) (n : ℕ) :=
  x.1 ∈ cell p n ∧ x.2 ∈ cell p 1 ∧ (x.1 ≠ 0 ∨ x.2 ≠ 0)

lemma charge {A : Finset (Ray p)} {B : Finset (Circle p n)}
    (h : ∀ x ∈ A, Good x n) (hB : ∀ x ∈ A, sign F W x ∈ B) :
    A.card ≤ B.card * (p-1) := by
  refine Trellis.count_rows A (sign F W) B hB ?_
  intro z _
  by_cases hs : (Trellis.cell A (sign F W) z).Nonempty
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨ha,hz⟩ := Trellis.mem_cell.mp hx
    obtain ⟨hu,hv,hn⟩ := h x ha
    let T := (pond p (by decide : 0 < 1)).erase 0
    have he : T.card = p-1 := by simp [T,card_erase_of_mem,pond_size]
    rw [← he]
    refine le_trans (card_le_card ?_) (card_image_le (s := T)
      (f := fun c => (c*x.1,c*x.2)))
    intro y hy
    obtain ⟨hb,hw⟩ := Trellis.mem_cell.mp hy
    obtain ⟨hs,ht,hm⟩ := h y hb
    obtain ⟨c,hc,hc',h₁,h₂⟩ := weight F W hs ht hm hu hv hn (hw.trans hz.symm)
    exact mem_image.mpr ⟨c,mem_erase.mpr ⟨hc',mem_pond.mpr hc⟩,Prod.ext h₁.symm h₂.symm⟩
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
  exact Nat.zero_le _

lemma screen_volume : p^n*p-1 ≤ (screen F W).card * (p-1) := by
  let Q := pond p W.hn
  let P := pond p (by decide : 0 < 1)
  let A := (Q ×ˢ P).erase (0,0)
  have ha : A.card = p^n*p-1 := by simp [A,Q,P,card_erase_of_mem,pond_size]
  have hg (x : Ray p) (h : x ∈ A) : Good x n := by
    obtain ⟨hne,hx⟩ := mem_erase.mp h
    obtain ⟨hy,hz⟩ := mem_product.mp hx
    exact ⟨mem_pond.mp hy,mem_pond.mp hz,
      or_iff_not_imp_left.mpr fun h₁ h₂ => hne (Prod.ext (not_not.mp h₁) h₂)⟩
  rw [← ha]
  exact charge F W hg fun x hx =>
    screen_raw F W (hg _ hx).1 (hg _ hx).2.1 (hg _ hx).2.2

end Erdos749.Delta
