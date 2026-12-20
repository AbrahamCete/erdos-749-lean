import Erdos749.TridentArc

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


variable [Fact p.Prime]

variable {x y : Pt p} {a r s t : ZMod p}

def ray {K V : Type} [Fintype K] [DecidableEq V] [Add V] [SMul K V] (S : Finset V) (x y : V) :=
  univ.filter fun k : K => x+k • y ∈ S

lemma slope {r s : ZMod p} (h : r ≠ s)
    (hr : x + r • y ∈ arc a) (hs : x + s • y ∈ arc a) :
    y.2 = a*y.1*(2*x.1+(r+s)*y.1) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  simp only [mem_arc,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at hr hs
  linear_combination hr-hs

lemma line_arc (ha : a ≠ 0) (hy : y ≠ 0) (x : Pt p) :
    (ray (K:=ZMod p) (arc a) x y).card ≤ 2 := by
  by_cases hh : 1 < (ray (K:=ZMod p) (arc a) x y).card
  · obtain ⟨r,hr,s,hs,hn⟩ := one_lt_card.mp hh
    have hu := slope hn (mem_filter.mp hr).2 (mem_filter.mp hs).2
    have h₁ : y.1 ≠ 0 := by
      intro he
      exact hy (Prod.ext he (by simp only [hu,he,mul_zero,zero_mul,Prod.snd_zero]))
    apply le_trans _ (card_le_two (a:=r) (b:=s))
    apply card_le_card
    intro t ht
    rw [mem_insert,mem_singleton]
    by_cases he : t=r
    · exact Or.inl he
    have hv := slope (Ne.symm he) (mem_filter.mp hr).2 (mem_filter.mp ht).2
    apply Or.inr
    apply add_left_cancel (a:=r)
    apply mul_right_cancel₀ h₁
    exact add_left_cancel (mul_left_cancel₀ (mul_ne_zero ha h₁) (hv.symm.trans hu))
  omega

lemma line_fan (S : Slopes p) (hy : y ≠ 0) (x : Pt p) :
    (ray (K:=ZMod p) (fan S) x y).card ≤ 6 := by
  let R (a : ZMod p) := ray (K:=ZMod p) (arc a) x y
  have hh (a) (ha : a ∈ S.T) : (R a).card ≤ 2 :=
    line_arc (fun he => S.regular a ha a ha (by rw [he,add_zero])) hy x
  apply le_trans _ ((card_biUnion_le (s:=S.T) (t:=R)).trans
    ((sum_le_card_nsmul _ _ 2 hh).trans (by rw [smul_eq_mul];have := S.card;omega)))
  apply card_le_card
  intro t ht
  obtain ⟨a,ha,hh⟩ := mem_biUnion.mp (mem_filter.mp ht).2
  exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hh⟩⟩

end Erdos749.Trident
