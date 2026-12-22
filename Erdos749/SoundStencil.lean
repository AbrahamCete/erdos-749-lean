import Erdos749.SoundPlot

/-! The two possible solutions of a doubled congruence cost only two
per label. All other edges form a bounded-degree incidence graph. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}

lemma in_bar {X : Type} {A : Arrows X} {z : X × X} :
    z ∈ bar A ↔ z ∈ A ∧ z.1 ≠ z.2 := mem_filter

lemma use_arrow {X : Type} {A : Arrows X} {S : Finset X} {z : X × X} :
    z ∈ occupied A S ↔ z ∈ A ∧ z.1 ∈ S ∧ z.2 ∈ S := mem_filter

lemma plot_plain (hu : w ≤ u) (hv : ∀ v ∈ V, w ≤ v) :
    Plain (band L w u) (#L*66) (bar (plot L u r t Z O V)) := by
  constructor
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,h⟩ := mem_plot.mp (in_bar.mp hz).1
    exact ⟨mem_filter.mpr ⟨hx,by rw [h.1]; exact hu⟩,
      mem_filter.mpr ⟨hy,hv _ h.2.1⟩⟩
  · exact fun _ hz => (in_bar.mp hz).2
  · intro x
    refine le_trans (b:=#(tails (plot L u r t Z O V) x)) (card_le_card ?_)
      ((plot_out x).trans (Nat.mul_le_mul_left _ (by decide)))
    exact fun _ hz => at_tail.mpr ⟨(in_bar.mp (at_tail.mp hz).1).1,(at_tail.mp hz).2⟩
  · intro y
    refine le_trans (b:=#(heads (plot L u r t Z O V) y)) (card_le_card ?_) (plot_in y)
    exact fun _ hz => at_head.mpr ⟨(in_bar.mp (at_head.mp hz).1).1,(at_head.mp hz).2⟩

lemma loop_same {x y : ℕ} (he : x+x ≡ y+y [MOD m]) (hb : (x+x)/m=(y+y)/m) : x=y := by
  have hh := Nat.mod_add_div (x+x) m
  unfold Nat.ModEq at he
  rw [he,hb] at hh
  have := Nat.mod_add_div (y+y) m
  omega

lemma plot_loops (L : Finset I) (u r t : ℕ) (Z O : Chart I) (V : Finset ℕ) :
    #((plot L u r t Z O V).filter fun z => z.1 = z.2) ≤ #L*2 := by
  conv_rhs => rhs; rw [← card_range 2]
  rw [← card_product]
  refine card_le_card_of_injOn (fun z =>
    (z.1.2.1,(z.1.2.2+z.1.2.2)/2^u)) ?_ ?_
  · rintro ⟨x,y⟩ he
    obtain ⟨_,hi,hb,_⟩ := plot_ends (mem_filter.mp he).1
    refine mem_product.mpr ⟨hi,mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_)⟩
    simp only
    omega
  · rintro ⟨⟨v,i,x⟩,s⟩ hx0 ⟨⟨v',i',y⟩,s'⟩ hy0 he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx0
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy0
    simp only at hx' hy'
    subst s s'
    obtain ⟨hv,_,_,_,ha⟩ := (mem_plot.mp hx).2.2
    obtain ⟨hv',_,_,_,hb⟩ := (mem_plot.mp hy).2.2
    simp only [Prod.mk.injEq] at hv hv' ha hb he
    subst v v'
    obtain ⟨hi,hb'⟩ := he
    subst i'
    rw [loop_same (Nat.ModEq.add_right_cancel' _ (ha.trans hb.symm)) hb']

lemma plot_price (S : WordSet I) (L : Finset I) (u r t : ℕ) (Z O : Chart I) (V : Finset ℕ) :
    #(occupied (plot L u r t Z O V) S) ≤
      #(occupied (bar (plot L u r t Z O V)) S) + #L*2 := by
  refine le_trans ?_ (Nat.add_le_add_left (plot_loops L u r t Z O V) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨ha,hx,hy⟩ := use_arrow.mp hz
  by_cases he : z.1=z.2
  · exact mem_union_right _ (mem_filter.mpr ⟨ha,he⟩)
  · exact mem_union_left _ (use_arrow.mpr ⟨in_bar.mpr ⟨ha,he⟩,hx,hy⟩)

end Erdos749.Sound
