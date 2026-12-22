import Erdos749.SoundInk

/-! Recover the exact intervals by combining an inexpensive uncompressed
part and a compressed part at the same target. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}

def colour (S : WordSet I) (L : Finset I) (u r t : ℕ) (Z O : Chart I) :=
  (occupied (plot L u r t Z O (range (u+1))) S).filter fun z =>
    z.1.2.2 + r < O z.1.2.1 z.2.2.1 + 65*2^z.2.1

def side (S : WordSet I) (e u r t : ℕ) (Z O : Chart I) (p : I × I) :=
  occupied (plot {p.1,p.2} u r (t%2^u) (smallChart I (Z p.1 p.2%2^u))
    (smallChart I (O p.1 p.2)) (early u (arm e u))) S

lemma reduced {b b' z : ℕ} (h : b+b'+t ≡ z [MOD 2^v]) (hv : v ≤ u) :
    b+b'+t%2^u ≡ z%2^u [MOD 2^v] := by
  have hd : 2^v ∣ 2^u := pow_dvd_pow _ hv
  exact ((Nat.ModEq.of_dvd hd (Nat.mod_modEq t _)).add_left _).trans
    (h.trans (Nat.ModEq.of_dvd hd (Nat.mod_modEq z _)).symm)

lemma separate_colour (he : (x,y) ∈ colour S L u r t Z O)
    (hv : y.1 ∈ early u (arm e u)) :
    (x,y) ∈ side S e u r t Z O (x.2.1,y.2.1) := by
  obtain ⟨hp,hx,hy⟩ := use_arrow.mp (mem_filter.mp he).1
  obtain ⟨hu,_,hb,_,hle,_,hb'⟩ := plot_ends hp
  obtain ⟨_,_,hl,hr,hz⟩ := (mem_plot.mp hp).2.2
  apply use_arrow.mpr
  refine ⟨mem_plot.mpr ⟨?_,?_,hu,hv,hl,hr,reduced hz hle⟩,hx,hy⟩
  · exact mem_stockade.mpr ⟨hu.le,mem_insert_self ..,by rwa [hu]⟩
  · exact mem_stockade.mpr ⟨hle,mem_insert_of_mem (mem_singleton_self _),hb'⟩

lemma close_colour (he : (x,y) ∈ colour S L u r t Z O)
    (hv : y.1 ∉ early u (arm e u)) :
    (x,y) ∈ occupied (plot L u r t Z (sketch e u O) (late e u)) S := by
  obtain ⟨hp,hk⟩ := mem_filter.mp he
  obtain ⟨hp,hx,hy⟩ := use_arrow.mp hp
  have hw := mem_late.mpr ⟨(plot_ends hp).2.2.2.2.1,hv⟩
  obtain ⟨hx',hy',hu,_,hl,_,hz⟩ := mem_plot.mp hp
  apply use_arrow.mpr
  refine ⟨mem_plot.mpr ⟨hx',hy',hu,hw,?_,?_,hz⟩,hx,hy⟩
  · exact le_trans (Nat.add_le_add_right (snap_le ..) _) hl
  · have hh := snap_close hw (O x.2.1 y.2.1)
    simp only [sketch] at hk ⊢
    omega

lemma spin_room (u : ℕ) : 2^u ≤ (2:ℕ)^(u+8) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem Chosen.colours (s : Chosen S L e h C U) (c : Canvas L e h)
    (hu : u ≤ h) (hr : r < 2^(u+8)) (ht : t < 2^(u+8))
    (hz : Z ∈ C) (ho : ∀ i j, O i j < 2^u) :
    #(colour S L u r t Z O) ≤ 2 * roundPrice e := by
  let A := (L ×ˢ L).biUnion (side S e u r t Z O)
  let B := occupied (plot L u r t Z (sketch e u O) (late e u)) S
  have hb : #B ≤ roundPrice e := s.whole u hu Z hz r hr t ht O ho
  have hm : t%2^u < 2^(u+8) := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (spin_room _)
  have ha : #A ≤ roundPrice e := by
    refine le_trans (b:=#(L ×ˢ L) * soloPrice e)
      (card_biUnion_le_card_mul _ _ _ ?_) ?_
    · rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      exact s.solo u hu i hi j hj r hr _ hm _
        ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (spin_room _))
        _ ((ho _ _).trans_le (spin_room _))
    · exact Power.mul c.scalar (le_rfl : soloPrice e ≤ 2^(263*e+48)) (by omega)
  have hh : colour S L u r t Z O ⊆ A ∪ B := by
    rintro ⟨x,y⟩ hxy
    by_cases hv : y.1 ∈ early u (arm e u)
    · obtain ⟨_,hi,_,_,_,hj,_⟩ := plot_ends
        (use_arrow.mp (mem_filter.mp hxy).1).1
      exact mem_union_left _ (mem_biUnion.mpr
        ⟨_,mem_product.mpr ⟨hi,hj⟩,separate_colour hxy hv⟩)
    · exact mem_union_right _ (close_colour hxy hv)
  rw [two_mul]
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add ha hb))

end Erdos749.Sound
