import Erdos749.JettyEligible

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

def fills (R : Shell l j) (n : ℕ) (i : Tags j) :=
  univ.biUnion fun e : Fin 2 =>
    Harbor.slide (panel (dyed l i.1) (lane l).a (lane n).a)
      (Splice.cut (lane l).a (lane n).a (R.φ i).val +
        (e.val:Word ((lane n).a-(lane l).a)))

lemma fill_size (h : Near l n) (R : Shell l j) (i : Tags j) :
    (fills R n i).card ≤ 2*2^((lane n).a-(lane l).a) := by
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _e : Fin 2, 2^((lane n).a-(lane l).a))
  · apply sum_le_sum
    intro e _
    rw [slide_card]
    exact dyed_size _ _ (low_edge _) (low_edge _) (low_mono h.2.le)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

lemma fill_mem (hn : Mature n) (h : Near l n) {i : Tags j}
    (hy : (y:Word l) ∈ R.layer (fabric l) i) :
    Splice.cut (lane l).a (lane n).a y ∈ fills R n i := by
  obtain ⟨e,he⟩ := R.piece (fabric l) hy (hn.crossing h.1)
    (fun _ hw => dyed_trim le_rfl (low_edge l) (hn.crossing h.1) hw)
  exact mem_biUnion.mpr ⟨e,mem_univ _,mem_slide.mpr (by rw [sub_add_eq_sub_sub];exact he)⟩

def fill (n : ℕ) (w : Word (lane l).width)
    (q : Word ((lane n).a-(lane l).a) × ℕ) :=
  Splice.join (lane n).width
    (Splice.join (lane n).a ((lane l).low w) q.1)
    (Splice.join (n-(lane n).b) ((lane l).endAt (lane n).b w) (q.2:Word (n-l)))

lemma fill_eq (h : Near l n) (y : ℕ) :
    fill (l := l) n ((lane l).front y)
      (Splice.cut (lane l).a (lane n).a y, y/4^l) = (lane n).front y := by
  have he : Splice.join (lane n).a (y:Word (lane l).a)
      (Splice.cut (lane l).a (lane n).a y) = (y:Word (lane n).a) := by
    have hh := cut_join (Nat.zero_le _) (low_mono h.2.le) y
    rw [cut_zero,cut_zero] at hh
    exact hh
  dsimp only [fill]
  rw [Lane.low_val, he, (lane l).end_val (high_mono h.2.le) h.1.le]
  exact congrArg (Splice.join (lane n).width (y:Word (lane n).a))
    (cut_join h.1.le h.2.le y)


lemma partners_single (hn : Mature n) (h : Near l n) (hr : Licensed R L) (t : ℕ) :
    (partners R n t).card ≤ (8*L*j*2^((lane l).a+(l-(lane n).b))) *
      (2*2^((lane n).a-(lane l).a)*17) := by
  let G (q : Tags j × Word (lane l).width) :=
    ((fills R n q.1) ×ˢ range 17).image (fill (l := l) n q.2)
  apply le_trans _ (Nat.mul_le_mul_right _ (group_size h hr t))
  apply by_bound _ _ _ G
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hv⟩ := mem_filter.mp hy
    obtain ⟨hb,hw⟩ := mem_shell.mp hs
    obtain ⟨i,hi⟩ := (R.store_mem _).mp hw
    refine ⟨(i,_),group_mem h hi hv,mem_image.mpr ⟨(_,y/4^l),?_,fill_eq h y⟩⟩
    exact mem_product.mpr ⟨fill_mem hn h hi,mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hb.2)⟩
  intro q _
  apply card_image_le.trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (fill_size h _ _)

lemma partner_cost (hn : Mature n) (h : Near l n) (hr : Sealed R L) (t : ℕ) :
    (partners R n t).card ≤ 272*L*purse n^3 * 2^((lane n).width-(n-l)) := by
  rcases hr with rfl|hr
  · simp [partners, shadow, shell]
  have hu := hr.few.trans (Nat.pow_le_pow_left (purse_mono h.2.le) 3)
  have he : (lane l).a+(l-(lane n).b) + ((lane n).a-(lane l).a) =
      (lane n).width-(n-l) := by
    have hh : (lane l).a ≤ (lane n).a := low_mono h.2.le
    have := h.1
    have := h.2
    unfold Lane.width
    omega
  apply (partners_single hn h hr t).trans
  rw [← he,pow_add 2 ((lane l).a+(l-(lane n).b)) ((lane n).a-(lane l).a)]
  calc
    _ = 272*L*j*(2^((lane l).a+(l-(lane n).b)) * 2^((lane n).a-(lane l).a)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)

end Erdos749.Jetty
