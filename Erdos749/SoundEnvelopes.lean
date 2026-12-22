import Erdos749.SoundCanvasSum

/-! One bound per label pair, uniform in the separate rotations. Taking
the supremum here, after the sum over all lower levels, is essential. -/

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

set_option maxRecDepth 8192

def ticket (S : WordSet I) (L : Finset I) (h u t : ℕ) (Z : Chart I)
    (i j : I) (o : ℕ) :=
  (swatch S L h u t Z (smallChart I o) i j).image fun z => z.1.2.2

def maximum (S : WordSet I) (L : Finset I) (h u t : ℕ) (Z : Chart I) (i j : I) :=
  (range (2^u)).sup fun o => #(ticket S L h u t Z i j o)

lemma ticket_le {o : ℕ} (h₀ : o < 2^u) :
    #(ticket S L h u t Z i j o) ≤ maximum S L h u t Z i j :=
  le_sup (f:=fun a => #(ticket S L h u t Z i j a)) (mem_range.mpr h₀)

lemma ticket_sub (S : WordSet I) (L : Finset I) (h u t : ℕ) (Z O : Chart I) (i j : I) :
    #(ticket S L h u t Z i j (O i j)) ≤ #(swatch S L h u t Z O i j) := by
  apply card_image_le.trans
  apply card_le_card
  rintro ⟨x,y⟩ hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hi,hj⟩ := Prod.mk.inj he
  change x.2.1 = i at hi
  change y.2.1 = j at hj
  subst i j
  refine mem_filter.mpr ⟨?_,he⟩
  unfold patch at hz ⊢
  obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
  refine mem_biUnion.mpr ⟨p,hp,?_⟩
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  obtain ⟨hz,hx,hy⟩ := use_arrow.mp hz
  refine mem_filter.mpr ⟨use_arrow.mpr ⟨?_,hx,hy⟩,?_⟩
  · simp only [mem_plot,figure,smallChart] at hz
    simp only [mem_plot,figure]
    exact hz
  · exact ht

theorem Chosen.collect (s : Chosen S L e h C U) (c : Canvas L e h)
    (hu : u ≤ h) (ht : t < 2^(u+8)) (hz : ∀ k < 3, amended h k Z ∈ C) :
    ∑ i ∈ L, ∑ j ∈ L, maximum S L h u t Z i j ≤ linePrice e := by
  have hw : ∀ i j, ∃ o < 2^u, maximum S L h u t Z i j ≤ #(ticket S L h u t Z i j o) := by
    intro i j
    obtain ⟨o,ho,hs⟩ := exists_max_image (range (2^u))
      (fun o => #(ticket S L h u t Z i j o)) (nonempty_range_iff.mpr (by positivity))
    exact ⟨o,mem_range.mp ho,Finset.sup_le hs⟩
  choose O ho he using hw
  refine le_trans ?_ (s.swatches c hu ht hz ho)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    (he i j).trans (ticket_sub S L h u t Z O i j)

variable {o p b' z z' : ℕ}

lemma ticket_hit (hi : i ∈ L) (hj : j ∈ L) (hr : r < 67) (hk : k < 3)
    (hv : v ≤ u) (hx : b ∈ ink S h u i) (hy : b' ∈ ink S h v j)
    (hl : o + 8*2^v ≤ b + r*span h u) (hh : b + r*span h u < o + 65*2^v)
    (hm : b + b' + t ≡ Z i j + k*(2^h-1) [MOD 2^v]) :
    b ∈ ticket S L h u t Z i j o := by
  have hh' := patch_mem (O:=smallChart I o) (Z:=Z) hr hk hi hj hv hx hy hl hh hm
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hh',rfl⟩,rfl⟩

theorem partial_ticket (hi : i ∈ L) (hj : j ∈ L) (hu : u ≤ h) (hv : v ≤ u) (hv' : v < h)
    (hx : b ∈ ink S h u i) (hy : b' ∈ ink S h v j)
    (hz : z < 2^h-1) (hz' : z' < 2^h-1) (hf : z+z' ≡ Z i j [MOD 2^h-1])
    (hf' : Z i j < 2^h-1) (hp : 8 ≤ p) (hp' : p ≤ 64)
    (ht : turn (span h u) z b + (turn (2^v) z' b' + p*2^v) = t) :
    b ∈ ticket S L h u t Z i j (turn (span h u) z (t%span h u)) := by
  have hb := (mem_slice.mp hx).1
  have hb' : b' < 2^v := (mem_slice.mp hy).1.trans_le (span_le ..)
  obtain ⟨k,hk,hz''⟩ := prescribed hu hv hb hb' hz hz' hf hf' ht
  obtain ⟨r,hr,he⟩ := lift_align hb (partial_size hv hv' hu) ht hp'
  have := turn_lt (Nat.two_pow_pos v) z' b'
  have := Nat.mul_le_mul_right (2^v) hp
  have := Nat.mul_le_mul_right (2^v) hp'
  exact ticket_hit hi hj hr hk hv hx hy (by omega) (by omega) hz''

theorem whole_ticket (hi : i ∈ L) (hj : j ∈ L)
    (hx : b ∈ ink S h h i) (hy : b' ∈ ink S h h j)
    (hz : b+b' ≡ Z i j [MOD 2^h-1]) (hf' : Z i j < 2^h-1) :
    b ∈ ticket S L h h 0 Z i j 0 := by
  have hb := (mem_slice.mp hx).1
  have hb' := (mem_slice.mp hy).1
  rw [span_full] at hb hb'
  have he := Nat.mod_add_div (b+b') (2^h-1)
  rw [hz,Nat.mod_eq_of_lt hf',mul_comm (2^h-1)] at he
  have hk : (b+b')/(2^h-1) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  apply ticket_hit hi hj (by decide : 16 < 67) hk le_rfl hx hy
  · rw [span_full]; omega
  · rw [span_full]; omega
  · rw [add_zero,he]

end Erdos749.Sound
