import Erdos749.SoundEnvelopes

/-! Any two suffixes or a suffix and a main word can meet at only a
small number of their selected letters, regardless of both rotations.
There is no requirement on a table of sums of rotations here. -/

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
variable {z z' b' : ℕ}

def retracted (S : WordSet I) (h u v : ℕ) (i j : I) (z z' t : ℕ) :=
  (ink S h u i).filter fun b => ∃ b' ∈ ink S h v j,
    turn (span h u) z b + turn (2^v) z' b' = t

def scrap (S : WordSet I) (u k r t f o : ℕ) (i j : I) :=
  (occupied (plot {i,j} u r (t%2^u) (smallChart I (f%2^u))
    (smallChart I o) (early u k)) S).image fun p => p.1.2.2

lemma scrap_hit (hv : v ≤ u) (hv' : v ∈ early u k)
    (hx : b ∈ ink S h u i) (hy : b' ∈ ink S h v j)
    {o f : ℕ} (hl : o + 8*2^v ≤ b + r) (hh : b + r < o + 65*2^v)
    (hm : b + b' + t ≡ f [MOD 2^v]) : b ∈ scrap S u k r t f o i j := by
  obtain ⟨hb,hs⟩ := mem_slice.mp hx
  obtain ⟨hb',hs'⟩ := mem_slice.mp hy
  exact mem_image.mpr ⟨((u,i,b),(v,j,b')),use_arrow.mpr ⟨mem_plot.mpr
    ⟨mem_stockade.mpr ⟨le_rfl,mem_insert_self ..,hb.trans_le (span_le ..)⟩,
     mem_stockade.mpr ⟨hv,mem_insert_of_mem (mem_singleton_self _),hb'.trans_le (span_le ..)⟩,
     rfl,hv',hl,hh.trans_le (by simp only [smallChart]; omega),reduced hm hv⟩,hs,hs'⟩,rfl⟩

lemma retract_union (hu : u ≤ h) (hv : v ≤ u) (hv' : v < h) (hw : v ∈ early u k)
    (hz : z < 2^h-1) (hz' : z' < 2^h-1) (i j : I) (t : ℕ) (S : WordSet I) :
    retracted S h u v i j z z' t ⊆ (boxes 67 3).biUnion fun p =>
      scrap S u k (p.1*span h u) (t+8*2^v) ((z+z')%(2^h-1)+p.2*(2^h-1))
        (turn (span h u) z ((t+8*2^v)%span h u)) i j := by
  intro b hb
  obtain ⟨hx,b',hy,ht⟩ := mem_filter.mp hb
  have hb₁ := (mem_slice.mp hx).1
  have hb₂ := (mem_slice.mp hy).1.trans_le (span_le ..)
  have he : turn (span h u) z b + (turn (2^v) z' b' + 8*2^v) = t+8*2^v := by omega
  obtain ⟨r,hr,hf⟩ := lift_align hb₁ (partial_size hv hv' hu) he (by decide)
  obtain ⟨d,hd,hz''⟩ := prescribed hu hv hb₁ hb₂ hz hz' (Nat.mod_modEq (z+z') _).symm
    (Nat.mod_lt _ (by omega)) he
  have := turn_lt (Nat.two_pow_pos v) z' b'
  exact mem_biUnion.mpr ⟨(r,d),mem_boxes.mpr ⟨hr,hd⟩,scrap_hit hv hw hx hy
    (by simp only; omega) (by simp only; omega) hz''⟩

def hemPrice (e : ℕ) := 67 * 3 * tailPrice e

theorem Separate.retract (s : Separate L h (tailPrice e) (tailArm e) S)
    (hi : i ∈ L) (hj : j ∈ L) (hu : u ≤ h) (hv : v ≤ u) (hv' : v < h)
    (hw : v < amp e) (hz : z < 2^h-1) (hz' : z' < 2^h-1) (t : ℕ) :
    #(retracted S h u v i j z z' t) ≤ hemPrice e := by
  have hh := retract_union hu hv hv' (tail_fits hv hw) hz hz' i j t S
  refine (card_le_card hh).trans ((card_biUnion_le_card_mul _ _ (tailPrice e) ?_).trans ?_)
  · rintro ⟨r,d⟩ hp
    obtain ⟨hr,_⟩ := mem_boxes.mp hp
    have hm : 0 < span h u := span_pos (by omega) _
    have hl := (turn_lt hm z ((t+8*2^v)%span h u)).trans_le ((span_le ..).trans (spin_room _))
    exact card_image_le.trans (s u hu i hi j hj _ (height_bound hr ..) _
      ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (spin_room _)) _
      ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (spin_room _)) _ hl)
  · rw [card_boxes,hemPrice]

end Erdos749.Sound
