import Erdos749.GlacierSnow

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

variable {C₀ : Families} {α : ℝ}

/-- The order, the recycling demand and both chronological demands
are at least √(log₂ n / r). An annulus ratio V whose Dth power is at
most n confines *the whole network*, not just its selected crossing. -/
def alpine (A : Set ℕ) (D r : ℕ) : Set ℕ :=
  {n | ∃ m V : ℕ, 1 ≤ m ∧ n ≤ snow m^r ∧ V^D ≤ n ∧
    n ∈ sites A V m (2^m) (snow m) m m m (snow m)}

lemma enters (hm : 1 ≤ m) (hu : u ≤ snow m) (hf : F = box (suffix A (snow m*snow m^p))
    (u*(snow m*snow m^p)*snow m^j))
    (hc : Core F (range (snow m^p)) (Separated (2^m) (snow m)) m (fringe F m m) m C₀)
    (hd : (j+2)*D ≤ p) :
    harvests F C₀ ⊆ box (alpine A D (p+j+3)) (snow m^(p+j+3)) := by
  let V := 2*u*snow m^j
  have ht := downhill hm
  have hv : V ≤ snow m^(j+2) := by
    rw [add_comm j 2,pow_add,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ht hu)
  have he : 2*(u*(snow m*snow m^p)*snow m^j) ≤ V*(snow m*snow m^p) :=
    le_of_eq (by unfold V; ring)
  have hs : V*(snow m*snow m^p) ≤ snow m^(p+j+3) := by
    refine (Nat.mul_le_mul_right _ hv).trans_eq ?_
    rw [show snow m*snow m^p=snow m^(p+1) by ring,← pow_add]
    ring_nf
  intro n hn
  obtain ⟨hl,hh⟩ := mem_box.mp (enter hf hc (by omega) he hn)
  have hl' := hl.trans_le (he.trans hs)
  obtain ⟨x,hx,y,_,he⟩ := mem_support.mp (mem_filter.mp hn).1
  have hx' : snow m * snow m^p ≤ x := (mem_box.mp (hf ▸ hx)).2.2
  have hw : V^D ≤ n := by
    refine (Nat.pow_le_pow_left hv D).trans ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) hd).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < snow m)).trans (by omega))
  exact mem_box.mpr ⟨hl',m,V,hm,hl'.le,hw,hh⟩

lemma atlas (hA : Reservoir A B α u η) (hu : 0 < u) (ha : 0 < α) (he : 0 < η) :
    ∃ j : ℕ, ∀ D p : ℕ, j+34 ≤ p → (j+2)*D ≤ p →
      ∀ᶠ m : ℕ in atTop,
        snow m^p ≤ (box (alpine A D (p+j+3)) (snow m^(p+j+3))).card := by
  obtain ⟨j,hj,hc⟩ := slope_choice ha (show 0 < η/(B^2+1) by positivity)
  obtain ⟨z,hz⟩ := eventually_atTop.mp hA
  refine ⟨j,fun D p hp hd => ?_⟩
  filter_upwards [eventually_ge_atTop u,eventually_ge_atTop z] with m hm hm'
  have hm₁ := hu.trans_le hm
  have hus : u ≤ snow m := hm.trans ((Nat.le_succ _).trans (above hm₁))
  have hs : z ≤ snow m^j := hm'.trans
    (((Nat.le_succ _).trans (above hm₁)).trans (Nat.le_pow hj))
  have ht := downhill hm₁
  have hq : 0 < snow m := by omega
  obtain ⟨hl,hss,h₀,hg⟩ := large_probe hm₁ hu hq (by positivity : 0 < snow m^j)
    (budget hm₁ hus hp)
  let F := box (suffix A (snow m*snow m^p)) (u*(snow m*snow m^p)*snow m^j)
  obtain ⟨hc₁,hc₂⟩ := hc m hm₁
  obtain ⟨C,hC,_,hb⟩ := hz _ hs _ hl _ hss h₀ _ _ _ (fringe F m m) _ _
    (separated_rule m (2^m) (snow m)) hm₁ (fringe_size F m m) hc₁ hg
  rw [card_range] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hc₂
  refine le_trans ?_ (card_le_card (enters hm₁ hus rfl hC hd))
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) * (B^2+1) by positivity)
  let Y := harvests F C
  have hw : 0 ≤ (m:ℝ) * Y.card := by positivity
  change _ ≤ (m:ℝ)*B^2*Y.card at hb
  change _ ≤ (m:ℝ)*(B^2+1)*Y.card
  linarith only [hb,hw,mul_le_mul_of_nonneg_right hc₂
    (by positivity : 0 ≤ (m:ℝ) * ↑(snow m ^ p:ℕ))]

end Erdos749.Glacier
