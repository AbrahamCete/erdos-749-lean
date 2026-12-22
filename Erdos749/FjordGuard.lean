import Erdos749.FjordHit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Each low residue carries an independent shift, but the *same* shift
is used for every offset in a given band. -/

variable {H : ℕ} {S : Finset ℕ} {E : Finset (Word a)}

abbrev Shifts (a h : ℕ) := Word a → Fin (4^h)

def roll (w : Shifts a h) (p : Word a) := (w p).val

lemma one_light (hS : Tile H v S) (hH : 1 ≤ H) (h k : ℕ) :
    Light (fun r : Fin (4^h) => tick (∃ x ∈ S, x+r.val=k)) 1 (2*(H:ℝ)/2^h) := by
  apply (bounded_light (by norm_num : (0:ℝ) < 1)
    (fun r => ⟨tick_nonneg _,by unfold tick; split <;> simp⟩)).weaken (by norm_num)
  change prob (fun r : Fin (4^h) => ∃ x ∈ S, x+r.val=k) ≤ _
  rw [prob_count,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  have he : 2*(H:ℝ)/2^h * 4^h = 2*H*2^h := by
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [he]
  have hx := few_shifts hS hH h k
  norm_cast
  refine le_trans (le_of_eq ?_) hx
  congr 1
  ext; simp only [mem_filter]

lemma hit_light (hS : Tile H v S) (hH : 1 ≤ H) (E : Finset (Word a)) (h k : ℕ) :
    Light (fun w : Shifts a h => ((hits E S (roll w) k).card : ℝ))
      1 (E.card * (2*(H:ℝ)/2^h)) := by
  let f (p : Word a) (r : Fin (4^h)) :=
    if p ∈ E then tick (∃ x ∈ S, x+r.val=k) else 0
  let m (p : Word a) := if p ∈ E then 2*(H:ℝ)/2^h else 0
  have hf (p : Word a) : Light (f p) 1 (m p) := by
    by_cases hp : p ∈ E
    · simpa only [f,m,hp,ite_true] using one_light hS hH h k
    · simp [f,m,hp,Light]
  have hz (w : Shifts a h) : (∑ p, f p (w p)) = ((hits E S (roll w) k).card : ℝ) := by
    simp only [f,Fintype.sum_extend_by_zero,tick_sum,hits,roll]
    congr 3
  have hm : (∑ p, m p) = E.card * (2*(H:ℝ)/2^h) := by
    simp only [m,Fintype.sum_extend_by_zero,sum_const,nsmul_eq_mul]
  have hi := independent f m hf
  simp only [hz,hm] at hi
  convert hi using 1

def budget (C H : ℕ) := 4 * (C*reserve H) * H

lemma budget_large (hH : 1 ≤ H) : C*reserve H ≤ budget C H :=
  (show C*reserve H ≤ 4*(C*reserve H) by omega).trans (Nat.le_mul_of_pos_right _ hH)

lemma hit_gate (hH : 1 ≤ H) (hC : 1 ≤ C) (h : ℕ)
    (he : E.card ≤ C*reserve H*toll a (band a)) :
    Gate (pot a) 1 (E.card * (2*(H:ℝ)/2^h)) (↑(400000*budget C H*toll a h : ℕ)) := by
  apply gate
  · have := (Nat.mul_pos hC (reserve_pos hH)).trans_le (budget_large hH)
    exact_mod_cast this
  rw [mul_left_comm,mul_div_cancel₀ _ (by positivity)]
  suffices E.card * (2*H) ≤ budget C H * (a+1) by exact_mod_cast this
  have he' := he.trans (Nat.mul_le_mul_left _ (toll_top ..))
  calc
    _ ≤ C*reserve H*(2*(a+1))*(2*H) := Nat.mul_le_mul_right _
      (he'.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by unfold budget; ring

/-- All offsets of a dyadic class, and all low and high targets, can use
one function of the low digit. This shared choice is needed by `within`. -/
theorem guard_one {G : Calendar} (hg : Ready H W G) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hW : W ≤ a) (j : ℕ) (E : Word a → Finset (Word a))
    (he : ∀ z, (E z).card ≤ C*reserve H*toll a (band a)) :
    ∃ σ : Word a → ℕ, (∀ p, σ p < 4^width j) ∧ ∀ v < W, band v = j →
      ∀ z, ∀ k < 72*4^a, (hits (E z) (G v) σ k).card ≤ 400000*budget C H*toll a (width j) := by
  let L : Finset ((ℕ × Word a) × ℕ) :=
    ((range W).filter fun v => band v = j) ×ˢ univ ×ˢ range (72*4^a) |>.image
      (fun z => ((z.1,z.2.1),z.2.2))
  have hl : L.card ≤ (pot a)^20001 := by
    refine card_image_le.trans (le_trans ?_ (pot_card a))
    rw [card_product,card_product,card_univ,word_card,card_range,mul_assoc (a+1)]
    exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans (by rw [card_range]; omega))
  let F (z : (ℕ × Word a) × ℕ) (w : Shifts a (width j)) : ℝ :=
    (hits (E z.1.2) (G z.1.1) (roll w) z.2).card
  let m (z : (ℕ × Word a) × ℕ) := (E z.1.2).card * (2*(H:ℝ)/2^width j)
  let r (_z : (ℕ × Word a) × ℕ) := (↑(400000*budget C H*toll a (width j) : ℕ) : ℝ)
  have hf (z) (hz : z ∈ L) : Light (F z) 1 (m z) := by
    obtain ⟨⟨v,u,k⟩,hmem,rfl⟩ := mem_image.mp hz
    have hv := mem_range.mp (mem_filter.mp (mem_product.mp hmem).1).1
    exact hit_light (hg v hv) hH _ _ _
  obtain ⟨w,hw⟩ := together (pot_large a) (by norm_num : (0:ℝ)<1) L hl F m r hf
    (fun z _ => hit_gate hH hC _ (he _))
  refine ⟨roll w,fun p => (w p).isLt,fun v hv hj z k hk => ?_⟩
  exact Nat.cast_le.mp (hw ((v,z),k) (mem_image.mpr ⟨(v,z,k),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hv,hj⟩,mem_product.mpr ⟨mem_univ _,mem_range.mpr hk⟩⟩,rfl⟩))

end Erdos749.Fjord
