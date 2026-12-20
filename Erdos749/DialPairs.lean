import Erdos749.DialArc

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}

abbrev Pair := ℕ × ℕ

def unitBox (M : ℕ) := Icc 1 M

lemma box_size (M : ℕ) : (unitBox M).card = M := by simp [unitBox]

def ratios (M : ℕ) :=
  ((unitBox M) ×ˢ (unitBox M)).filter fun k : Pair => Nat.Coprime k.1 k.2

variable {α β : Pair}

lemma factors (h : α ∈ ratios M) :
    (1 ≤ α.1 ∧ α.1 ≤ M) ∧ (1 ≤ α.2 ∧ α.2 ≤ M) ∧ α.1.Coprime α.2 := by
  obtain ⟨hb,hc⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_product.mp hb
  exact ⟨mem_Icc.mp h1,mem_Icc.mp h2,hc⟩

lemma swap_mem (h : α ∈ ratios M) : α.swap ∈ ratios M := by
  obtain ⟨ha,hb,hc⟩ := factors h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hb,mem_Icc.mpr ha⟩,hc.symm⟩

lemma unique (ha : α ∈ ratios M) (hb : β ∈ ratios M)
    (he : α.1 * β.2 = β.1 * α.2) : α = β := by
  obtain ⟨ha,_,hc⟩ := factors ha
  obtain ⟨_,_,hd⟩ := factors hb
  have hh : α.1 = β.1 := Nat.dvd_antisymm
    (hc.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ β.2))
    (hd.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ α.2))
  rw [← hh] at he
  exact Prod.ext hh (Nat.eq_of_mul_eq_mul_left ha.1 he.symm)

def crowd (M d : ℕ) := (unitBox (M/d)).image fun x => x*d

lemma crowd_cost (M i : ℕ) :
    (((crowd M (i+2) ×ˢ crowd M (i+2)).card:ℕ):ℝ) ≤
      (M:ℝ)^2 * (1/((i:ℝ)+2)^2) := by
  have hh : (crowd M (i+2)).card ≤ M/(i+2) := card_image_le.trans (box_size _).le
  have hv := (Nat.mul_le_mul_right (i+2) hh).trans (Nat.div_mul_le_self ..)
  have he : (((crowd M (i+2)).card:ℝ) * (i+2)) ≤ M := by exact_mod_cast hv
  rw [card_product,Nat.cast_mul]
  have hu := pow_le_pow_left₀ (by positivity) he 2
  rw [← sq, mul_one_div,le_div_iff₀ (by positivity),← mul_pow]
  exact hu

lemma reciprocal (n : ℕ) :
    ∑ i ∈ range n, 1 / (((i:ℝ)+2)^2) ≤ 3/4 := by
  let f (i : ℕ) := 3/2/((i:ℝ)+2)
  have he (i : ℕ) : 1/(((i:ℝ)+2)^2) ≤ f i - f (i+1) := by
    unfold f
    push_cast
    field_simp
    linarith
  apply (sum_le_sum (s := range n) (fun i _ => he i)).trans
  rw [sum_range_sub']
  unfold f
  norm_num
  have : 0 ≤ (3:ℝ)/2/(n+2) := by positivity
  linarith

lemma crowded (ha : a ∈ unitBox M) (hd : d ∣ a) : a ∈ crowd M d := by
  obtain ⟨ha,hm⟩ := mem_Icc.mp ha
  obtain ⟨b,hb⟩ := hd
  have hp : 0 < d := Nat.pos_of_dvd_of_pos ⟨_,hb⟩ ha
  have hh : b*d = a := by rw [mul_comm,hb]
  exact mem_image.mpr ⟨b,mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (fun he => by simp [he] at hb;omega),
      (Nat.le_div_iff_mul_le hp).mpr (hh.le.trans hm)⟩,hh⟩

lemma coprime_count (M : ℕ) : M^2 ≤ 4*(ratios M).card := by
  let bad (i : ℕ) := crowd M (i+2) ×ˢ crowd M (i+2)
  have hs : unitBox M ×ˢ unitBox M ⊆ ratios M ∪ (range M).biUnion bad := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    by_cases hc : a.Coprime b
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
    have hm : 1 ≤ a ∧ a ≤ M := mem_Icc.mp ha
    have hg := Nat.gcd_pos_of_pos_left b hm.1
    have hv := Nat.gcd_le_left b hm.1
    unfold Nat.Coprime at hc
    obtain ⟨i,hi,he⟩ : ∃ i < M, a.gcd b = i+2 := ⟨a.gcd b-2,by omega,by omega⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,
      mem_product.mpr ⟨crowded ha (he ▸ Nat.gcd_dvd_left a b),
        crowded hb (he ▸ Nat.gcd_dvd_right a b)⟩⟩)
  have hh := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [card_product,box_size] at hh
  have he : ∑ i ∈ range M, ((bad i).card:ℝ) ≤ (M:ℝ)^2 * (3/4) := by
    apply (sum_le_sum (s:=range M) (fun i _ => crowd_cost M i)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (reciprocal M) (by positivity)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_mul] at ht
  exact_mod_cast (show (M:ℝ)^2 ≤ 4*(ratios M).card by linarith)

lemma ratios_size (M : ℕ) : (ratios M).card ≤ M^2 := by
  exact (card_filter_le ..).trans (by rw [card_product,box_size,sq])

end Erdos749.Dial
