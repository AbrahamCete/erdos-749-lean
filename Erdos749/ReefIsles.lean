import Erdos749.ReefBallast

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

abbrev Register (t n : ℕ) := Fin n ≃ (↑t.divisors : Type)
variable (e : Register t n)
def island (j : ℕ) := univ.filter fun i => (e i).val ∣ j
def inlet (k : ℕ) := univ.filter fun i => k*(e i).val ≤ t
def reef (k : ℕ) := univ \ inlet e k
def Small (k : ℕ) (I : Finset (Fin n)) :=
  ∃ j, 0 < j ∧ j ∣ t ∧ k*j ≤ t ∧ I = island e j

include e in
lemma number : n ≤ 2*t := by
  have he := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_coe] at he
  have := Nat.card_divisors_le_self t
  omega

lemma frequency (i : Fin n) : (e i).val ∣ t := (Nat.mem_divisors.mp (e i).property).1
lemma active (ht : 0 < t) (i : Fin n) : 0 < (e i).val :=
  Nat.pos_of_dvd_of_pos (frequency e i) ht

lemma includes {i : Fin n} {j : ℕ} : i ∈ island e j ↔ (e i).val ∣ j := by
  simp [island]

lemma reef_size (ht : 0 < t) (k : ℕ) : (reef e k).card ≤ k := by
  apply le_trans _ (card_range k).le
  apply card_le_card_of_injOn (fun i => t / (e i).val)
  · intro i hi
    have hu := (mem_sdiff.mp hi).2
    simp [inlet] at hu
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (active e ht i)).mpr hu)
  · intro i _ j _ he
    change t / (e i).val = t / (e j).val at he
    have hy : (t / (e i).val) * (e i).val = (t / (e i).val) * (e j).val := by
      conv_rhs => rw [he]
      rw [Nat.div_mul_cancel (frequency ..),Nat.div_mul_cancel (frequency ..)]
    apply e.injective
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left
      (Nat.div_pos (Nat.le_of_dvd ht (frequency ..)) (active e ht i)) hy)

lemma islands (ht : 0 < t) (k : ℕ) : Balanced (Small e k) (inlet e k) := by
  refine signed (fun i => (e i).val) (fun i => island e (e i).val)
    (fun i => (includes ..).mpr dvd_rfl) ?_ (inlet e k) ?_ ?_ _ (Subset.refl _)
  · intro i j hj hn
    exact lt_of_le_of_ne (Nat.le_of_dvd (active e ht i) ((includes ..).mp hj))
      (fun he => hn (e.injective (Subtype.ext he)))
  · intro i hi j hj
    exact mem_filter.mpr ⟨mem_univ _,(Nat.mul_le_mul_left k
      (Nat.le_of_dvd (active e ht i) ((includes ..).mp hj))).trans (mem_filter.mp hi).2⟩
  · intro i hi
    exact ⟨_,active e ht i,frequency e i,(mem_filter.mp hi).2,rfl⟩

theorem signed_layouts (ht : 0 < t) (k : ℕ) :
    ∃ L D : Layout n, Bill (Small e k) L ∧ Bill (Small e k) D ∧
      census (L++[reef e k]) = census (univ::D) := by
  obtain ⟨L,D,hL,hD,he⟩ := islands e ht k
  refine ⟨L,D,hL,hD,?_⟩
  ext i
  rw [census_append,census_cnt,census_cnt,he]
  by_cases hi : i ∈ inlet e k <;> simp [reef,hi,census]

end Erdos749.Reef
