import Erdos749.PackedDigit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Packed

open Erdos749.Packets Erdos749.FiniteTest

def code : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< (13*x)) + code xs

lemma code_eq {xs : List ℕ} (h : xs.Nodup) :
    code xs = ∑ i ∈ xs.toFinset, (8192:ℕ)^i := by
  rw [List.sum_toFinset _ h]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [code, shift, ih (List.nodup_cons.mp h).2, List.map_cons, List.sum_cons]

lemma square {N : ℕ} {F : Finset ℕ} (h : F ⊆ range N) :
    (∑ i ∈ F, (8192:ℕ)^i)^2 = digits (2*N) (ways F F) := by
  have hh : ∀ t ∈ F ×ˢ F, total t ∈ range (2*N) := by
    intro t ht
    obtain ⟨hl,hr⟩ := mem_product.mp ht
    exact support_range h (mem_support.mpr ⟨_,hl,_,hr,rfl⟩)
  calc
    _ = ∑ t ∈ F ×ˢ F, (8192:ℕ) ^ total t := by
      rw [sq, sum_product, sum_mul]
      simp only [total, pow_add, mul_sum]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hh, digits]
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ _t ∈ solutions F F i, (8192:ℕ)^i := by
          apply sum_congr rfl
          intro t ht
          rw [(mem_filter.mp ht).2]
        _ = _ := by rw [sum_const, smul_eq_mul, ways]

lemma single {N : ℕ} {F : Finset ℕ} (h : F ⊆ range N) :
    ∑ i ∈ F, (8192:ℕ)^i =
      digits N (fun i => if i ∈ F then 1 else 0) := by
  rw [digits]
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  congr 1
  ext i
  exact (mem_filter.trans (and_iff_right_of_imp (fun hi => h hi))).symm

def capped (N M C : ℕ) (xs : List ℕ) : Prop :=
  (code xs ^ 2 + (4095-C) * ones (2*M)) &&& mask N = 0

def covered (N : ℕ) (xs ys : List ℕ) : Prop :=
  (code xs ^ 2 + code ys + 4095 * ones (2*N)) &&& mask N = mask N

lemma upper {N M C : ℕ} {xs : List ℕ} (hd : xs.Nodup)
    (hx : xs.toFinset ⊆ range M) (hs : xs.toFinset.card ≤ 4095)
    (hN : N ≤ 2*M) (hc : capped N M C xs) {n : ℕ} (hn : n < N) :
    ways xs.toFinset xs.toFinset n ≤ C := by
  rw [capped, code_eq hd, square hx, flat, digits_add] at hc
  have h := dark (fun i _ => by
    have := (ways_card_left xs.toFinset xs.toFinset i).trans hs
    omega) hN hc hn
  omega

lemma lower {N : ℕ} {xs ys : List ℕ} (hd : xs.Nodup) (he : ys.Nodup)
    (hx : xs.toFinset ⊆ range N) (hy : ys.toFinset ⊆ range N)
    (hs : xs.toFinset.card ≤ 4095) (hc : covered N xs ys)
    {n : ℕ} (hn : n ≤ N) :
    holes xs.toFinset n ⊆ ys.toFinset.filter (· < n) := by
  have hy' : ys.toFinset ⊆ range (2*N) := hy.trans (range_mono (by omega))
  rw [covered, code_eq hd, square hx, code_eq he, single hy', flat,
    digits_add, digits_add] at hc
  intro i hi
  obtain ⟨hi,hole⟩ := mem_sdiff.mp hi
  have hil := mem_range.mp hi
  refine mem_filter.mpr ⟨?_,hil⟩
  have hf := light (fun j _ => by
    have := (ways_card_left xs.toFinset xs.toFinset j).trans hs
    split <;> omega) (by omega : N ≤ 2*N) hc (show i < N by omega)
  by_contra hb
  have hp : 0 < (solutions xs.toFinset xs.toFinset i).card := by
    simp only [hb, ↓reduceIte,ways] at hf
    omega
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨⟨hl,hr⟩,ht⟩ := mem_solutions.mp hp
  exact hole (mem_support.mpr ⟨_,hl,_,hr,ht⟩)

end Erdos749.Packed
