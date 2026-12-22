import Erdos749.AshRange

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
After discarding the thin rows, a retained coordinate has as many
letters as needed in every remaining row. The individual alphabets
need not agree, so selecting rows costs no binomial factor.
-/

variable {S : Finset ℕ}

def broad (p M d : ℕ) (S : Finset ℕ) :=
  S.filter (fun v => d ≤ (rack p M S (v%M)).card)

lemma letters (hn : N ∣ M) {y : ℕ} (hy : y ∈ broad p M d S) :
    ∃ r : Fin d → ℕ, (∀ i, r i ∈ S ∧ (r i : ZMod N) = y) ∧
      Function.Injective (fun i => (r i : ZMod p)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card ↥(rack p M S (y%M)) by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact (mem_filter.mp hy).2)
  choose r hr ht he using (fun i => rack_mem.mp (e i).2)
  refine ⟨r,fun i => ⟨hr i,(ZMod.natCast_eq_natCast_iff ..).mpr
    (Nat.ModEq.of_dvd hn (ht i))⟩,?_⟩
  intro i j hh
  apply e.injective
  apply Subtype.ext
  rw [← he,← he]
  exact (ZMod.natCast_eq_natCast_iff ..).mp hh

lemma three (hp : 0 < p) (hM : 0 < M) (hc : p.Coprime M) (d D : ℕ) :
    (tails (p*M) S).card ≤ 4*d*(tails M S).card ∨
    (tails (p*M) S).card ≤ 4*D*(tails M (broad p M d S)).card ∨
    (tails (p*M) S).card ≤ 4*p*(tails M (broad p M D S)).card := by
  let U := tails M (broad p M d S)
  let V := tails M (broad p M D S)
  have he (y) (hy : y ∈ tails M S) :
      (rack p M S y).card ≤ d + (if y ∈ U then D else 0) + if y ∈ V then p else 0 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    by_cases h : v%M ∈ V
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h))]
      exact ((card_le_card (rack_range hp)).trans_eq (card_range _)).trans (Nat.le_add_left ..)
    rw [ite_eq_right h,add_zero]
    split
    · by_contra! hh
      exact h (mem_image_of_mem _ (mem_filter.mpr ⟨hv,by omega⟩))
    rename_i hn
    by_contra! hh
    exact hn (mem_image_of_mem _ (mem_filter.mpr ⟨hv,by omega⟩))
  have hh := (tail_count hp hM hc).trans (sum_le_sum he)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hh
  have hh' (W : Finset ℕ) : ((tails M S).filter (· ∈ W)).card ≤ W.card :=
    card_le_card (fun _ hz => (mem_filter.mp hz).2)
  change _ ∨ _ ≤ 4*D*U.card ∨ _ ≤ 4*p*V.card
  by_contra! h
  linarith only [h.1,h.2.1,h.2.2,hh,Nat.mul_le_mul_right D (hh' U),
    Nat.mul_le_mul_right p (hh' V)]

end Erdos749.Ash
