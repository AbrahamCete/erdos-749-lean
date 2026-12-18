import Erdos749.DyadicCore

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

open Erdos749.Projection
variable {x : ℕ → ℕ} {S T : Finset ℕ} {a b i j m n : ℕ}

/-!
Choose one of h new primes per 2h slots. This gain is multiplicative
because the last chosen index can be recovered.
-/

variable {h t : ℕ}

lemma insert_read {i j : ℕ} (ht : t ≤ i) (ht' : t ≤ j)
    (hs : S ∈ stage x t) (hs' : T ∈ stage x t) (he : insert i S = insert j T) :
    i = j ∧ S = T := by
  have hh {V : Finset ℕ} (hv : V ∈ stage x t) : i ∉ V :=
    fun hi => (mem_range.mp ((mem_stage.mp hv).1 hi)).not_ge ht
  have hij := (mem_insert.mp (show i ∈ insert j T by rw [← he]; simp)).resolve_right (hh hs')
  subst j
  have := congrArg (fun U : Finset ℕ => U.erase i) he
  exact ⟨rfl,by simpa [hh hs,hh hs'] using this⟩

lemma stage_gain (ht : t+2*h ≤ n) (hu : ∀ i < n, x i ≤ 2^h) :
    h*(stage x t).card ≤ (stage x (t+2*h)).card := by
  let L := Ico (t+h) (t+2*h)
  have he : (L ×ˢ stage x t).card = h*(stage x t).card := by
    rw [card_product,show L.card = h by unfold L; rw [Nat.card_Ico]; omega]
  rw [← he]
  apply card_le_card_of_injOn (fun p : ℕ × Finset ℕ => insert p.1 p.2)
  · rintro ⟨i,S⟩ hp
    obtain ⟨hi,hs⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    dsimp only at h₁ h₂ hs
    refine stage_mono h₂ (schedule hs (by omega) ?_)
    exact (Nat.mul_le_mul_left _ (hu i (by omega))).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  intro p hp q hq he
  obtain ⟨hi,hs⟩ := mem_product.mp hp
  obtain ⟨hj,hs'⟩ := mem_product.mp hq
  have hh := insert_read ((Nat.le_add_right _ _).trans (mem_Ico.mp hi).1)
    ((Nat.le_add_right _ _).trans (mem_Ico.mp hj).1) hs hs' he
  exact Prod.ext hh.1 hh.2

theorem stage_count (hu : ∀ i < n, x i ≤ 2^h) (r : ℕ) (hr : r*(2*h) ≤ n) :
    h^r ≤ (stage x (r*(2*h))).card := by
  induction r with
  | zero => exact card_pos.mpr ⟨∅,stage_empty _ _⟩
  | succ r ih =>
    rw [Nat.succ_mul] at hr ⊢
    rw [pow_succ']
    exact (Nat.mul_le_mul_left h (ih (by omega))).trans (stage_gain hr hu)

theorem block_count (hx : Supply x) (hu : ∀ i < n, x i ≤ 2^h) :
    h^(n/(2*h)) ≤ ((levels (path x) 2 (n+1)).filter (fun u => 2^n ≤ u)).card := by
  have hr := Nat.div_mul_le_self n (2*h)
  exact (stage_count hu _ hr).trans ((card_le_card (stage_mono hr)).trans (shell_size hx n))

end Erdos749.Dyadic
