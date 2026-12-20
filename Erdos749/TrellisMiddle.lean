import Erdos749.TrellisReflect
import Erdos749.TrellisTilt

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Function
variable {A B V : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
  {p : ℕ} {s : Finset V} {D : Finset A} {T : Finset B} {F : V → A} {H : V → B}

def narrow (p : ℕ) (s : Finset V) (F : V → A) (D : Finset A) (t : A) :=
  hits s (back F t) D ≤ 6 * quota p s / (p : ℝ)^1375

lemma middle_cost (hp : 9 ≤ p) (hB : Fintype.card B = p^1250)
    (hD : D.card ≤ p^750) (hT : T.card = p^625)
    (hf : Prefix p s F) (hr : ∀ a, (cell s F a).card ≤ p^1060)
    (H : V → B) (t : A × B) :
    Safe (fun w : A → B =>
      narrow p s (fun x => (F x,H x)) (attachRows D T w) t) (1/(p : ℝ)^20002) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 9) hp)
  apply coarse_cost hp
  change Light (fun w => hits s (fun x => (back F t.1 x,back H t.2 x)) (attachRows D T w))
    _ _
  apply Light.weaken (rows_light (by positivity) ?_) (by positivity)
  · rw [hB, hT, Nat.cast_pow, Nat.cast_pow]
    exact fraction hp0 750 625 _ _ (hf.back_bound D t.1 hD)
  · intro a b
    apply load_gain.trans
    unfold loadAt
    rw [back_cell]
    exact_mod_cast hr _

set_option exponentiation.threshold 21000 in
theorem middle (hp : 9 ≤ p) (hA : Fintype.card A = p^1500)
    (hB : Fintype.card B = p^1250) (hD : D.card ≤ p^750) (hT : T.card = p^625)
    (S : Finset (Finset V)) (hS : S.card ≤ p^15001)
    (hf : ∀ s ∈ S, Prefix p s F) (hr : ∀ s ∈ S, ∀ a, (cell s F a).card ≤ p^1060)
    (H : V → B) :
    ∃ w : A → B, ∀ s ∈ S, ∀ t,
      narrow p s (fun x => (F x,H x)) (attachRows D T w) t := by
  let L := S ×ˢ (univ : Finset (A × B))
  have hp1 := le_trans (by decide : 1 ≤ 9) hp
  have hL : L.card ≤ p^20001 := by
    rw [show L = _ from rfl, card_product, card_univ, Fintype.card_prod, hA, hB]
    refine (Nat.mul_le_mul_right _ hS).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hp1 (by decide)
  have he := safe_family hp1 L hL (fun st (w : A → B) =>
    narrow p st.1 (fun x => (F x,H x)) (attachRows D T w) st.2) (fun st h =>
      middle_cost hp hB hD hT (hf _ (mem_product.mp h).1) (hr _ (mem_product.mp h).1) H st.2)
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨w, hw⟩ := he.choose (by rw [div_lt_iff₀ (by linarith)]; linarith)
  exact ⟨w, fun s hs t => hw (s,t) (mem_product.mpr ⟨hs, mem_univ _⟩)⟩

end Erdos749.Trellis
