import Erdos749.TridentCost

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


variable {A B V Ω : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
  {s : Finset V} {D : Finset A} {T : Finset B} {F : V → A} {H : V → B}
  {c d k y : ℝ}

set_option exponentiation.threshold 21000

lemma middle_price (hp : 9 ≤ p) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hB : Fintype.card B = p^(r+r)) (hT : (T.card:ℝ) ≤ d*(p:ℝ)^r)
    (hf : fit p n c s F D) (hr : ∀ a, (cell s F a).card ≤ p^u)
    (hu : n+r+u+64 ≤ 2499) (H : V → B) (t : A × B) :
    Safe (fun w : A → B =>
      hits s (back (fun x => (F x,H x)) t) (attachRows D T w) ≤
        2*(3*(c*d))*Trellis.quota p s / (p:ℝ)^(n+r)) (1 / (p:ℝ)^20002) := by
  have hp0 := lt_of_lt_of_le (by decide : 0 < 9) hp
  apply tilt hp (one_le_mul_of_one_le_of_one_le hc hd) hu
  change Light (fun w => hits s (fun x => (back F t.1 x,back H t.2 x)) (attachRows D T w))
    _ _
  apply Light.weaken (rows_light (by positivity) ?_) (by positivity)
  · exact fitting hp0 hc hd hB hT hf _
  intro a b
  apply load_gain.trans
  rw [loadAt,back_cell]
  exact_mod_cast hr _

theorem middle (hp : 9 ≤ p) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hA : Fintype.card A = p^(n+n)) (hB : Fintype.card B = p^(r+r))
    (hT : (T.card:ℝ) ≤ d*(p:ℝ)^r) (S : Finset (Finset V)) (hS : S.card ≤ p^200)
    (hf : ∀ s ∈ S, fit p n c s F D) (hr : ∀ s ∈ S, ∀ a, (cell s F a).card ≤ p^u)
    (hu : n+r+u+64 ≤ 2499) (H : V → B) :
    ∃ w : A → B, ∀ s ∈ S, fit p (n+r) (3*(c*d)) s (fun x => (F x,H x)) (attachRows D T w) := by
  let L := S ×ˢ (univ : Finset (A × B))
  have hp1 := le_trans (by decide : 1 ≤ 9) hp
  have hL : L.card ≤ p^20001 := by
    rw [show L = _ from rfl,card_product,card_univ,Fintype.card_prod,hA,hB]
    refine (Nat.mul_le_mul_right _ hS).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hp1 (by omega)
  have he := safe_family hp1 L hL (fun st (w : A → B) =>
    hits st.1 (back (fun x => (F x,H x)) st.2) (attachRows D T w) ≤
      2*(3*(c*d))*Trellis.quota p st.1 / (p:ℝ)^(n+r)) (fun st h =>
      middle_price hp hc hd hB hT (hf _ (mem_product.mp h).1)
        (hr _ (mem_product.mp h).1) hu H st.2)
  have hp' : (9:ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨w, hw⟩ := he.choose (by rw [div_lt_iff₀ (by linarith)]; linarith)
  exact ⟨w, fun s hs t => hw (s,t) (mem_product.mpr ⟨hs, mem_univ _⟩)⟩

end Erdos749.Trident
