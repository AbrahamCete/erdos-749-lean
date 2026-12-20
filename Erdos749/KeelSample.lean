import Erdos749.KeelOffice

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {D : Lane n} {Ω I : Type} [Fintype Ω] {b₀ u₀ : ℝ} {f : Ω → Finset (Word D.width)}

abbrev sample (D : Lane n) (f : Ω → Finset (Word D.width)) (w : Tags k → Ω) : Packet D k :=
  ⟨f ∘ w,fun _ => 0⟩

lemma layer_law [Fintype I] [Nonempty I] {X : (Tags k → Ω) → ℝ}
    (hb : 0 < b₀) (Y : Tags k → I → Ω → ℝ)
    (hy : ∀ i j, Light (Y i j) b₀ u₀)
    (h : ∀ w, 0 ≤ X w ∧ X w ≤ ∑ i, ∑ j, Y i j (w i))
    (hn : ∀ i j x, 0 ≤ Y i j x) :
    Light X (Fintype.card I*b₀) (2*k*(Fintype.card I*u₀)) := by
  have ht := independent (ι := Tags k) (fun i w => ∑ j, Y i j w)
    (fun _ => (Fintype.card I:ℝ)*u₀)
    (fun i => cover_law hb (Y i) (hy i)
      (fun w => ⟨sum_nonneg (fun j _ => hn i j w),le_rfl⟩))
  rw [sum_const, nsmul_eq_mul, card_univ, show Fintype.card (Tags k) = 2*k by simp [Tags],
    Nat.cast_mul, Nat.cast_ofNat] at ht
  exact smaller (by positivity) (Loom.change_fintype ht) (fun w => (h w).2)

lemma query_light (hb : 0 < b₀) {W : Finset (Word D.width)}
    (h : ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ u₀)
    (t : Word D.width) :
    Light (fun w : Tags k → Ω => ((sample D f w).query W t).card)
      (4*b₀) (2*k*(4*u₀)) := by
  let Y (_i : Tags k) (e : Ports) (w : Ω) : ℝ :=
    mixed W (f w) (t - (D.front (0:Word n).val + D.offset e))
  have he : (Fintype.card Ports : ℝ) = 4 := by rw [port_card]; norm_num
  rw [← he]
  apply layer_law hb Y (fun _ _ => h _)
  · intro w
    refine ⟨by positivity,?_⟩
    dsimp only [Y]
    simp only [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((sample D f w).query_size W t)
  intro i j x
  exact Nat.cast_nonneg _

lemma batch_light [Fintype I] [Nonempty I] (hb : 0 < b₀) {W : Finset (Word D.width)}
    (h : ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ u₀)
    (t : I → Word D.width) :
    Light (fun w : Tags k → Ω => ((sample D f w).batch W t).card)
      (Fintype.card I*(4*b₀)) (Fintype.card I*(2*k*(4*u₀))) := by
  apply cover_law (by positivity)
    (fun i w => (((sample D f w).query W (t i)).card:ℝ)) (fun i => query_light hb h _)
  intro w
  refine ⟨by positivity,?_⟩
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (card_biUnion_le ..)

lemma scan_light (hb : 0 < b₀) {Y : Finset (Word (n-b))}
    (h : ∀ t, Light (fun i => (mixed (probe D b Y) (f i) t : ℝ)) b₀ u₀)
    (U V : ℕ) :
    Light (fun w : Tags k → Ω => (scan (sample D f w) b Y U V).card)
      (32*b₀) (64*k*u₀) := by
  have ht := batch_light (k := k) hb h (calls D b U V)
  rw [Fintype.card_prod, port_card, Fintype.card_fin] at ht
  push_cast at ht
  rw [show 32*b₀ = 8*(4*b₀) by ring, show 64*k*u₀ = 8*(2*k*(4*u₀)) by ring]
  exact ht

variable {B : ℝ} {W : Finset (Word D.width)}

lemma price_law (hd : Scale D k B) (hL : Fee b₀ B L) (hb : 0 < b₀) (hB : 0 < B)
    (hw : W.card ≤ 2^(D.width+D.bump))
    (h : ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand D.width W))
    (t : Word D.width) :
    Safe (fun w : Tags k → Ω => ((sample D f w).query W t).card ≤ Splice.quota D L k W)
      (exp (-20*D.width)) := by
  have hu := query_light (k := k) hb h t
  unfold Splice.quota
  split
  · rename_i he
    exact (small_price hd hL hb hB he hu).mono (fun _ hw => Nat.cast_le.mp hw)
  · exact (large_price hd hL hb hB hw hu).mono (fun _ ht => by exact_mod_cast ht)

theorem routine (hd : Scale D k B) (hL : Fee b₀ B L) (hb : 0 < b₀) (hB : 0 < B)
    {A : Finset (Finset (Word D.width))} (ha : Routine D A)
    (h : ∀ W ∈ A, ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand D.width W)) :
    Safe (fun w : Tags k → Ω => Regular (sample D f w) A L) (1/8) := by
  let T := A ×ˢ (univ : Finset (Word D.width))
  have hs : T.card ≤ 2^(12*D.width) := by
    unfold T
    rw [card_product, card_univ, word_card]
    refine (Nat.mul_le_mul_right _ ha.number).trans ?_
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he := exponential_menu hd.width_pos T (menu_bound T hs)
    (fun p w => ((sample D f w).query p.1 p.2).card ≤ Splice.quota D L k p.1)
    (fun p hp => price_law hd hL hb hB (ha.size p.1 (mem_product.mp hp).1)
      (h p.1 (mem_product.mp hp).1) p.2)
  exact he.mono (fun _ hw W hW t => hw (W,t) (mem_product.mpr ⟨hW,mem_univ t⟩))

end Erdos749.Keel
