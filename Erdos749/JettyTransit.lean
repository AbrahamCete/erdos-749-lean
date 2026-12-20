import Erdos749.JettyCharges

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

variable {b₀ B : ℝ}

lemma mixed_cost (F : Fleet K) (P : Shell n k) (z : Word n) :
    mixed (P.store (fabric n)) (history (state F) n) z ≤
      (far F P z).card + (near F P z).card := by
  apply le_trans _ (card_union_le _ _)
  let H := far F P z ∪ near F P z
  apply le_trans _ (card_image_le (s:=H) (f:=fun y => z-(y:Word n)))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hy⟩ := mem_meet.mp hx
  obtain ⟨y,hy,he⟩ := mem_history.mp hy
  have hh : z - (y:Word n) = x := by rw [he,sub_sub_cancel]
  have hw : z - (y:Word n) ∈ P.store (fabric n) := hh.symm ▸ hx
  refine mem_image.mpr ⟨y,?_,hh⟩
  obtain ⟨l,hl,hr⟩ := mem_before.mp hy
  rcases le_or_gt l (lane n).b with hb|hb
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_before.mpr ⟨l,by omega,hr⟩,hw⟩)
  · exact mem_union_right _ (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨l,mem_Ico.mpr ⟨hb,hl⟩,hr⟩,hw⟩)

lemma near_congr {F G : Fleet K} (h : ∀ l < n, F l = G l) (P : Shell n k) (z : Word n) :
    near F P z = near G P z := by
  have he : (Ico ((lane n).b+1) n).biUnion (fun l => shell (state F l)) =
      (Ico ((lane n).b+1) n).biUnion (fun l => shell (state G l)) := by
    apply biUnion_congr rfl
    intro l hl
    unfold state
    rw [h l (mem_Ico.mp hl).2]
  unfold near
  rw [he]

lemma self_price (h : Ready n L B) (hk : k ≤ purse n^3)
    (hc : ∀ i j, Bound (P.core i) (P.core j) C) (z : Word n) :
    (mixed (P.store (fabric n)) (P.store (fabric n)) z : ℝ) ≤
      32*C*tempo (lane n).width := by
  have ht : ∀ i j, Bound (P.raw (fabric n) i) (P.raw (fabric n) j) (8*C*purse n) :=
    fun i j => (lane n).deck_bound (hc i j) (fabric_cap h.old i.1 j.1)
  apply (Nat.cast_le.mpr (mixed_self _ (paint_cap ht P.φ) z)).trans
  push_cast
  have hh : (k:ℝ) ≤ (purse n:ℝ)^3 := by exact_mod_cast hk
  calc
    _ ≤ 2*(purse n:ℝ)^3*(2*(purse n:ℝ)^3*(8*C*purse n)) := by gcongr
    _ = 32*C*(purse n:ℝ)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.small (by positivity)

def farFee (L : ℕ) (b₀ : ℝ) := 36*L*(17+16*(32*b₀)*68)

lemma far_price (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (hs : Scale (lane n) k B)
    (hp : Regular P (office n) L) (hc : Clear F n (32*b₀)) (z : Word n) :
    ((far F P z).card:ℝ) ≤ farFee L b₀ * tempo (lane n).width := by
  apply (far_count (by positivity : 0 < 32*b₀) h.old hs hp hF hc z).trans
  unfold farFee
  rw [mul_assoc (36*L:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := mul_le_mul_of_nonneg_left h.distant (by positivity : 0 ≤ 16*(32*b₀)*68)
  linarith [h.unit]

end Erdos749.Jetty
