import Erdos749.JettyGroups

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

def ordinary (F : Fleet K) (n : ℕ) :=
  office n ∪ options F n 0 (radius n) ∪
    (hops n).biUnion fun j => options F n (rung n j) (stop n j)

def rare (F : Fleet K) (n : ℕ) := options F n (gate n) (lane n).width

lemma office_part (F : Fleet K) (n : ℕ) : office n ⊆ ordinary F n :=
  fun _ hw => mem_union_left _ (mem_union_left _ hw)

lemma inner_part (F : Fleet K) (n : ℕ) : options F n 0 (radius n) ⊆ ordinary F n :=
  fun _ hw => mem_union_left _ (mem_union_right _ hw)

lemma mid_part (F : Fleet K) (hj : j ∈ hops n) :
    options F n (rung n j) (stop n j) ⊆ ordinary F n :=
  fun _ hw => mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hw⟩)

lemma quick (h : Mature n) (hb : b ≤ gate n) (F : Fleet K) (a : ℕ) :
    (options F n a b).card ≤ 2^((lane n).width/25) := by
  refine (options_size ..).trans ?_
  rw [show 4 = 2^2 by decide, ← pow_mul]
  have hw := h.width_lower
  have he := depth_le n b
  unfold gate at hb
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma rare_size (h : Mature n) (F : Fleet K) :
    (rare F n).card ≤ 2^(5*(lane n).width) := by
  refine (options_size ..).trans ?_
  rw [show 4 = 2^2 by decide, ← pow_mul]
  have hw := h.width_lower
  have he := depth_le n (lane n).width
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma hops_length (n : ℕ) : (hops n).card ≤ n :=
  le_trans (card_filter_le ..) (card_range _).le

lemma ordinary_size (h : Ready n L B) (F : Fleet K) :
    (ordinary F n).card ≤ 2^((lane n).width/14) := by
  let D := 2^((lane n).width/25)
  let A (j : ℕ) := options F n (rung n j) (stop n j)
  have he : ((hops n).biUnion A).card ≤ n*D :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ D (fun j _ =>
      quick h.old (min_le_right ..) F (rung n j))).trans (by
        rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hops_length n)))
  have hh : (ordinary F n).card ≤ 4*(n+1)+D+n*D :=
    (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (local_number _) (quick h.old (radius_le h) F 0))) he)
  calc
    _ ≤ 8*(n+1)*D := by have : 0 < D := by unfold D;positivity
                        nlinarith
    _ ≤ 8*2^(epoch n+1)*D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (epoch_gt n))
    _ ≤ 2^((lane n).width/14) := by
      unfold D
      rw [show 8 = 2^3 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := h.cheap;omega)

variable {W : Finset (Word (lane n).width)}

lemma option_cost (h : Ready n L B) (hF : earlier L F n)
    (hw : W ∈ options F n a b) :
    W.card ≤ purse n ^ 5 * 2^((lane n).width - a) := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hw
  refine (distinct_card h.old hF ..).trans (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ (purse n*purse n)*purse n^3 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by have := h.rich;omega) h.cash)
    _ = _ := by ring

lemma option_pay (h : Ready n L B) (hF : earlier L F n)
    (hw : W ∈ options F n a b) :
    W.card ≤ 2^(5*bits n+((lane n).width-a)) := by
  rw [pow_add,mul_comm 5,pow_mul]
  exact option_cost h hF hw

lemma regular_prices (h : Ready n L B) (hF : earlier L F n)
    (hs : Scale (lane n) k B) (hw : W ∈ ordinary F n) :
    W.card ≤ 2^((lane n).width+(lane n).width/5000) := by
  have ht {a b : ℕ} (ht : W ∈ options F n a b) :
      W.card ≤ 2^((lane n).width+(lane n).width/5000) :=
    (option_pay h hF ht).trans (Nat.pow_le_pow_right (by decide) (by
      have := h.cheap;unfold bits;omega))
  rcases mem_union.mp hw with hh|hh
  · rcases mem_union.mp hh with ho|hi
    · exact (local_sizes h.old hs ho).trans (Nat.pow_le_pow_right (by decide)
        (by have := hs.narrow;unfold Lane.bump;omega))
    · exact ht hi
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
    exact ht hj

lemma buy (h : Ready n L B) (hF : earlier L F n)
    (hs : Scale (lane n) k B) : Sized (lane n).width (ordinary F n) (rare F n) := by
  refine ⟨ordinary_size h F,rare_size h.old F,fun _ => regular_prices h hF hs,?_⟩
  intro W hw
  exact (option_pay h hF hw).trans (Nat.pow_le_pow_right (by decide) (by
    have := h.cheap;unfold gate bits;omega))

end Erdos749.Jetty
