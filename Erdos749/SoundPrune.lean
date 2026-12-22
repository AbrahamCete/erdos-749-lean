import Erdos749.SoundFog

/-! Price the entire preimage of a test under a folded logarithm.
The multiplicity due to folds is paid on the deviation term only. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}

variable {N : ℕ} {X : Finset (ZMod N)}

lemma swipe_sum (S : WordSet I) (v m : ℕ) (i : I) (X : Finset (ZMod N)) :
    #(film N m (slice S v m i) ∩ X) ≤
      ∑ k ∈ range (N/m+67), #(slice S v m i ∩ swipe m X k) := by
  let P (k : ℕ) :=
    (slice S v m i ∩ swipe m X k).image fun b => smear N m (b,k)
  have he : film N m (slice S v m i) ∩ X ⊆ (range (N/m+67)).biUnion P := by
    intro z hz
    obtain ⟨hz,hx⟩ := mem_inter.mp hz
    obtain ⟨⟨b,k⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,hk⟩ := mem_product.mp hp
    refine mem_biUnion.mpr ⟨k,hk,mem_image.mpr ⟨b,mem_inter.mpr ⟨hb,?_⟩,rfl⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (mem_slice.mp hb).1,hx⟩
  exact (card_le_card he).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

lemma scan_bound (hN : 0 < N) (hm : m ≤ N)
    (hs : ∀ k < N/m+67, Mark S e (scan m v i X k)) :
    #(film N m (slice S v m i) ∩ X) * 2^(v/2) ≤
      (N/m+67) * (broad e * 2^(v/2)) + 3*amp e*(#X*68) := by
  refine (Nat.mul_le_mul_right _ (swipe_sum ..)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (s:=range (N/m+67))
    (fun k hk => scan_bill (hs k (mem_range.mp hk)))).trans ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (swipe_weight hN hm X)) _

lemma span_period (hv : v ≤ h) :
    span h v ≤ period h := by
  rcases hv.eq_or_lt with rfl|hv
  · rw [span_full]; exact le_rfl
  · exact (span_le h v).trans (by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) hv
      unfold period; omega)

lemma span_fold (hh : 0 < h) (hv : v ≤ h) :
    period h / span h v + 67 ≤ 69*2^(h-v) := by
  have hp := span_pos hh v
  have hx : period h ≤ 2*2^(h-v) * span h v := by
    have hg := Nat.mul_le_mul_left (2^(h-v)) (span_ge hh v)
    rw [← pow_add,Nat.sub_add_cancel hv,← mul_assoc,mul_comm (2^(h-v)) 2] at hg
    exact (Nat.sub_le ..).trans hg
  have h₀ : period h / span h v ≤ 2*2^(h-v) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    exact (Nat.div_mul_le_self ..).trans hx
  have := Nat.one_le_two_pow (n:=h-v)
  omega

theorem fold_price (hh : 0 < h) (hv : v ≤ h) {X : Finset (ZMod (period h))}
    (hs : ∀ k < period h / span h v+67, Mark S e (scan (span h v) v i X k)) :
    #(film (period h) (span h v) (ink S h v i) ∩ X) * 2^v ≤
      69 * broad e * 2^h + 204 * amp e * #X * 2^(v-v/2) := by
  have hc := scan_bound (period_pos hh) (span_period hv) hs
  have he : 2^(v/2)*2^(v-v/2) = 2^v := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.div_le_self ..)]
  have he' : 2^(h-v) * 2^v = 2^h := by rw [← pow_add,Nat.sub_add_cancel hv]
  calc
    _ = #(film (period h) (span h v) (ink S h v i) ∩ X) * 2^(v/2) * 2^(v-v/2) := by
      rw [mul_assoc,he]
    _ ≤ (69*2^(h-v) * (broad e * 2^(v/2)) + 3*amp e*(#X*68)) * 2^(v-v/2) :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (span_fold hh hv)) _))
    _ = _ := by
      have hi := congrArg (fun z => 69 * broad e * 2^(h-v) * z) he
      have hj := congrArg (fun z => 69 * broad e * z) he'
      linarith

end Erdos749.Sound
