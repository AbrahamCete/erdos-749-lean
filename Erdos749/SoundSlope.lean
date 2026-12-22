import Erdos749.SoundSpread

/-! A common long-range tilt, and a separate high tilt for forks only. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}

def fare (b a n k : ℕ) := 2 * ((b + 4*bulk a n)/k * 2 * (2*(n*66))) + n*2
def localFare (b a n k : ℕ) :=
  2 * (b+1+4*bulk a n + (b+1+1)/k * 3 * (2*(n*66))) + n*2
def reserve (a h n : ℕ) := (h+1) * n * ((2*(n*66))*(2*(n*66))) * a^3

def Budget (S : WordSet I) (L : Finset I) (u r t : ℕ) (Z O : Chart I) (V : Finset ℕ)
    (n : ℕ) := #(occupied (plot L u r t Z O V) S) ≤ n

lemma small_foot (hk₀ : 0 < k) (hu : u ≤ h) (hk : 32*k ≤ u) (hw : u ≤ w+4*k)
    (hr : reserve a h #L ≤ 2^k) :
    (4:ℝ)^k * (↑(#(band L w u) * ((2*(#L*66))*(2*(#L*66)))) *
      (pitch a w)^3) ≤ 1 := by
  have hc := (card_filter_le _ (fun x : Letter I => w ≤ x.1)).trans (stock_size L u)
  have he : 4^k * (#(band L w u) * ((2*(#L*66))*(2*(#L*66))) * a^3)
      ≤ (2^(w/2))^3 := by
    calc
      _ ≤ 4^k * ((h+1)*#L * 2^u * ((2*(#L*66))*(2*(#L*66))) * a^3) := by
        have hn : #(band L w u) ≤ (h+1)*#L * 2^u := hc.trans (by gcongr)
        gcongr
      _ = 4^k * 2^u * reserve a h #L := by unfold reserve; ring
      _ ≤ 4^k * 2^u * 2^k := Nat.mul_le_mul_left _ hr
      _ ≤ _ := by
        rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add,← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pitch,div_pow,← mul_div_assoc,← mul_div_assoc,div_le_one (by positivity)]
  exact_mod_cast he

lemma twice (b : ℕ) :
    exp (-(↑(b+1:ℕ) : ℝ)) + exp (-(↑(b+1:ℕ) : ℝ)) ≤ exp (-(b:ℝ)) := by
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  push_cast
  linarith

theorem plot_near (hu : u ≤ h) (hl : L ⊆ M)
    (hk : 0 < k) (hk' : 32*k ≤ u) (hw : ∀ v ∈ V, u ≤ v+4*k)
    (hv : ∀ v ∈ V, v ≤ u) (hr : reserve a h #L ≤ 2^k)
    (b r t : ℕ) (Z O : Chart I) :
    Safe (toss M a h) (fun S => Budget S L u r t Z O V (localFare b a #L k)) (exp (-b)) := by
  let w := u-4*k
  have hh : Plain (band L w u) (#L*66) (bar (plot L u r t Z O V)) :=
    plot_plain (Nat.sub_le ..) fun v h => Nat.sub_le_iff_le_add.mpr (hw v h)
  have hp : ∀ z ∈ band L w u, (toss M a h).p z ≤ pitch a w :=
    fun z hz => (prob_le a z.1).trans (pitch_le a (mem_filter.mp hz).2)
  have hm : 4 * charge (toss M a h) (bar (plot L u r t Z O V)) ≤ ↑(4*bulk a #L) := by
    have hc := plot_charge (u:=u) (M:=M) (a:=a) (h:=h) (L:=L) (t:=t) (r:=r) (Z:=Z) (O:=O) hv
    rw [mul_div_cancel_right₀ _ (by positivity)] at hc
    push_cast
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  have hf := small_foot hk hu hk' (show u ≤ w+4*k by unfold w; omega) hr
  apply ((hh.close (band_in hu hl a w) hk hm hp (pitch_nn ..) hf (b+1)).mono
    (twice b)).weaken
  exact fun S _ hs => (plot_price S L u r t Z O V).trans (Nat.add_le_add_right hs _)

theorem plot_far (hu : u ≤ h) (hl : L ⊆ M)
    (hk : 0 < k) (hw : ∀ v ∈ V, v ≤ w) (hg : k=1 ∧ w=u ∨ w+4*k ≤ u)
    (a b r t : ℕ) (Z O : Chart I) :
    Safe (toss M a h) (fun S => Budget S L u r t Z O V (fare b a #L k)) (exp (-b)) := by
  have hh : Plain (band L 0 u) (#L*66) (bar (plot L u r t Z O V)) :=
    plot_plain (Nat.zero_le _) fun _ _ => Nat.zero_le _
  have hm : (4:ℝ)^k * charge (toss M a h) (bar (plot L u r t Z O V)) ≤ ↑(4*bulk a #L) := by
    refine (mul_le_mul_of_nonneg_left (plot_charge hw) (by positivity : 0 ≤ (4:ℝ)^k)).trans ?_
    have he : 4^k * 2^(w/2) ≤ 4 * 2^(u/2) := by
      rcases hg with ⟨rfl,rfl⟩|he
      · rw [pow_one]
      · rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast (show 4^k * (bulk a #L * 2^(w/2)) ≤ 4*bulk a #L * 2^(u/2) by
      linarith [Nat.mul_le_mul_left (bulk a #L) he])
  apply (hh.clear (band_in hu hl a 0) hk hm b).weaken
  exact fun S _ hs => (plot_price S L u r t Z O V).trans (Nat.add_le_add_right hs _)

end Erdos749.Sound
