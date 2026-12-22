import Erdos749.AshRoot

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
With z ≈ √(t/s), the retained medium rows need O(z) divisions
of O(z²) columns and the large rows need O(z²) divisions of
O(z) columns. Either option is enough.
-/

open Fir (height stage)

def jump (t j : ℕ) := 33554432*(root t (gap t j))^3

def bill (t j : ℕ) := stage t 0+1 + ∑ i ∈ range j, jump t (i+1)

lemma bill_step (t j : ℕ) : bill t (j+1) = bill t j + jump t (j+1) := by
  rw [bill,bill,sum_range_succ,← add_assoc]

lemma bill_pos (t j : ℕ) : 0 < bill t j := Nat.add_pos_left (Nat.succ_pos _) _

lemma patch (ht : 32 ≤ t) (hj : j+1 ≤ t) (hz : z = root t (gap t (j+1)))
    (hw : k*r = 64*z^3) (hk : k ≤ 64*z^2)
    (hu : 2^(j+1) ≤ 16*r*a) {S : Finset ℕ}
    (hc : Cards S (height t) 1 (2*t*2^(j+1)))
    (hl : Smooth (height t) M) (hg : 2^(t*a) ≤ M) {δ : ℝ} (hd : δ ≤ 1/4)
    (hm : Mix k (height t) M S δ)
    (hs : ∀ n ≤ 2^(stage t j), Short (height t) (bill t j) n)
    (hn : n ≤ 2^(stage t (j+1))) :
    Short (height t) (bill t (j+1)) n := by
  have : NeZero (height t) := ⟨(show 0 < height t from
    lt_of_lt_of_le (by decide) (Fir.tall (by omega))).ne'⟩
  have : NeZero M := ⟨(lt_of_lt_of_le (by positivity) hg).ne'⟩
  have hM := exchange hc (Fir.short ht).le hl hg hd hm
  have he : 2*t*2^(j+1)+2*t+k+1 ≤ stage t j := by
    have hh : z^2 ≤ 4*t := by
      rw [hz]
      have hp : 0 < gap t (j+1) := Nat.succ_pos _
      exact (Nat.le_mul_of_pos_left _ hp).trans (root_high hp (by rw [gap];omega))
    have hu' := Nat.le_mul_of_pos_right t (by positivity : 0 < 2^j)
    rw [pow_succ,stage]
    linarith only [hu',hh,hk,ht]
  have hh : stage t (j+1) ≤ t*a*(262144*r) :=
    (Nat.mul_le_mul_left (16384*t) hu).trans_eq (by ring)
  apply (Spruce.fallback hM
    (fun u h => hs u (h.trans (Nat.pow_le_pow_right (by decide) he)))
    (hn.trans (Nat.pow_le_pow_right (by decide) hh))).pad
  rw [bill_step,jump,←hz]
  apply Nat.add_le_add_left
  linarith only [hw]

theorem partial_code (ht : 32 ≤ t) (hj : j ≤ t) :
    ∀ n ≤ 2^(stage t j), Short (height t) (bill t j) n := by
  induction j with
  | zero =>
    intro n hn
    have hh := hn.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    exact Short.pad (bits (Fir.tall (by omega)) hh) (Nat.le_add_right ..)
  | succ j ih =>
    let s := gap t (j+1)
    let z := root t s
    obtain ⟨T,S,hT,hp,hc,he⟩ := Fir.numbers ht hj
    have hn := image_nonempty.mp (card_pos.mp ((by positivity :
      0 < 2^((t-(j+1)+10)*2^(j+1))).trans_le he))
    obtain ⟨h0,h1⟩ := quota (j:=j+1) (s:=s) (z:=z) ht rfl rfl
    obtain ⟨I,hi,J,hj',hu,hv,hw⟩ := strata (T:=T) hn
      (fun p hh => ⟨(hp p hh).1,(hp p hh).2.2⟩) h0 h1
    rw [hT] at hw
    have hs (U : Finset ℕ) (hU : U ⊆ T) : Smooth (height t) (base U) :=
      Smooth.prod U id (fun p hh => Smooth.single (hp _ (hU hh)).1.two_le (hp _ (hU hh)).2.2)
    have hh (U : Finset ℕ) (hU : U ⊆ T) : 2^(t*U.card) ≤ base U :=
      Fir.size fun _ h => hp _ (hU h)
    intro n hn
    rcases income ht (s:=s) (z:=z) rfl rfl (he.trans hw) with h|h
    · exact patch ht hj (z:=z) rfl (by ring) le_rfl h hc (hs I hi) (hh I hi)
        (modulus ht hj hT hi) hu (ih (by omega)) hn
    · exact patch ht hj (z:=z) rfl (by ring)
        (Nat.mul_le_mul_left 64 (Nat.le_pow (by decide))) h hc (hs J hj') (hh J hj')
        (modulus ht hj hT hj') hv (ih (by omega)) hn

theorem coding (ht : 32 ≤ t) (hj : j ≤ t) :
    Nonempty (Code (height t) (stage t j) (bill t j)) :=
  prepare (Fir.tall (by omega)) (bill_pos ..) (partial_code ht hj)

end Erdos749.Ash
