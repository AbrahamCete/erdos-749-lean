import Erdos749.NarrowsDesk

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Page (Covers flex moves half clean relay pass_formula join_val)

lemma half_vanish (hab : a < b) (hb : b ≤ m) : bot a (half b m) = 0 := by
  rw [half,bot_cast (hab.le.trans hb)]
  apply (ZMod.natCast_eq_zero_iff ..).mpr
  apply (Nat.dvd_div_iff_mul_dvd (dvd_trans (by decide : 2 ∣ 4)
    (dvd_pow_self _ (by omega : b ≠ 0)))).mpr
  exact (Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) (4^a)).trans (by
    rw [← pow_succ']; exact pow_dvd_pow _ hab)

lemma bot_bot (h : a ≤ b) (_hb : b ≤ m) (x : Word m) :
    bot a (bot b x) = bot a x := by exact bot_cast h x.val

structure Clean (a : ℕ) (Z X Y : Word m) : Prop where
  sum : X+Y=Z
  low : pass (bot a X) (bot a Y) = clean (bot a Z)
  full : pass X Y = clean Z

/-- Two nested alignments. Adjusting the second cut cannot change any of
the lower digits already aligned at the first one. -/
lemma double {S T : Finset (Word m)} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ m)
    (h : Covers S T) (z : Word m) :
    ∃ x ∈ flex b (flex a S), ∃ y ∈ flex b (flex a T),
      x+y=z ∧ Clean a (bot b z) (bot b x) (bot b y) := by
  obtain ⟨x,hx,y,hy,he,hu⟩ := Page.flex_sum ha (hab.trans hb) h z
  have help (u v : Word m) (h₁ : u+v=z)
      (h₂ : pass (bot a u) (bot a v)=clean (bot a z))
      (h₃ : pass (bot b u) (bot b v)=clean (bot b z)) :
      Clean a (bot b z) (bot b u) (bot b v) := by
    refine ⟨by rw [← bot_sum hb,h₁],?_,h₃⟩
    rwa [bot_bot hab hb,bot_bot hab hb,bot_bot hab hb]
  by_cases hh : pass (bot b x) (bot b y) = clean (bot b z)
  · exact ⟨x,Page.flex_zero _ hx,y,Page.flex_zero _ hy,he,help x y he hu hh⟩
  have ht : a < b := lt_of_le_of_ne hab (by rintro rfl;exact hh hu)
  have he' : x+half b m+(y-half b m)=z := by rw [← he];abel
  refine ⟨x+half b m,mem_biUnion.mpr ⟨half b m,by simp [moves],Harbor.mem_slide.mpr
    (by simpa)⟩,y-half b m,mem_biUnion.mpr ⟨-half b m,by simp [moves],Harbor.mem_slide.mpr
    (by simpa)⟩,he',help _ _ he' ?_ ?_⟩
  · rw [bot_sum (hab.trans hb),bot_sub (hab.trans hb),half_vanish ht hb,add_zero,sub_zero,hu]
  rw [bot_sum hb,bot_sub hb,show bot b (half b m)=half b b from bot_cast hb _]
  rw [← he,bot_sum hb] at hh ⊢
  exact Page.half_carries (ha.trans_le hab) _ _ hh

lemma clean_exists (ha : 0 < a) (hb : a ≤ m) (z : Word m) : ∃ x y, Clean a z x y := by
  have hu : Covers (univ : Finset (Word m)) univ :=
    fun X => ⟨X,mem_univ _,0,mem_univ _,add_zero _⟩
  obtain ⟨x,_,y,_,_,hh⟩ := double ha hb le_rfl hu z
  have he (v : Word m) : bot m v = v := ZMod.natCast_zmod_val _
  exact ⟨x,y,by simpa only [he] using hh⟩

end Erdos749.Narrows
