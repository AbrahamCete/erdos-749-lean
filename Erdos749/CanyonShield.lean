import Erdos749.CanyonDamp

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

/-- Simultaneous adversaries. Indices may repeat one old set with
all possible targets at all required lengths. -/
structure Book (I : Type) [Fintype I] (B : ℕ) (q : ℝ) where
  Y : I → Finset ℕ
  z : I → ℕ
  m : I → ℕ
  old : ∀ i, Resident (2*m i) B (Y i)
  price : log (Fintype.card I) ≤ q
  rate : 1 ≤ q

variable {I : Type} [Fintype I] {q T : ℝ} {β : Book I B q}
  {X : I → Finset (ZMod P)} {F : I → Finset (ZMod R)}

structure Shield (β : Book I B q) (X : I → Finset (ZMod P)) (d h a : ℕ) (T : ℝ) : Prop where
  extent : 16^a ≤ P
  pool : baseCost q B h ≤ T
  stay : ∀ i, left (X i) (β.Y i) (β.z i) ≤ floorCost q d + T * gauge (β.m i) a

lemma Shield.nonneg (hc : Shield β X d h a T) : 0 ≤ T := by
  apply le_trans _ hc.pool
  have := zero_lt_one.trans_le β.rate
  unfold baseCost;positivity

variable [NeZero P] [NeZero R]

lemma Book.line (β : Book I B q) (ha : 16^a ≤ P) (i : I) (x : ZMod P) :
    loadAt (β.Y i) (wanted P (β.z i)) x ≤ band B (β.m i) a := by
  have hh : 4^(2*a) ≤ P := by rw [pow_mul];exact ha
  unfold loadAt band
  split_ifs with he
  · have hp := (Nat.pow_le_pow_right (by decide : 0 < 4)
      (Nat.mul_le_mul_left 2 he)).trans hh
    exact_mod_cast (β.old i).late hp (β.z i) x
  · have hf := (β.old i).fiber hh (β.z i) x
    rw [← Nat.mul_sub,pow_mul,show (2:ℕ)^2=4 from rfl] at hf
    rw [before (by omega : a ≤ β.m i)]
    exact_mod_cast hf

lemma ratio (D u : ℕ) (hl : 16^u ≤ R) {Y : Finset (ZMod R)} (hc : Y.card ≤ D*4^u) :
    (Y.card:ℝ)/R ≤ D/4^u := by
  have hr := NeZero.pos R
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : Y.card*4^u ≤ D*R := calc
    _ ≤ D*4^u*4^u := Nat.mul_le_mul_right _ hc
    _ = D*16^u := by rw [mul_assoc,← mul_pow];rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hl
  exact_mod_cast he

theorem Shield.turn (hc : Shield β X d h a T) (hw : Window D d h)
    (hu : d ≤ u) (hv : u ≤ h) (hl : 16^u ≤ R)
    (hf : ∀ i, (F i).card ≤ D*4^u) :
    ∃ w : ZMod P → ZMod R,
      Shield β (fun i => wheel (X i) (F i) w) d h (a+u) (bump D*T) := by
  obtain ⟨w,hw'⟩ := rotate X F β.Y β.z (fun i => band B (β.m i) a)
    (fun i => angle (β.m i) a u) (fun _ => band_pos ..)
    (fun _ => zero_le_one.trans (angle_one ..)) (β.line hc.extent)
  refine ⟨w,⟨by rw [pow_add]; exact Nat.mul_le_mul hc.extent hl,
    hc.pool.trans (le_mul_of_one_le_left hc.nonneg (by unfold bump; simp)),?_⟩⟩
  intro i
  exact advance hw hu hv (zero_le_one.trans β.rate) hc.pool
    (by positivity) (ratio D u hl (hf i)) (hc.stay i)
    ((hw' i).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left β.price (band_pos ..).le) _))

end Erdos749.Canyon
