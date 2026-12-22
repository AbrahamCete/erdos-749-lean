import Erdos749.EstuaryGarden

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ} {w w' : ℕ → ℕ}
open Shoal (attic Roof)

lemma roof_box (ha : Roof K A) (d : ℕ) :
    (box A (4^d)).card ≤ K*2^d := by
  have hh := ha.size (4^d) (by positivity)
  have he : √(↑(4^d:ℕ)) ≤ (2:ℝ)^d := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [← pow_mul,mul_comm d,pow_mul]
    norm_num
  have hu := hh.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K))
  unfold preCount at hu
  exact_mod_cast hu

def catchment (k j : ℕ) (A : Set ℕ) (P : Plate n) :=
  Grove.slab (slice k P) (box A (4^(j+1-n)))

lemma into_catchment (hx : x ∈ plot k A P) (hh : x < 4^(j+1)) :
    x ∈ catchment k j A P := by
  obtain ⟨p,hp,u,hu,rfl⟩ := Fjord.mem_join.mp hx
  have hl : 4^n*u < 4^n*4^(j+1-n) := by
    rw [← pow_add]
    refine lt_of_le_of_lt ?_ (hh.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : j+1 ≤ n+(j+1-n))))
    rw [Fjord.attach,add_zero]
    omega
  have hu' := Nat.lt_of_mul_lt_mul_left hl
  change u ∈ (attic A n).image (·+1) ∪ (attic A n).image (·+2) at hu
  rcases mem_union.mp hu with h|h <;> obtain ⟨x,hxx,rfl⟩ := mem_image.mp h
  · have hb : x ∈ box A (4^(j+1-n)) := mem_box.mpr ⟨by omega,((Shoal.attic_mem (n:=n) (A:=A) (x:=x)).mp hxx).2⟩
    exact Grove.place hp hb (i:=1) (Or.inl rfl)
  have hb : x ∈ box A (4^(j+1-n)) := mem_box.mpr ⟨by omega,((Shoal.attic_mem (n:=n) (A:=A) (x:=x)).mp hxx).2⟩
  exact Grove.place hp hb (i:=2) (Or.inr rfl)

lemma catchment_size (ha : Roof K A) (hn : Mature n) (hr : Result A F C L b₀ P)
    (hj : n ≤ j) (k : ℕ) : (catchment k j A P).card ≤ 64*C*K*k*2^j := by
  refine card_image_le.trans ?_
  rw [card_product]
  have hh : (Grove.pair (box A (4^(j+1-n)))).card ≤ 2*(K*2^(j+1-n)) :=
    (card_union_le ..).trans ((Nat.add_le_add (card_image_le.trans (roof_box ha _))
      (card_image_le.trans (roof_box ha _))).trans_eq (two_mul _).symm)
  refine (Nat.mul_le_mul (slice_size hn hr k) hh).trans_eq ?_
  calc
    _ = 32*C*K*k*(2^n*2^(j+1-n)) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le (by omega : n ≤ j+1),pow_succ];ring

def ringlet (S : Set ℕ) (j : ℕ) := (Ico (4^j) (4^(j+1))).filter fun x => x ∈ S

lemma plot_window (sn : Start n) (hx : x ∈ plot k A P)
    (hl : 4^j ≤ x) (hu : x < 4^(j+1)) : n ∈ Shoal.window (4^j) := by
  obtain ⟨he,hf⟩ := Narrows.extent (plot_house _ _ _ hx)
  have h₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (he.trans_lt hu)
  have h₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (hl.trans_lt hf)
  rw [Shoal.window,Nat.log_pow (by decide)]
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,sn,
    Nat.pow_le_pow_right (by decide) (by omega),by omega⟩

end Erdos749.Estuary
