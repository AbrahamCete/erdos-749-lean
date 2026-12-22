import Erdos749.NarrowsContact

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

variable {E Y Z : Finset ℕ} {uₙ : Mark n} {vₗ : Mark l} {V : Word n}
variable {σ : Table n} {τ : Table l}

/-- Prelist before committing the phases. Both existential tables below can
depend on the individual word, so the estimate is robust under adaptation. -/
def scouts (u : Mark n) (v : Mark l) (V : Word n) :=
  (range (4^n)).filter fun y : ℕ =>
    (∃ σ, Seen σ u (V-y).val) ∧ (∃ τ, Seen τ v y)

def prelist (u : Mark n) (v : Mark l) (V : Word n) :=
  (scouts u v V).image fun y : ℕ => key n (V-y).val

lemma prelist_mem (hy : y < 4^n) (hx : Seen σ uₙ (V-y).val) (hz : Seen τ vₗ y) :
    key n (V-y).val ∈ prelist uₙ vₗ V :=
  mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr hy,⟨σ,hx⟩,⟨τ,hz⟩⟩,rfl⟩

lemma scout_walk (hl : Mature l) (hn : Mature n) (h : l ≤ n) (ht : n ≤ 2*l)
    (u : Mark n) (v : Mark l) (V : Word n) :
    Walk l n 0 (cove n) (waste l n) (scouts u v V) where
  stop _ _ hi _ ha := grid_stop hn ha hn.align_cove hi
  common _ _ hi hm ha _ hz hf :=
    contact_low (uₙ:=u) (vₗ:=v) (V:=V) hn hl hm ha hf ht hi
      (fun _ hx => (mem_filter.mp (hz hx)).2.1) (fun _ hy => (mem_filter.mp (hz hy)).2.2)
  single _ _ hi hm he := False.elim (hm (waste_ok hl hn h ht hi he))

lemma prelist_prefix (hn : Mature n) (u : Mark n) (v : Mark l) (V : Word n) :
    (prelist u v V).card ≤ ((scouts u v V).image (fun y : ℕ => (y:Word (cove n)))).card := by
  let f (z : Word (cove n)) := key n (V-z.val).val
  refine le_trans (b:=(((scouts u v V).image (fun y : ℕ => (y:Word (cove n)))).image f).card)
    (card_le_card ?_) card_image_le
  intro _ hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨(y:Word (cove n)),mem_image_of_mem _ hy,
    key_eq hn le_rfl (fixed_lower hn.cove_le V (ZMod.natCast_zmod_val _))⟩

lemma prelist_close (hl : Mature l) (hn : Mature n) (h : l ≤ n) (ht : n ≤ 2*l)
    (u : Mark n) (v : Mark l) (V : Word n) :
    (prelist u v V).card ≤ purse n * 4^(waste l n).card := by
  refine (prelist_prefix hn u v V).trans ?_
  obtain ⟨Z,hz,he,hc⟩ := residue_limit (cove n) (scouts u v V)
  rw [← hc]
  have hw' : Walk l n 0 (cove n) (waste l n) Z :=
    ⟨(scout_walk hl hn h ht u v V).stop,
      fun i ha hi hm hg _ hs => (scout_walk hl hn h ht u v V).common i ha hi hm hg _ (hs.trans hz),
      fun i ha hi hm hg => ((scout_walk hl hn h ht u v V).single i ha hi hm hg).mono hz⟩
  apply (hw'.price hl hn he (Nat.zero_le _) zero_entry (trivial_low _)).trans
  rw [mul_one]
  exact Nat.mul_le_mul_right _ (clash_small ..)

set_option exponentiation.threshold 2048 in
lemma bits_cap (h : Mature n) : bits n ≤ pitch n := by
  apply (Nat.lt_two_pow_self (n:=bits n)).le.trans
  exact ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (purse_pos n)
    (by decide : 1 ≤ 1000))).trans h.reserve

/-- The entropy of the complete prelist is much smaller than the bits
reserved for independent high tests. -/
def leakage (l n : ℕ) := (n-l)/2^64

lemma prelist_small (hl : Mature l) (hn : Mature n) (h : Long l n)
    (u : Mark n) (v : Mark l) (V : Word n) :
    (prelist u v V).card ≤ 2^leakage l n := by
  rcases le_or_gt n (2*l) with ht|ht
  · have hh := h.waste hl hn ht
    apply (prelist_close hl hn h.le ht u v V).trans
    rw [purse,show 4=2^2 by rfl,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := bits_cap hn
    unfold leakage
    unfold Long at h
    norm_num at h hh ⊢
    omega
  apply (prelist_prefix hn u v V).trans
  apply (card_le_univ _).trans
  rw [word_card,show 4=2^2 by rfl,← pow_mul]
  have hh := hn.cove_bound
  apply Nat.pow_le_pow_right (by decide)
  unfold leakage
  norm_num at hh ⊢
  omega

end Erdos749.Narrows
