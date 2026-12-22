import Erdos749.EstuarySieve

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

def arm (n : ℕ) (c : Bool) (i : ℕ) : Finset (Word (grain n i)) :=
  if hn : Mature n then (Classical.choice (harvest hn i)).entry c else ∅

lemma arm_size (hn : Mature n) (c : Bool) (i : ℕ) :
    (arm n c i).card = worth (grain n i) := by
  rw [arm,dite_eq_left hn]
  exact (Classical.choice (harvest hn i)).size c

lemma arm_open (hn : Mature n) (c : Bool) (i : ℕ) (e : Word (grain n i)) :
    Shoal.Aperture (Harbor.slide (arm n c i) e) := by
  rw [arm,dite_eq_left hn]
  exact (Classical.choice (harvest hn i)).open_shift c e

lemma arm_guide (hn : Mature n) (i : ℕ) :
    ∃ S ∈ guide n (grain n i), ∀ c, arm n c i ⊆ S := by
  simp only [arm,dite_eq_left hn]
  exact (Classical.choice (harvest hn i)).listed

lemma arm_apart (hn : Mature n) (i : ℕ) : Disjoint (arm n false i) (arm n true i) := by
  rw [arm,arm,dite_eq_left hn,dite_eq_left hn]
  exact (Classical.choice (harvest hn i)).apart

/-- Two disjoint subpatches of a single Sidon chart have ordered
uniqueness in the designated orientation. -/
lemma unique (hn : Mature n) (i : ℕ) {x y u v : Word (grain n i)}
    (hx : x ∈ arm n false i) (hy : y ∈ arm n true i)
    (hu : u ∈ arm n false i) (hv : v ∈ arm n true i) (he : x+y=u+v) : x=u := by
  obtain ⟨S,hS,hh⟩ := arm_guide hn i
  have hc := guide_cap hn hn (grain_lb n i) (grain_lb n i) hS hS (x+y)
  rw [ite_eq_left rfl] at hc
  by_contra hxu
  have hxy : x ≠ y := fun h => disjoint_left.mp (arm_apart hn i) hx (h.symm ▸ hy)
  have hyu : y ≠ u := fun h => disjoint_left.mp (arm_apart hn i) hu (h ▸ hy)
  have hs : ({x,y,u} : Finset _) ⊆ meet S S (x+y) := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨meet_plus (hh _ hx) (hh _ hy) rfl,meet_plus (hh _ hy) (hh _ hx) (add_comm ..),
      meet_plus (hh _ hu) (hh _ hv) he.symm⟩
  have := (card_le_card hs).trans hc
  simp [hxu,hxy,hyu] at this

abbrev Credits (n : ℕ) := (i : ↥(sites n)) → Word (grain n i.val)
def stock (n : ℕ) (c : Bool) : Finset (Credits n) :=
  Fintype.piFinset (fun i : ↥(sites n) => arm n c i.val)

def mass (n : ℕ) := (sites n).card*tax
def quota (n : ℕ) := 2^mass n

lemma stock_mem {X : Credits n} {c : Bool} : X ∈ stock n c ↔
    ∀ i : ↥(sites n), X i ∈ arm n c i.val := Fintype.mem_piFinset

lemma stock_value (hn : Mature n) (c : Bool) :
    quota n * (stock n c).card = ∏ i : ↥(sites n), 2^grain n i.val := by
  rw [quota,mass,stock,Fintype.card_piFinset,Nat.mul_comm (sites n).card tax, pow_mul,
    ← Fintype.card_coe (s:=sites n),←card_univ,←prod_const,←prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [arm_size hn]; exact worth_eq (tax_floor hn i.val)

lemma stock_balance (hn : Mature n) :
    Fintype.card (Credits n) = quota n ^ 2 * ((stock n false).card * (stock n true).card) := by
  rw [sq,mul_mul_mul_comm,stock_value hn,stock_value hn,← prod_mul_distrib]
  unfold Credits
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  rw [word_card,← mul_pow];rfl

lemma allowance (hn : Mature n) : 1+2*mass n ≤ bits n := by
  have hu : 4*2^(band n+126)*tax ≤ bits n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
    rw [show 4=2^2 by rfl,show 1024=2^10 by rfl,tax,←pow_add,←pow_add,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega :
      2+(band n+126)+17+10 ≤ band n+256)).trans (tier_fits hn.first)
  have hg := Nat.mul_le_mul_right tax (Nat.mul_le_mul_left 4 (sites_count hn))
  have hl : 0 < 2^(band n+126)*tax := by unfold tax;positivity
  rw [mul_assoc,mul_assoc] at hg
  rw [mul_assoc] at hu
  unfold mass
  omega

lemma quota_pos (n : ℕ) : 0 < quota n := pow_pos (by decide) _

lemma track_cost (hn : Mature n) : track (quota n) + track (quota n) ≤ purse n := by
  rw [← two_mul,track,quota,←pow_mul,←pow_succ',purse]
  exact Nat.pow_le_pow_right (by decide) (by have := allowance hn;omega)

end Erdos749.Estuary
