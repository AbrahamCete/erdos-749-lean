import Erdos749.KeelFar

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}

/-- Members share the same truncated context [lo,hi). The pinning test will still
use the entire interval up to the new high edge, independently of this cutoff. -/
structure Zone where
  members : Finset ℕ
  lo : ℕ
  hi : ℕ
  save : ℕ
  turn : ℕ

variable {W : Zone}

structure Good (n : ℕ) (W : Zone) : Prop where
  near : ∀ l ∈ W.members, Near l n
  roll : ∀ l ∈ W.members, clash n l ≤ W.turn
  lower : ∀ l ∈ W.members, Mature l → W.lo ≤ (lane l).b
  upper : ∀ l ∈ W.members, Mature l → W.hi ≤ (lane n).b
  spots : ∀ l ∈ W.members, Mature l → W.hi ∈ Timber.spots l
  depth : 50*(W.hi-W.lo) ≤ (lane n).width
  save_le : W.save ≤ (lane n).width
  prices : ∑ l ∈ W.members, 2^((lane n).a+(l-W.hi)) ≤ (2:ℕ)^((lane n).width-W.save)

def recent (n a b r : ℕ) : Zone := ⟨indices n a b, Jetty.base n b, (lane n).b, a, r⟩
def center (n : ℕ) := recent n 0 (radius n) 1
def middleZone (n j : ℕ) := recent n (rung n j) (stop n j) ((epoch n+1)*(j+2))

lemma recent_good (hn : Mature n) (ha : a ≤ (lane n).width) (hb : b ≤ gate n)
    (hr : Jetty.Unroll n a b r) : Good n (recent n a b r) := by
  refine ⟨fun _ hl => (index_mem.mp hl).1, hr,
    fun _ hl h => Jetty.originals h hl, fun _ _ _ => le_rfl,
    fun _ hl _ => (index_mem.mp hl).1.spot, ?_, ha, ?_⟩
  · have hd := Jetty.depth_le n b
    change 50*Jetty.depth n b ≤ _
    have := hn.width_lower
    unfold gate at hb
    omega
  · apply le_trans _ (Jetty.index_geometric n a b)
    apply sum_le_sum
    intro i hi
    have hh := (index_mem.mp hi).1
    change (2:ℕ)^((lane n).a+(i-(lane n).b)) ≤ _
    exact Nat.pow_le_pow_right (by decide)
      (by unfold Lane.width; obtain ⟨_,_⟩ := hh; omega)

lemma center_good (h : Ready n L B) : Good n (center n) :=
  recent_good h.old (Nat.zero_le _) (Jetty.radius_le h) (Jetty.inner_roll h.old)

lemma middle_good (h : Mature n) (hj : j ∈ hops n) : Good n (middleZone n j) :=
  recent_good h (Jetty.rung_max hj) (min_le_right ..) (Jetty.mid_roll h _)

def slots (n : ℕ) := Icc (slot n-lag) (slot n)

def outer (n s : ℕ) : Zone :=
  ⟨(range n).filter (fun l => (lane n).b < l ∧ gate n < n-l ∧ slot l = s ∧ Mature l),
    wall (s-lag), wall (s-lag+16), pitch n, purse n⟩

lemma slots_card (n : ℕ) : (slots n).card ≤ lag+1 := by
  rw [slots, Nat.card_Icc]
  omega

lemma in_slots (hl : Near l n) : slot l ∈ slots n := by
  have hh : wall (slot n-lag) ≤ l := hl.1.le
  exact mem_Icc.mpr ⟨slot_ge hh,slot_mono hl.2.le⟩

lemma far_slot (h : Mature n) (hl : Near l n) (hg : gate n < n-l) :
    slot l + 16 ≤ slot n := by
  have hd : 16*pitch n ≤ gate n := by
    unfold gate
    have := h.width_lower
    omega
  by_contra! h'
  have hu := wall_upper (slot l) (slot n-slot l)
  have he := slot_mono hl.2.le
  rw [Nat.add_sub_of_le he] at hu
  have ht := Nat.mul_le_mul_right (pitch n) (show slot n - slot l ≤ 15 by omega)
  have hm := Nat.mul_le_mul_left (slot n-slot l) (pitch_mono (wall_le n))
  have := wall_le l
  have := border n
  omega

lemma outer_near (hl : l ∈ (outer n s).members) : Near l n :=
  ⟨(mem_filter.mp hl).2.1, mem_range.mp (mem_filter.mp hl).1⟩

lemma outer_high (h : Mature n) (hl : l ∈ (outer n s).members) :
    (outer n s).hi ≤ (lane n).b := by
  obtain ⟨_,_,hd,he,hg⟩ := mem_filter.mp hl
  have ht := far_slot h (outer_near hl) hd
  have := hg.started
  apply wall_mono.monotone (show s-lag+16 ≤ slot n-lag by omega)

lemma outer_low (hl : l ∈ (outer n s).members) : (outer n s).lo = (lane l).b := by
  change wall (s-lag) = wall (slot l-lag)
  rw [(mem_filter.mp hl).2.2.2.1]

lemma outer_spot (h : Mature n) (hl : l ∈ (outer n s).members) :
    (outer n s).hi ∈ spots l := by
  refine station ?_ ((outer_high h hl).trans (outer_near hl).1.le) (wall_edge _)
  rw [← outer_low hl]
  exact wall_mono.monotone (Nat.le_add_right ..)

lemma outer_depth (h : Mature n) (hs : s ∈ slots n) :
    50*((outer n s).hi - (outer n s).lo) ≤ (lane n).width := by
  change 50*(wall (s-lag+16) - wall (s-lag)) ≤ _
  have hh : s-lag+16 ≤ slot n := by
    have := (mem_Icc.mp hs).2
    have := h.started
    rw [lag_eq] at *
    omega
  have ht := pitch_mono ((wall_mono.monotone hh).trans (wall_le n))
  have := wall_upper (s-lag) 16
  have := h.width_lower
  omega

lemma outer_gain (h : Mature n) (hl : l ∈ (outer n s).members) :
    (lane n).a+(l-(outer n s).hi) < (lane n).width - pitch n := by
  have hm := outer_near hl
  have he := (mem_filter.mp hl).2.2.2.2
  have hg := pitch_ratio (h.high.trans (Nat.mul_le_mul_left 2 hm.1.le))
  have hd := pitch_ratio he.high
  have hu : (lane l).b + 16 * pitch (lane l).b ≤ (outer n s).hi := by
    rw [← outer_low hl]
    exact wall_lower (s-lag) 16
  have ht := (outer_high h hl).trans hm.1.le
  have hs := strip_gap he.started hm.2.le
  have h₁ : (lane n).b + l ≤ (lane l).b + n + pitch n := by
    have := hm.2
    omega
  have h₂ : (lane l).b + 4*pitch n ≤ (outer n s).hi := by omega
  have h₃ : l - (outer n s).hi + pitch n < n - (lane n).b := by
    have := pitch_pos n
    omega
  rw [Lane.width]
  omega

lemma outer_good (h : Mature n) (hs : s ∈ slots n) : Good n (outer n s) := by
  refine ⟨fun _ hl => outer_near hl,fun _ _ => clash_small h _,
    fun _ hl _ => (outer_low hl).le,fun _ hl _ => outer_high h hl,
    fun _ hl _ => outer_spot h hl,outer_depth h hs,?_,?_⟩
  · have := h.width_lower
    change pitch n ≤ _
    omega
  apply Jetty.sum_binary _ _ (fun _ hl => outer_gain h hl)
  intro x hx y hy he
  have hu := (outer_high h hx).trans (outer_near hx).1.le
  have hv := (outer_high h hy).trans (outer_near hy).1.le
  dsimp only at he
  omega

end Erdos749.Keel
