import Erdos749.CoralRaft

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

def stops (n R : ℕ) (L : ℕ → ℕ) :=
  (range (n+1)).image L ∪ (range (n+1)).image (fun i => R*L i)

lemma stops_card (n R : ℕ) (L : ℕ → ℕ) : (stops n R L).card ≤ 2*(n+1) := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (card_range _).le)
    (card_image_le.trans (card_range _).le))

lemma stops_dvd {L : ℕ → ℕ} (a : Agenda n R k L) (hi : i ∈ stops n R L) : i ∣ R*R := by
  rcases mem_union.mp hi with h|h
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (a.divides j (Nat.le_of_lt_succ (mem_range.mp hj))).trans (dvd_mul_right ..)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact Nat.mul_dvd_mul_left _ (a.divides j (Nat.le_of_lt_succ (mem_range.mp hj)))

structure Docks (n R k B : ℕ) (L : ℕ → ℕ) (A P : Finset (ZMod (R*R))) : Prop where
  pos : 0 < R
  schedule : Agenda n R k L
  size : R ≤ A.card
  crown : Covers P P
  crown_bound : Bound P P 16384
  transfer : Bound A P B
  cap : Bound A A B
  every : ∀ i ∈ stops n R L, Bound (low i A) (low i A) B

lemma Docks.balance {L : ℕ → ℕ} {A P : Finset (ZMod (R*R))}
    (h : Docks n R k B L A P) (hi : i ∈ stops n R L) :
    i ≤ (low i A).card^2 * B ∧ (low i A).card^2 ≤ i*B := by
  have hr := h.pos
  have hd := stops_dvd h.schedule hi
  let _ : NeZero R := ⟨hr.ne'⟩
  let _ : NeZero i := ⟨(Nat.pos_of_dvd_of_pos hd (by positivity)).ne'⟩
  exact ⟨shadow (by rw [pow_two]; exact Nat.mul_le_mul h.size h.size) h.cap hd,
    ceiling (h.every _ hi)⟩

def toll (B : ℕ) := 128*B + B + 2*(B*B)

lemma panel_pair [NeZero R] [NeZero L] {X : Finset (ZMod R)} {Y : Finset (ZMod L)}
    (hx : Bound X X B) (hy : Bound Y Y B) :
    Bound (pad (X ×ˢ Y)) (pad (X ×ˢ Y)) (toll B) :=
  by
    have H := square_bound hx hy
    have P := pad_bound H
    intro z
    exact (P z).trans (show 2*(B*B) ≤ toll B from Nat.le_add_left ..)

theorem dock {p : Pattern (2*t) n} (h : Fine p k) (hm : 0 < m)
    (hR : R = 3^(m*(2*t))-1) {X : Bool → Finset F} (f : p.Fused m B X) :
    ∃ L : ℕ → ℕ, ∃ A P, Docks n R k (toll B) L A P := by
  have hd := p.pos
  have hr : 0 < R := by
    have := one_lt_pow₀ (by decide : 1 < 3) (Nat.mul_pos hm hd).ne'
    omega
  let _ : NeZero R := ⟨hr.ne'⟩
  obtain ⟨c⟩ := Cyclic.make (Nat.mul_pos hm p.pos) hR
  have h4 := four hR
  have h2 := (by decide : 2 ∣ 4).trans h4
  let Y := c.part (X false)
  let Z := c.part (X true)
  let A := pad (Y ×ˢ Z)
  let P := plate (c.crown h2)
  have hl := f.plain h hm hR c false
  have H := p.agenda h hm
  rw [← hR] at H
  refine ⟨p.route m,A,P,hr,H,f.size hR c,plate_cover (c.crown_cover h2 h4),
    plate_bound (c.crown_bound h2),?_,?_,?_⟩
  · intro z
    apply (plate_mixed (c.crown_mixed h2 f.arc) z).trans
    unfold toll; omega
  · exact panel_pair hl (f.plain h hm hR c true)
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hy : Z.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun he => by
        have h' : R ≤ Z.card^2 := f.volume_part hR c true
        rw [he] at h'; simp at h'; omega))
      have hu := Nat.le_of_lt_succ (mem_range.mp hj)
      unfold A
      rw [low_start (H.divides _ hu) Y Z hy]
      exact fun z => (f.section_bound h hm hR c false hu z).trans (by unfold toll;omega)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hu := Nat.le_of_lt_succ (mem_range.mp hj)
      let _ : NeZero (p.route m j) := ⟨(Nat.pos_of_dvd_of_pos (H.divides _ hu) hr).ne'⟩
      unfold A
      rw [low_finish]
      exact panel_pair hl (f.section_bound h hm hR c true hu)

/-- A bounded number of arbitrarily narrow relative steps through two
full words, followed by a single change to a fixed-price complete patch. -/
theorem cascade (k : ℕ) :
    ∃ t n B : ℕ, 0 < t ∧ ∀ᶠ m : ℕ in atTop,
      let R := 3^(m*(2*t))-1
      ∃ L : ℕ → ℕ, ∃ A P, Docks n R k B L A P := by
  obtain ⟨t,n,p,hp⟩ := wheel_exists k
  obtain ⟨B,hB⟩ := p.fusion
  refine ⟨t,n,toll B,by have := p.pos;omega,?_⟩
  filter_upwards [hB,eventually_gt_atTop 0] with m h hm
  obtain ⟨X,hx⟩ := h
  exact dock hp hm rfl hx

end Erdos749.Coral
