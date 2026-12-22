import Erdos749.CoralDrop

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

structure Coherence (n R k B : ℕ) (L : ℕ → ℕ) (A P : Finset (ZMod (R*R)))
    (W : ℕ → Finset (ZMod (R*R))) : Prop extends Docks n R k B L A P where
  start : W 0 = A
  nested : Monotone W
  price : ∀ s, Bound (W s) P (shifts B s * B)
  early : ∀ s, ∀ i ∈ stops n R L,
    Bound (low i (W s)) (low i (W s)) (shifts B s * (shifts B s * B))
  full : ∀ s, Bound (W s) (W s) (shifts B s * (shifts B s * B))
  holes : ∀ s, ∀ i, i ∣ R*R → 2^(s^2)*(i - (low i (W s) + low i (W s)).card) ≤ i

theorem Docks.cover {L : ℕ → ℕ} {A P : Finset (ZMod (R*R))} (h : Docks n R k B L A P) :
    ∃ W, Coherence n R k B L A P W := by
  let _ : NeZero R := ⟨h.pos.ne'⟩
  have hc : Fintype.card (ZMod (R*R)) ≤ (A+A).card * B := by
    rw [ZMod.card]
    refine le_trans ?_ (volume h.cap _ (fun x hx y hy => mem_add.mpr ⟨x,hx,y,hy,rfl⟩))
    rw [pow_two]
    exact Nat.mul_le_mul h.size h.size
  obtain ⟨U,hu,hU⟩ := shine hc
  refine ⟨fun s => A+U s,h,?_,fun a b hab => Finset.add_subset_add_left (hu hab),
    fun s => enlarge_mixed h.transfer (hU s).size,?_,
    fun s => enlarge h.cap (hU s).size,?_⟩
  · have hs : U 0 = {0} := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (hU 0).start) (by simpa [shifts] using (hU 0).size) |>.symm
    rw [hs,show ({0} : Finset (ZMod (R*R))) = 0 from rfl,add_zero]
  · intro s i hi
    rw [drop_add (stops_dvd h.schedule hi)]
    exact enlarge (h.every i hi) (card_image_le.trans (hU s).size)
  · intro s i hi
    rw [← drop_add hi,add_add_add_comm]
    apply drop_density hi
    have H := (hU s).double
    rw [openSet,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,add_assoc] at H
    exact H

/-- At every mesh parameter, a single cyclic tower with a nested menu
of arbitrarily accurate prefixes and one absolute-price complete patch. -/
theorem coherent (k : ℕ) :
    ∃ t n B : ℕ, 0 < t ∧ ∀ᶠ m : ℕ in atTop,
      let R := 3^(m*(2*t))-1
      ∃ L : ℕ → ℕ, ∃ A P W, Coherence n R k B L A P W := by
  obtain ⟨t,n,B,ht,h⟩ := cascade k
  refine ⟨t,n,B,ht,?_⟩
  filter_upwards [h] with m he
  obtain ⟨L,A,P,hp⟩ := he
  exact ⟨L,A,P,hp.cover⟩

end Erdos749.Coral
