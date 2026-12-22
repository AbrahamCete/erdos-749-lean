import Erdos749.FjordGuard

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Append a calendar at a dyadic boundary. Only the inner charge has
a recursive multiplier; the whole-history charge is an additive toll. -/

variable {H : ℕ} {F G : Calendar}

lemma bounded (F : Calendar) (n : ℕ) : ∃ k, Pays F n k := by
  refine ⟨∑ l ∈ range (n+1), ((F n) ×ˢ (lifted l (F l))).card,
    fun _ => sum_le_sum (fun _ _ => ?_)⟩
  exact card_filter_le ..

def load (F : Calendar) (n : ℕ) := Nat.find (bounded F n)

lemma pays_load (F : Calendar) (n : ℕ) : Pays F n (load F n) := Nat.find_spec (bounded F n)

lemma Pays.le (h : Pays F n k) : load F n ≤ k := Nat.find_min' (bounded F n) h

lemma load_copy (he : ∀ i ≤ n, G i = F i) : load G n = load F n :=
  le_antisymm ((pays_load _ _).copy he).le ((pays_load _ _).copy (fun i hi => (he i hi).symm)).le

def levy (C H : ℕ) := 2000000000 * budget C H

def price (a v : ℕ) := band a + 1 + min (toll a (band a)) (toll a v)

lemma price_bound (hH : 1 ≤ H) :
    (band a+1)*(4*(69*(C*reserve H))) +
      2*(4*min (69*(C*reserve H*toll a (band a)))
        (69*(400000*budget C H*toll a (width (band v))))) ≤ levy C H*price a v := by
  unfold price
  rw [mul_add]
  apply Nat.add_le_add
  · rw [mul_comm (band a+1)]
    exact Nat.mul_le_mul_right _ (by have := budget_large (C:=C) hH; unfold levy; omega)
  rcases le_total (toll a (band a)) (toll a v) with h|h
  · rw [min_eq_left h]
    refine le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 4 (min_le_left ..))) ?_
    simp only [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by
      have := budget_large (C:=C) hH
      unfold levy
      simp only [mul_assoc]
      omega)
  rw [min_eq_right h]
  refine le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 4 (min_le_right ..))) ?_
  have h₁ := Nat.mul_le_mul_left (budget C H) (toll_width a v)
  unfold levy
  rw [mul_left_comm _ 5] at h₁
  simp only [mul_assoc]
  omega

lemma supply_history (h : Fleet C) (hH : 1 ≤ H) (hf : Ready H a F) :
    ∃ P : Finset (Word a), Deck C P ∧
      Bound P (residues a (past F (near a))) (C*reserve H*toll a (band a)) ∧
      Bound P (residues a (past F (range (a/2)))) (C*reserve H) := by
  refine h.provide hH _ _ (card_image_le.trans (hf.volume near_lt)) ?_
  exact card_image_le.trans ((hf.weaken (show a/2 ≤ a by omega) le_rfl).volume
    (fun _ h => mem_range.mp h))

theorem append (h : Fleet C) (hH : 1 ≤ H) (hf : Ready H a F) (hg : Ready D W G)
    (hd : D ≤ H) (hw : W ≤ a) (ha : 1 ≤ a)
    (hb : ∀ u < W, band (a+u) = b) :
    ∃ U : Calendar, (∀ i < a, U i = F i) ∧ ∀ v < W,
      Tile (C*D) (a+v) (U (a+v)) ∧ load U (a+v) ≤ levy C H * price a v + C*load G v := by
  obtain ⟨P,hP,hN,hE⟩ := supply_history h hH hf
  let E (z : Word a) := Trellis.meet P (residues a (past F (near a))) z
  choose σ hs ht using fun j => guard_one (hg.weaken le_rfl hd) hH h.pos hw j E hN
  let U : Calendar := fun n => if n < a then F n else join P (G (n-a)) (σ (band (n-a)))
  have he (i : ℕ) (hi : i < a) : U i = F i := by simp [U,hi]
  have hu (v : ℕ) : U (a+v) = join P (G v) (σ (band v)) := by simp [U]
  refine ⟨U,he,?_⟩
  intro v hv
  have hs' (p : Word a) : σ (band v) p < 2^v := (hs _ p).trans_le (width_fits v)
  refine ⟨by rw [hu]; exact join_tile hP (hg v hv) ha hs',Pays.le ?_⟩
  intro T
  unfold charge
  rw [add_assoc,sum_range_add]
  apply Nat.add_le_add
  · refine le_trans ?_ (price_bound hH)
    rw [hu]
    have h₁ := fun y => hf.span (y:=y) near_lt
    have h₂ := fun y => hf.span (y:=y) (I:=range (a/2)) (fun _ hi => by have := mem_range.mp hi; omega)
    have h₃ := crossing_high (hg v hv) (hv.le.trans hw) h₁ hs' (ht _ _ hv rfl)
    have hc := hf.both T (crossing_low h₂ hE (G v) (σ (band v)))
      (fun t => le_min (crossing_low h₁ hN (G v) (σ (band v)) t) (h₃ t))
    refine le_trans (le_of_eq ?_) hc
    exact sum_congr rfl fun i hi => by rw [he _ (mem_range.mp hi)]
  · exact within hP (fun u _ => hu u) (fun u h' => hb u (h'.trans_lt hv)) (pays_load G v) T

theorem block (h : Fleet C) (hH : 1 ≤ H) (hf : Ready H (k*2^w) F)
    (hg : Ready D (2^w) G) (hd : D ≤ H) (hk : k ≠ 0) :
    ∃ U : Calendar, (∀ i < k*2^w, U i = F i) ∧ ∀ v < 2^w,
      Tile (C*D) (k*2^w+v) (U (k*2^w+v)) ∧
      load U (k*2^w+v) ≤ levy C H * price (k*2^w) v + C*load G v :=
  append h hH hf hg hd (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk))
    (Nat.mul_pos (Nat.pos_of_ne_zero hk) (by positivity)) (fun _ hv => band_block hk hv)

end Erdos749.Fjord
