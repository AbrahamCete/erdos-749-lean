import Erdos749.ApexCrowd
import Erdos749.ApexDelta

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

def ban (W T : V) := W ∪ T.image (· / 2) ∪ image₂ (· - ·) T W

lemma clean (ha : a ∉ ban W T) : a ∉ W ∧ Loose T (insert a W) a := by
  refine ⟨fun h => ha (mem_union_left _ (mem_union_left _ h)),?_⟩
  intro m hm b hb he
  rcases mem_insert.mp hb with rfl|hb
  · exact ha (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨m,hm,by omega⟩)))
  exact ha (mem_union_right _ (mem_image₂.mpr ⟨m,hm,b,hb,by omega⟩))

lemma ban_size (W T) :
    (ban W T).card ≤ W.card + T.card + T.card*W.card :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) (card_image₂_le _ _ _))

structure Room (W Y T : V) (z : ℕ) : Prop where
  sz : 16 ≤ z
  core : W.card ≤ z^11
  used : Y.card ≤ z
  marks : T.card ≤ z
  heat : (hot W Y).card ≤ Y.card*z^6

def traps (W Y T : V) := T ∪ plus Y Y ∪ hot W Y

def screen (W Y T : V) (z : ℕ) := ban (W ∪ Y) (traps W Y T) ∪ poor W Y z

lemma Room.volume (h : Room W Y T z) : 4*(screen W Y T z).card + 2 ≤ z^20 := by
  have hz : 16 ≤ z := h.sz
  have hp : 0 < z := by omega
  have mono {i j : ℕ} (u : i ≤ j) : z^i ≤ z^j := Nat.pow_le_pow_right hp u
  have zh (i : ℕ) : 16*z^i ≤ z^(i+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hz
  have hv : (poor W Y z).card ≤ z^17 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < z^6)
    exact (poor_size W Y z).trans ((Nat.mul_le_mul (Nat.mul_le_mul h.used h.core)
      h.core).trans (by ring_nf;exact le_rfl))
  have hw : (W ∪ Y).card ≤ 2*z^11 :=
    (card_union_le _ _).trans ((Nat.add_le_add h.core
      (h.used.trans (by simpa using mono (show 1≤11 by decide)))).trans (by omega))
  have ht : (traps W Y T).card ≤ 3*z^7 := by
    have hu := (card_union_le (T ∪ plus Y Y) (hot W Y)).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h.marks
        ((card_image₂_le _ _ _).trans (Nat.mul_le_mul h.used h.used))))
        (h.heat.trans (Nat.mul_le_mul_right _ h.used)))
    rw [← sq,← pow_succ'] at hu
    norm_num only at hu
    exact hu.trans (by have := mono (show 2≤7 by decide)
                       have hu' := mono (show 1≤7 by decide)
                       rw [pow_one] at hu'
                       omega)
  have he := (card_union_le (ban (W ∪ Y) (traps W Y T)) (poor W Y z)).trans
    (Nat.add_le_add ((ban_size _ _).trans
      (Nat.add_le_add (Nat.add_le_add hw ht) (Nat.mul_le_mul ht hw))) hv)
  rw [show 3*z^7*(2*z^11)=6*z^18 by ring] at he
  have h₁ := mono (show 11≤18 by decide)
  have h₂ := mono (show 7≤18 by decide)
  have h₃ := mono (show 17≤18 by decide)
  have h₄ := zh 18
  have h₅ := zh 19
  have h₆ := mono (show 0≤18 by decide)
  norm_num only [pow_zero] at h₄ h₅ h₆
  simpa only [screen] using
    (show 4*(ban (W ∪ Y) (traps W Y T) ∪ poor W Y z).card+2 ≤ z^20 by omega)

lemma escape (h : 4*X.card+2 ≤ n) : ∃ a b, a < b ∧ a+b=n ∧ a ∉ X ∧ b ∉ X := by
  let U := X ∪ X.image (n-·)
  have he : U.card ≤ X.card + X.card := (card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)
  have hu : ¬ range (n/2) ⊆ U := by
    intro g
    have gg := card_le_card g
    rw [card_range] at gg
    omega
  obtain ⟨a,ha,hx⟩ := not_subset.mp hu
  rw [mem_range] at ha
  exact ⟨a,n-a,by omega,by omega,fun he => hx (mem_union_left _ he),
    fun he => hx (mem_union_right _ (mem_image.mpr ⟨n-a,he,by omega⟩))⟩

lemma Room.pick (h : Room W Y T z) (hn : n ∈ T) (hk : z^20 ≤ n) :
    ∃ a b, Fresh (W ∪ Y) T n a b ∧ a ∉ poor W Y z ∧ b ∉ poor W Y z ∧
      Loose (traps W Y T) (insert a (W ∪ Y)) a ∧
      Loose (traps W Y T) (insert b (W ∪ Y)) b := by
  obtain ⟨a,b,he,hs,ha,hb⟩ := escape (h.volume.trans hk)
  simp only [screen,mem_union,not_or] at ha hb
  obtain ⟨ha',la⟩ := clean ha.1
  obtain ⟨hb',lb⟩ := clean hb.1
  have ht : T ⊆ traps W Y T := subset_union_left.trans subset_union_left
  exact ⟨a,b,⟨hn,hs,he,ha',hb',fun _ g => la _ (ht g),fun _ g => lb _ (ht g)⟩,ha.2,hb.2,la,lb⟩

end Erdos749.Moment.Apex
