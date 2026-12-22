import Erdos749.ReefAtlas

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {g : Pattern d n} {U : Bool → Fin n → Finset ℕ}
    {X : Bool → Finset F} {τ : Bool → Fin n → F}

theorem buy [NeZero R] (hg : Fine g k) (hm : 0 < m)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R)
    (hX : g.Fused m B X) (K : ℕ) :
    ∃ U τ, Tags m g τ ∧ Allowed g c X τ U ∧ Narrow (g.radix m) U (d^K) ∧
      (∀ b i, Rich (g.radix m i) (U b i) ((2*d^K*B)^2)) ∧
      (∀ b i, Calm (g.radix m i) (U b i) (U b i) B) := by
  let Z (b : Bool) (i : Fin n) := Classical.choice (alphabet hg hm hR c hX b i)
  choose U hu hw ht using fun b i =>
    select_window (Z b i).valid (Nat.zero_lt_of_lt (rad_gt hg hm i)) (pow_pos g.pos K)
  exact ⟨U,fun b i => (Z b i).tag,fun b i => (Z b i).tag_mem,
    fun b i x hx => (Z b i).allowed x (hu b i hx),hw,
    fun b i => (Z b i).square.select (ht b i),fun b i => (Z b i).cap.smaller (hu b i)⟩

lemma Gallery.add_one {book : Finset (Bool → Ports g)} (h : Gallery m B book X) :
    Gallery m (B+1) book X :=
  ⟨⟨h.volume,fun b u hu T => (h.self b u hu T).trans (Nat.le_succ _),
    fun z hz => (h.arc z hz).trans (Nat.le_succ _)⟩,fun v hv t ht z hz =>
    (h.shows v hv t ht z hz).trans (Nat.le_succ _)⟩

def ticket (n B D : ℕ) := toll n B D * toll n B D + 16384 + 128*B

theorem kit [NeZero R] (hg : Fine g k) (hm : 0 < m)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R)
    (hX : Gallery m B (atlas g K) X) (hb : 0 < B) :
    ∃ U P, Atlas (m*d) (g.radix m) K (ticket n B (d^K)) U P := by
  obtain ⟨U,τ,ht,h,hw,hr,hc⟩ := buy hg hm hR c hX.toFused K
  choose P hp hh using anchors hg hm hR c hX ht h
  refine ⟨U,P,by unfold ticket; omega,fun i => Nat.zero_lt_of_lt (rad_gt hg hm i),hp,?_⟩
  intro I e he
  have ha (b) := Trip.stop_short (access hg hm hb hw hr hc I e he b)
  have hy : Trip (size (g.radix m) I) (raw (g.radix m) U I e) (clean (g.radix m) U I e)
      (clean (g.radix m) U I e) (ticket n B (d^K)) :=
    ((ha false).stack (ha true)).weaken (by unfold ticket;omega)
  split
  next ho =>
    obtain ⟨hs,_,ht'⟩ := hp I ho
    exact hy.change_goal (ht'.weaken (by unfold ticket;omega)) hs
      ((hh I ho e (pair_later he)).weaken (Nat.le_add_left ..))
  next => exact hy

theorem launch (hg : Fine g k) (hd : n ≤ d) (K : ℕ) :
    ∃ H, ∀ᶠ m : ℕ in atTop, ∃ U P, Atlas (m*d) (g.radix m) K H U P := by
  obtain ⟨B,hB⟩ := gallery hd (atlas g K)
  refine ⟨ticket n (B+1) (d^K),?_⟩
  filter_upwards [hB,eventually_gt_atTop 0] with m h hm
  obtain ⟨X,hx⟩ := h
  let R := 3^(m*d)-1
  let _ : NeZero R := ⟨by
    have := one_lt_pow₀ (by decide : 1 < 3) (Nat.mul_pos hm g.pos).ne'
    unfold R; omega⟩
  obtain ⟨c⟩ := Cyclic.make (Nat.mul_pos hm g.pos) (R := R) rfl
  exact kit hg hm rfl c hx.add_one (Nat.succ_pos B)

end Erdos749.Reef
