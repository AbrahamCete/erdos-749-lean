import Erdos749.AtollBallast

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Atoll
open Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-- A balanced packet: every ordinary input has at most 1/k the log
width of one ordinary output. The *entire* exceptional volume on
either side costs at most 1/k of the log width of the output bank. -/
theorem balanced (k r : ℕ) (hr : 16*k^2+2 ≤ r) :
    ∃ t B : ℕ, ∃ J : List ℕ, 0 < t ∧ k ≤ t ∧ (∀ j ∈ J, Eligible k t j) ∧
      ∀ᶠ m : ℕ in atTop, ∃ L D N P X Y, Swap k t r m B J L D N P X Y := by
  obtain ⟨t,n,e,ht,hkt,J,I,O,hp⟩ := plan hr
  let K := 2*(J.length+I.length+r+O.length)
  obtain ⟨H,hH⟩ := launch (wheel_fine (k := 0) e ht (by simpa)) (number e) K
  refine ⟨t,H^K,J,ht,hkt,hp.eligible,?_⟩
  filter_upwards [hH,eventually_gt_atTop 0] with m hm hmp
  obtain ⟨U,P,ha⟩ := hm
  exact hp.pass hmp ha le_rfl

variable {X Y S T : Finset ℕ} {W A Z : ℕ → Finset ℕ}
    {J : List ℕ} {P : ℕ → Finset ℕ}

lemma overlay (h : Blown L B X Z) (hl : 0 < L)
    (hs : ∀ j ∈ J, Supply m P j) :
    Blown (breadth m J * L) B (rack m P X J) (fun s => rack m P (Z s) J) := by
  obtain ⟨ha,hc,hd⟩ := fleet m hs
  rw [rack_split]
  simp_rw [rack_split m J P (Z _)]
  exact h.stack hl ha hc hd.positive

structure Menu (N B : ℕ) (F G A W V : ℕ → Finset ℕ) : Prop where
  start : Blown N B (F 0) F
  finish : Blown N B (G 0) G
  left : Blown N B (A 0) A
  center : Blown N B (W 0) W
  right : Blown N B (V 0) V
  outward : ∀ s, Trip N (W s) (A s) (F s) (bill B s s)
  inward : ∀ s, Trip N (W s) (V s) (G s) (bill B s s)
  contacts : ∀ s t,
    Calm N (F s) (A t) (bill B s t) ∧ Calm N (A s) (W t) (bill B s t) ∧
    Calm N (W s) (V t) (bill B s t) ∧ Calm N (V s) (G t) (bill B s t)

lemma menu_of (h : Passage N X Y B) (hx : Blown N B X Z) (hy : Blown N B Y A) :
    ∃ F W V, Menu N B Z A F W V := by
  obtain ⟨w,a,v,hw,ha,hv⟩ := h
  obtain ⟨W,hW⟩ := inflate ha.start hw
  obtain ⟨F,hF⟩ := inflate ha.half ha.halfway
  obtain ⟨V,hV⟩ := inflate hv.half hv.halfway
  have hp := ha.start.positive
  exact ⟨F,W,V,by rwa [hx.start],by rwa [hy.start],by rwa [hF.start],
    by rwa [hW.start],by rwa [hV.start],ha.swell hW hF hx,hv.swell hW hV hy,
    fun s t => ⟨ha.second.swap.swell hx hF hp s t,ha.first.swap.swell hF hW hp s t,
      hv.first.swell hW hV hp s t,hv.second.swell hV hy hp s t⟩⟩

theorem Swap.menu (h : Swap k t r m B J L D N P X Y) :
    ∃ Z T A W V, Blown L B X Z ∧ Blown D B Y T ∧
      Menu N B (fun s => rack m P (Z s) J)
        (fun s => rack m P (T s) (List.replicate r t)) A W V := by
  obtain ⟨Z,hZ⟩ := inflate h.extra.2 h.extra.1
  obtain ⟨T,hT⟩ := inflate h.reserve.2 h.reserve.1
  have hz : Blown N B (rack m P X J) (fun s => rack m P (Z s) J) := by
    rw [h.left]
    exact overlay hZ h.extra.2.positive fun j hj => h.ordinary j (List.mem_cons_of_mem _ hj)
  have ht : Blown N B (rack m P Y (List.replicate r t))
      (fun s => rack m P (T s) (List.replicate r t)) := by
    rw [h.right,←breadth_repeat]
    apply overlay hT h.reserve.2.positive
    intro j hj
    rw [(List.mem_replicate.mp hj).2]
    exact h.ordinary _ List.mem_cons_self
  obtain ⟨A,W,V,hm⟩ := menu_of h.patch hz ht
  exact ⟨Z,T,A,W,V,hZ,hT,hm⟩

end Erdos749.Atoll
