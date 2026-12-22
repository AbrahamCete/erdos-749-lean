import Erdos749.ReefSquall

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {X Y S T : Finset ℕ} {W A Z : ℕ → Finset ℕ}
    {J D : List ℕ} {P : ℕ → Finset ℕ} {Q : ℕ}

/-- The output stays put. Each other node has its own accuracy
parameter: only the two actual endpoint prices enter any contact. -/
structure PassageMenu (N B : ℕ) (Z : ℕ → Finset ℕ) (Y : Finset ℕ)
    (A W V : ℕ → Finset ℕ) : Prop where
  input : Blown N B (Z 0) Z
  outgoing : Sits N Y ∧ Complete N Y
  left : Blown N B (A 0) A
  center : Blown N B (W 0) W
  right : Blown N B (V 0) V
  outward : ∀ s, Trip N (W s) (A s) (Z s) (bill B s s)
  inward : ∀ s, Trip N (W s) (V s) Y (bill B s s)
  contacts : ∀ s t,
    Calm N (Z s) (A t) (bill B s t) ∧ Calm N (A s) (W t) (bill B s t) ∧
    Calm N (W s) (V t) (bill B s t) ∧ Calm N (V s) Y (bill B s 0)

lemma passage_menu (h : Passage N X Y B) (hx : Blown N B X Z) (hy : Complete N Y) :
    ∃ A W V, PassageMenu N B Z Y A W V := by
  obtain ⟨w,a,v,hw,ha,hv⟩ := h
  obtain ⟨W,hW⟩ := inflate ha.start hw
  obtain ⟨A,hA⟩ := inflate ha.half ha.halfway
  obtain ⟨V,hV⟩ := inflate hv.half hv.halfway
  have hp := ha.start.positive
  have hY := Blown.constant hy hv.final hp B
  exact ⟨A,W,V,by rwa [hx.start],⟨hv.final,hy⟩,by rwa [hA.start],
    by rwa [hW.start],by rwa [hV.start],ha.swell hW hA hx,hv.swell hW hV hY,
    fun s t => ⟨ha.second.swap.swell hx hA hp s t,ha.first.swap.swell hA hW hp s t,
      hv.first.swell hW hV hp s t,hv.second.swell hV hY hp s 0⟩⟩

theorem Exchange.menu (h : Exchange k t m B J D Q N P S) :
    ∃ Z A W V, Blown (Q*Q) B S Z ∧
      PassageMenu N B (fun s => rack m P (Z s) J) (rack m P {0} (t::D)) A W V := by
  obtain ⟨Z,hZ⟩ := inflate h.special.2 h.special.1
  obtain ⟨hs,hc,ht⟩ := fleet m (P := P) (J := J) fun j hj =>
    h.ordinary j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
  have hz : Blown N B (rack m P S J) (fun s => rack m P (Z s) J) := by
    rw [h.incoming,rack_split]
    simp_rw [rack_split m J P (Z _)]
    exact hZ.stack h.special.2.positive hs hc ht.positive
  have ho : Complete N (rack m P {0} (t::D)) := by
    rw [h.outgoing,←breadth.eq_2]
    refine (fleet m ?_).2.1
    intro j hj
    apply h.ordinary
    rcases List.mem_cons.mp hj with rfl|hj
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hj)
  obtain ⟨A,W,V,hm⟩ := passage_menu h.patch hz ho
  exact ⟨Z,A,W,V,hZ,hm⟩

end Erdos749.Reef
