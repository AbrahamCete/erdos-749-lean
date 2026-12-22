import Erdos749.HearthLanding

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
variable {V₀ : ℕ → Finset ℕ}

def Ample (S : Set ℕ) (V₀ : ℕ → Finset ℕ) (d : ℕ) :=
  ∀ᶠ n in atTop, Ready S V₀ (edge d n) (edge d (n+1)) (2^(n+1)) d

lemma Ready.trim (h : Ready S V₀ M U z d) (hs : A ⊆ S) :
    Ready A V₀ M U z d := by
  have hh : (box A (2*U)).card ≤ (box S (2*U)).card := card_le_card (by
    intro x hx
    obtain ⟨hl,ha⟩ := mem_box.mp hx
    exact mem_box.mpr ⟨hl,hs ha⟩)
  have he : quota A U ≤ quota S U := Nat.mul_le_mul_left _ (Nat.add_le_add_right hh _)
  refine ⟨(Nat.mul_le_mul_right z hh).trans h.reserves,?_⟩
  intro t ht hm hu
  obtain ⟨hp,hq,hr⟩ := h.choices t (hs ht) hm hu
  exact ⟨hp,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)).trans hq,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)).trans hr⟩

lemma Ready.blank (h : Ready S V₀ M U z d) (hd : 1 ≤ d) (hS : box S U = ∅) :
    Stage ∅ S V₀ 0 U z d := by
  have hh (u : ℕ) : load ∅ u = 0 := by
    have hz : ways ∅ ∅ u = 0 := ways_zero (by simp)
    simp [load,hz]
  refine ⟨empty_subset _,by simp,by simp [hS],?_,?_⟩
  · intro u _
    unfold score; rw [hh]; split <;> omega
  · apply (virgin _ (fun u _ => hh u) (fun _ hu => mem_range.mpr (mem_Ico.mp hu).2)
      S U z).trans
    have := h.reserves; omega

/-- At the full cap, no exceptional targets of any size are needed for
the representation upper bound. Only the list demand starts late. -/
theorem plant_tail (hd : 1 ≤ d) (h : Ample S V₀ d) :
    ∃ A : Set ℕ, (∀ u, sumRep A u ≤ 2*d) ∧
      ∀ᶠ t in atTop, t ∈ S → Holds A V₀ t := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  let M := edge d (n+1)
  let T := queue S M
  have ht : T ⊆ S := fun _ h => h.1
  have he : box T M = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact (mem_box.mp hu).2.2.not_gt (mem_box.mp hu).1
  have ha := ((hn n le_rfl).trim ht).blank hd he
  obtain ⟨A,_,hw,hc⟩ := ha.land hd (fun m hm => (hn m (by omega)).trim ht)
  refine ⟨A,fun u => hc u (Nat.zero_le _),?_⟩
  exact (eventually_ge_atTop M).mono fun u hu hs => hw u ⟨hs,hu⟩

/-- Alternatively meet every prescribed sum. A finite initial strip
is exempt from the sharp upper bound, not from representability. -/
theorem plant_all (hd : 1 ≤ d) (h : Ample S V₀ d) :
    ∃ A : Set ℕ, S ⊆ A+A ∧ (∀ᶠ u in atTop, sumRep A u ≤ 2*d) ∧
      ∀ᶠ t in atTop, t ∈ S → Holds A V₀ t := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  let M := edge d n
  let W (t : ℕ) := if t < M then {0} else V₀ t
  let F := insert 0 (box S M)
  have hf : F ⊆ range M :=
    insert_subset (mem_range.mpr (edge_pos d n)) (fun _ hx => mem_range.mpr (mem_box.mp hx).1)
  have ha : Stage F S W (2*M) M (2^n) d := by
    refine ⟨hf,?_,?_,?_,?_⟩
    · exact (card_insert_le _ _).trans (by omega)
    · intro t ht
      refine ⟨0,by simp [W,(mem_box.mp ht).1],Nat.zero_le _,mem_insert_self ..,?_⟩
      rw [Nat.sub_zero]
      exact mem_insert_of_mem ht
    · intro u hu
      unfold score; rw [unlit hf hu]; split <;> omega
    · simp [gauge,pot]
  have hr (m : ℕ) (hm : n ≤ m) :
      Ready S W (edge d m) (edge d (m+1)) (2^(m+1)) d := by
    refine ⟨(hn m hm).reserves,?_⟩
    intro t ht hu hv
    have he : M ≤ edge d m := Nat.pow_le_pow_right (by positivity) hm
    rw [show W t = V₀ t by simp [W,not_lt.mpr (he.trans hu)]]
    exact (hn m hm).choices t ht hu hv
  obtain ⟨A,_,hw,hc⟩ := ha.land hd hr
  refine ⟨A,?_,(eventually_ge_atTop _).mono hc,?_⟩
  · intro t ht
    obtain ⟨x,_,hx,ha,hb⟩ := hw t ht
    exact Set.mem_add.mpr ⟨x,ha,t-x,hb,by omega⟩
  · filter_upwards [eventually_ge_atTop M] with t ht hs
    obtain ⟨x,hx,hx',ha,hb⟩ := hw t hs
    exact ⟨x,by simpa [W,not_lt.mpr ht] using hx,hx',ha,hb⟩

end Erdos749.Hearth
