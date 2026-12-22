import Erdos749.CoralSpool

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Orchard

lemma collect {α : Type} [Nonempty α] (ok : ℕ → α → Prop) (Z : ℕ → α → Finset F)
    (bound : ∀ i, ∃ U, ∀ a, (Z i a).card ≤ U)
    (h : ∀ a : ℕ → α, (∀ᶠ i in W, ok i (a i)) →
      ∃ s : Set S, s.Countable ∧ ∀ x : ℕ → F, (∀ᶠ i in W, x i ∈ Z i (a i)) → lift x ∈ s) :
    ∃ B, ∀ᶠ i in W, ∀ a, ok i a → (Z i a).card ≤ B := by
  by_contra! hB
  have hmax : ∀ᶠ i in W, ∃ a : α, ok i a ∧ ∀ b, ok i b → (Z i b).card ≤ (Z i a).card := by
    have hh : ∀ᶠ i in W, ∃ a : α, ok i a ∧ 0 < (Z i a).card := by
      simpa using hB 0
    filter_upwards [hh] with i hi
    let V := {n | ∃ a, ok i a ∧ (Z i a).card = n}
    obtain ⟨U,hu⟩ := bound i
    obtain ⟨a,ha,-⟩ := hi
    have hv : V.Finite := (Set.finite_Iic U).subset (by
      rintro n ⟨b,_,rfl⟩; exact hu b)
    obtain ⟨n,⟨b,hb,rfl⟩,hn⟩ := Set.exists_max_image V id hv ⟨_,a,ha,rfl⟩
    exact ⟨b,hb,fun c hc => hn _ ⟨c,hc,rfl⟩⟩
  obtain ⟨a,ha⟩ := choose_event hmax
  obtain ⟨s,hs,hx⟩ := h a (ha.mono fun _ h => h.1)
  obtain ⟨B,hB'⟩ := handle hs hx
  have hh : ∀ᶠ i in W, ∃ b : α, ok i b ∧ B < (Z i b).card := by
    simpa using hB B
  obtain ⟨i,hi,hu,b,hb,hb'⟩ := (ha.and (hB'.and hh)).exists
  exact hb'.not_ge ((hi.2 b hb).trans hu)

def reps (X : Finset F) (T : F) := X.filter (fun x => T/x ∈ X)

namespace Rig
variable {p : Pattern d n} {q : Pace} (g : Rig p q)

def Lifted (X : ℕ → Bool → Finset F) :=
  ∀ b, ∀ x : ℕ → F, (∀ᶠ i in W, x i ∈ X i b) → g.ok b (lift x)

lemma projection {X : ℕ → Bool → Finset F} (h : g.Lifted X) (b : Bool)
    (u : ℕ) {z : ℕ → F}
    (hz : ∀ᶠ i in W, z i ∈ (X i b).image (p.snap (q.step i) u)) :
    g.stratum b u (lift z) := by
  obtain ⟨x,hx⟩ := choose_event (P := fun i x => x ∈ X i b ∧
    p.snap (q.step i) u x = z i) (hz.mono fun i hi => mem_image.mp hi)
  have he := h b x (hx.mono fun _ hi => hi.1)
  exact ⟨_,he,(p.snap_lift q he.1 u).symm.trans (lift_eq.mpr (hx.mono fun _ hi => hi.2))⟩

theorem returns {X : ℕ → Bool → Finset F} (h : g.Lifted X) (b : Bool)
    {u : ℕ} (hu : u ≤ n) :
    ∃ B, ∀ᶠ i in W, ∀ T, (reps ((X i b).image (p.snap (q.step i) u)) T).card ≤ B := by
  let Y (i : ℕ) := (X i b).image (p.snap (q.step i) u)
  suffices hh : ∃ B, ∀ᶠ i in W, ∀ T, True → (reps (Y i) T).card ≤ B from by simpa [Y] using hh
  refine collect (fun _ _ => True) (fun i T => reps (Y i) T)
    (fun i => ⟨(Y i).card,fun _ => card_filter_le ..⟩) ?_
  intro T _
  refine ⟨g.self b u (lift T),g.self_small b hu _,?_⟩
  intro x hx
  refine ⟨g.projection h b u (hx.mono fun i hi => (mem_filter.mp hi).1),?_⟩
  have he : lift T / lift x = lift (fun i => T i / x i) := (Germ.coe_div T x).symm
  rw [he]
  exact g.projection h b u (hx.mono fun i hi => (mem_filter.mp hi).2)

end Rig

end Erdos749.Coral
