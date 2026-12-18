import Erdos749.LabelColors

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

open Packets

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

/-!
A fixed number of coordinates, each a union of a fixed number of
Sidon pieces. There is no uniform bound on the radices, and all
choices may depend on the terminal prefix.
-/

def colored (X : Finset ℕ) (t r : ℕ) :=
  ∃ (A : Finset ℕ) (θ b : ℕ → ℕ), Embeds X A θ ∧ A ⊆ range (weight b r) ∧
    (∀ c ∈ range r, 0 < b c) ∧ (∀ c ∈ range r, colors (place b c '' (A : Set ℕ)) t)

lemma colored.cover (h : colored X t r) : cover X 4 r (t^r) := by
  obtain ⟨A,θ,b,he,ha,hb,hc⟩ := h
  have hh (c : ↥(range r)) := hc c c.property
  unfold colors at hh
  choose D hd hw hx using hh
  let Ω := Fintype.piFinset D
  let part (ω : ↥(range r) → Finset ℕ) :=
    X.filter fun x => ∀ c : ↥(range r), place b c (θ x) ∈ (fun n : ℕ => (n:ℤ)) '' (ω c : Set ℕ)
  refine ⟨Ω.image part,card_image_le.trans ?_,?_,?_⟩
  · unfold Ω
    rw [Fintype.card_piFinset]
    exact (prod_le_prod (s := univ) (fun c _ => hd c)).trans (by simp)
  · intro x h
    have hu (c : ↥(range r)) := hx c _ (Set.mem_image_of_mem _ (he.mem _ h))
    choose ω hω h' using hu
    exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨ω,Fintype.mem_piFinset.mpr hω,rfl⟩,
      mem_filter.mpr ⟨h,h'⟩⟩
  · intro F hF
    obtain ⟨ω,hω,rfl⟩ := mem_image.mp hF
    have hsub : part ω ⊆ X := filter_subset _ _
    have hi : (part ω).image θ ⊆ A := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact he.mem x (hsub hx)
    have hu : Embeds (part ω) ((part ω).image θ) θ :=
      ⟨fun _ h => mem_image_of_mem _ h,
        fun _ h _ h' => he.inj _ (hsub h) _ (hsub h'),
        fun _ h _ h' _ h'' _ h₄ => he.add _ (hsub h) _ (hsub h') _ (hsub h'') _ (hsub h₄)⟩
    refine digitCopy.coded (g := 1) ⟨_,θ,b,hu,hi.trans ha,hb,?_⟩
    intro c h
    apply sidon.thin
    have hbc : place b c '' ((part ω).image θ : Set ℕ) ⊆
        (fun n : ℕ => (n:ℤ)) '' (ω ⟨c,h⟩ : Set ℕ) := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2 ⟨c,h⟩
    exact fun _ hx _ hy _ hz _ hw' =>
      two_sidon (hw _ _ (Fintype.mem_piFinset.mp hω ⟨c,h⟩))
        _ (hbc hx) _ (hbc hy) _ (hbc hz) _ (hbc hw')

end Erdos749.Label
