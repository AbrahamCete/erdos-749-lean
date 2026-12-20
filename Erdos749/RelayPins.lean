import Erdos749.RelayRows
import Erdos749.TaggedPins

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

open Erdos749.Tagged.Scheme (pins flip_sum)

/-- A list of alternative links between a fixed pair of projected shells
is thinned by independent choices at the *upper* endpoints only. Lower
tags may be arbitrary, including tags chosen at a different stage. -/
theorem subset_rate {W V Y : Type} (K : Finset W) (U : Finset V) (S : Finset Y)
    (key : Y → W) (ok : (↥K → ↥U) → Y → Prop)
    (hk : ∀ y ∈ S, key y ∈ K)
    (hp : ∀ y ∈ S, ∀ h : key y ∈ K, ∀ σ τ, ok σ y → ok τ y → σ ⟨key y,h⟩ = τ ⟨key y,h⟩)
    (hi : ∀ σ, Set.InjOn key ↑(S.filter (ok σ))) (n : ℕ) :
    (univ.filter (fun σ => n ≤ (S.filter (ok σ)).card)).card * U.card^n ≤
      S.card^n * Fintype.card (↥K → ↥U) := by
  let F := Fin n → ↥S
  let grp (f : F) := (univ : Finset (↥K → ↥U)).filter fun σ =>
    Function.Injective f ∧ ∀ j, ok σ (f j).val
  have hc : ∀ f : F, (grp f).card * U.card^n ≤ Fintype.card (↥K → ↥U) := by
    intro f
    rcases (grp f).eq_empty_or_nonempty with h|⟨σ,hσ⟩
    · simp [h]
    have hs := (mem_filter.mp hσ).2
    let pos (i : Fin n) : ↥K := ⟨key (f i), hk _ (f i).property⟩
    have hx : Function.Injective pos := by
      intro i j he
      apply hs.1
      apply Subtype.ext
      apply hi σ (mem_filter.mpr ⟨(f i).property,hs.2 i⟩)
        (mem_filter.mpr ⟨(f j).property,hs.2 j⟩)
      exact congrArg Subtype.val he
    have h := pins (grp f) hx (fun τ hτ ρ hρ i => hp _ (f i).property _ _ _
      ((mem_filter.mp hτ).2.2 i) ((mem_filter.mp hρ).2.2 i))
    simpa only [Fintype.card_coe,Fintype.card_fin] using h
  have hs : (univ.filter (fun σ => n ≤ (S.filter (ok σ)).card)) ⊆ univ.biUnion grp := by
    intro σ hσ
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card ↥(S.filter (ok σ)) by
        simpa only [Fintype.card_fin,Fintype.card_coe] using (mem_filter.mp hσ).2)
    let g : F := fun i => ⟨f i, (mem_filter.mp (f i).property).1⟩
    refine mem_biUnion.mpr ⟨g,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_,
      fun i => (mem_filter.mp (f i).property).2⟩⟩
    intro i j he
    exact f.injective (Subtype.ext (congrArg (fun x : ↥S => x.val) he))
  apply (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Finset.sum_mul]
  apply le_trans (sum_le_sum (s := (univ : Finset F)) (fun f _ => hc f))
  simp [F]

namespace Plan
variable (a : Plan) {p k l : ℕ} {R : Row p} {x : Link}

abbrev Draws (k : ℕ) := ↥(a.core.words (a.recent k) k) → ↥(slots k)
def act (k : ℕ) (σ : a.Draws k) (v : Word) : Word :=
  if h : v ∈ a.core.words (a.recent k) k then σ ⟨v,h⟩ else 0
def picked (k : ℕ) (σ : a.Draws k) (x : Link) :=
  a.tag x.1 = a.act k σ (a.lead x.1)
def shelf (k l : ℕ) := a.pool (a.recent k) k l
def hit (R : Row p) (k l : ℕ) (σ : a.Draws k) (x : Link) :=
  (fibre R k l (a.shelf k l) x).filter (a.picked k σ)
def suspects (R : Row p) (k l : ℕ) (σ : a.Draws k) :=
  (a.shelf k l).filter (fun x => a.g+1 ≤ (a.hit R k l σ x).card)

lemma acts (σ : a.Draws k) (v : Word) : a.act k σ v ∈ slots k := by
  unfold act
  split_ifs with h
  · exact (σ ⟨v,h⟩).property
  · apply Cascade.mem_box.mpr
    exact ⟨fun _ _ => pow_pos (by decide) _,fun _ _ => rfl⟩

lemma distinct (R : Row p) (σ : a.Draws k) (x : Link) :
    Set.InjOn (fun y : Link => a.lead y.1) ↑(a.hit R k l σ x) := by
  intro y hy z hz he
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  obtain ⟨hz,pz⟩ := mem_filter.mp hz
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  change a.lead y.1 = a.lead z.1 at he
  have hy' := (a.info (s := a.recent k) (k := k) (mem_product.mp hy).1).2.2
  have hz' := (a.info (s := a.recent k) (k := k) (mem_product.mp hz).1).2.2
  have h : y.1 = z.1 := by rw [hy',py,he,← pz,← hz']
  exact Prod.ext h (aligned_right (a.fit (a.recent k) l _ (mem_product.mp hy).2)
    (a.fit (a.recent k) l _ (mem_product.mp hz).2) (ey.symm.trans ez).1 (fun i _ => congrFun h i))

end Plan

end Erdos749.Relay
