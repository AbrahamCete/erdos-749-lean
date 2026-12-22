import Erdos749.CedarPattern

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Reset one fresh address per affected coordinate, even when both
sides have an active guard there. Conditioning on the unreset portion
avoids assuming that the two contributions are separately fixed. -/

theorem partial_reset {A B : Type} [Zero B] {V Z : Finset A} {R : Finset B}
    {E F : Finset (A → B)}
    (h : E ⊆ tables V R) (hs : Z ⊆ V)
    (he : ∀ f ∈ E, ∀ g ∈ E, (∀ i ∉ Z, f i = g i) → f = g)
    (hf : ∀ f ∈ E, ∀ g ∈ tables V R, (∀ i ∉ Z, f i = g i) → g ∈ F) :
    E.card * R.card^Z.card ≤ F.card := by
  let merge (b : (A → B) × (A → B)) (i : A) := if i ∈ Z then b.2 i else b.1 i
  rw [← tables_card,← card_product]
  apply card_le_card_of_injOn merge
  · intro b hb
    obtain ⟨hb1,hb2⟩ := mem_product.mp hb
    have hh := tables_mem.mp (h hb1)
    have hh' := tables_mem.mp hb2
    apply hf _ hb1
    · apply tables_mem.mpr
      constructor
      · intro i hi
        unfold merge;split
        next hs => exact hh'.1 _ hs
        next => exact hh.1 i hi
      · intro i hi
        have hn : i ∉ Z := fun hi' => hi (hs hi')
        simp [merge,hn,hh.2 _ hi]
    · intro i hi; simp [merge,hi]
  · intro b hb c hc eq
    obtain ⟨hb1,hb2⟩ := mem_product.mp hb
    obtain ⟨hc1,hc2⟩ := mem_product.mp hc
    apply Prod.ext
    · exact he _ hb1 _ hc1 (fun i hi => by simpa [merge,hi] using congrFun eq i)
    · ext i
      by_cases hi : i ∈ Z
      · simpa [merge,hi] using congrFun eq i
      · rw [(tables_mem.mp hb2).2 _ hi,(tables_mem.mp hc2).2 _ hi]

namespace Plan

variable (P : Plan c)

def pick (σ : P.Kind T S s Y) (i : ℕ) : Gate :=
  if h : P.New σ i then h.choose.val else (true,s)

def slots (σ : P.Kind T S s Y) (t x : Tape p) : Finset (Address p) :=
  (P.alerts σ).image fun i => (P.stamp T S t x (P.pick σ i),i)

variable {σ : P.Kind T S s Y}

omit [Fact p.Prime] in
lemma pick_ok (h : P.New σ i) :
    P.pick σ i ∈ P.gates T S s ∧ i ∈ (P.pick σ i).band T S ∧
      ∀ hj : P.pick σ i ∈ P.gates T S s, σ ⟨P.pick σ i,hj⟩ = none := by
  rw [pick,dite_eq_left h]
  exact ⟨h.choose.property,h.choose_spec.2,fun _ => h.choose_spec.1⟩

lemma slots_card (h : Far T S s) (σ : P.Kind T S s Y) (t x : Tape p) :
    (P.slots σ t x).card = s + (P.vacant σ).card := by
  rw [slots,card_image_of_injOn (by intro i _ j _ he;exact congrArg Prod.snd he),P.n_alerts h]

lemma slots_hit {j : Gate} (h : Far T S s)
    (hh : (P.stamp T S t y j,i) ∈ P.slots σ t x) :
    i ∈ P.alerts σ ∧ j = P.pick σ i ∧ P.stamp T S t x (P.pick σ i) = P.stamp T S t y j := by
  obtain ⟨a,ha,he⟩ := mem_image.mp hh
  obtain ⟨h0,rfl⟩ := Prod.mk.inj he
  exact ⟨ha,(P.stamp_eq h h0).symm,h0⟩

lemma loaded (_h : Far T S s) (hT : P.Loaded B T) (hS : P.Loaded B S)
    (hs : ∀ i ∈ P.alerts σ, P.New σ i) (t x : Tape p) : P.slots σ t x ⊆ B := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨hj,hj',-⟩ := P.pick_ok (hs i hi)
  have he : P.Loaded B ((P.pick σ i).side T S) := by unfold Gate.side;split <;> assumption
  exact he _ (P.active hj) _ _ hj'

lemma protects (h : Far T S s) (he : P.record T S s Y t x = σ)
    (hs : ∀ i ∈ P.alerts σ, P.New σ i) (hy : y ∈ Y) (j : Gate) (i : ℕ) :
    (P.stamp T S t y j,i) ∉ P.slots σ t x := by
  intro hh
  obtain ⟨hi,hj,he'⟩ := P.slots_hit h hh
  obtain ⟨hp,-,hv⟩ := P.pick_ok (hs _ hi)
  exact (P.missing (T:=T) (S:=S) (j:=⟨P.pick σ i,hp⟩) (Y:=Y) (t:=t) (x:=x)).mp
      (by rw [he];exact hv hp) _ hy (by rwa [hj] at he')

end Plan

end Erdos749.Cedar
