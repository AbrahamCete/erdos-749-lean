import Erdos749.FaultPortfolio

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {A : Set ℕ} {R₀ : Finset (Finset ℕ)}

/-- Stream n base-four output digits, least significant digit first.
Every output prefix of length j can inspect j+d binary input bits.
The input labels, encoders, and choice of message subset are arbitrary. -/
def Delay (F : Finset ℕ) (n d : ℕ) :=
  ∃ data : ℕ → ℕ, ∀ j ≤ n, ∀ x ∈ F, ∀ y ∈ F,
    data x % 2^(d+j) = data y % 2^(d+j) → x % 4^j = y % 4^j

lemma Delay.subset (h : Delay F n d) (hs : G ⊆ F) : Delay G n d := by
  obtain ⟨f,h⟩ := h
  exact ⟨f,fun j hj x hx y hy => h j hj x (hs hx) y (hs hy)⟩

lemma Delay.encode (h : Delay F n d) : Encoded F n d := by
  obtain ⟨f,hf⟩ := h
  intro i _
  let j := n-2^i
  let g := fun x => x % 4^j
  have hh (r : ↥(residues F j)) : ∃ x ∈ F, g x = r.val :=
    mem_image.mp r.property
  choose x hx he using hh
  let q := fun r => f (x r) % 2^(d+j)
  have hi : Function.Injective q := by
    intro r s h
    apply Subtype.ext
    rw [← he,← he]
    exact hf _ (Nat.sub_le ..) _ (hx _) _ (hx _) h
  have hs := card_le_card_of_injOn (s:=(univ : Finset ↥(residues F j)))
    (t:=range (2^(d+j))) q (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity)))
    hi.injOn
  rw [card_univ,Fintype.card_coe,card_range,pow_add] at hs
  exact hs

theorem delay_trade (h : height F ≤ C) (hF : F ⊆ range (4^n))
    (hs : 2^n ≤ 2^b*F.card) (hd : Delay F n d) :
    n < (b+d+1)*2^depth C :=
  encoded_trade h hF hs hd.encode

theorem no_delay (hc : ∀ᶠ t in atTop, sumRep A t ≤ C)
    (hd : ∀ r : ℕ, 0 < r → ∃ᶠ n in atTop, Delay (box A (4^n)) n (n/r)) :
    (A+A).lowerDensity = 0 ∧ ¬Abundant A := by
  apply no_tail hc
  intro r hr
  exact (hd r hr).mono (fun _ hn => ⟨low (box_range ..),hn.encode⟩)

def bank (F : Finset ℕ) (R : Finset (Finset ℕ)) := R.image fun X => X ∩ F

lemma bank_mem {R : Finset (Finset ℕ)} :
    x ∈ (bank F R).biUnion id ↔ x ∈ R.biUnion id ∧ x ∈ F := by
  constructor
  · intro hx
    obtain ⟨_,hu,hv⟩ := mem_biUnion.mp hx
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
    exact ⟨mem_biUnion.mpr ⟨X,hX,(mem_inter.mp hv).1⟩,(mem_inter.mp hv).2⟩
  rintro ⟨hh,hx⟩
  obtain ⟨X,hX,hu⟩ := mem_biUnion.mp hh
  exact mem_biUnion.mpr ⟨X ∩ F,mem_image_of_mem _ hX,mem_inter.mpr ⟨hu,hx⟩⟩

lemma bank_panel (hF : F ⊆ range (4^n))
    (hs : R₀.card ≤ 2^b) (hd : ∀ X ∈ R₀, Delay X n b) :
    Panel F n b (bank F R₀) := by
  refine ⟨card_image_le.trans hs,?_⟩
  intro Y hy
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
  exact ⟨inter_subset_right,low (inter_subset_right.trans hF),
    ((hd X hX).subset inter_subset_left).encode⟩

end Erdos749.Fault
