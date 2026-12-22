import Erdos749.GlacierPeel

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Use all translated reflected probes F ∩ (i-S), with multiplicity.
The squared sizes give the exact Toeplitz form, including its diagonal.
-/

lemma fiber_count (F S : Finset ℕ) (i : ℕ) :
    (solutions F S i).card = (window F S i).card := by
  refine le_antisymm (card_le_card_of_injOn Prod.fst ?_ ?_)
    (card_le_card_of_injOn (fun x => (x,i-x)) ?_ ?_)
  · intro p hp
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hp
    exact mem_filter.mpr ⟨hx,_,hy,he⟩
  · intro p hp q hq he
    have := (mem_solutions.mp hp).2
    have := (mem_solutions.mp hq).2
    exact Prod.ext he (by omega)
  · intro x hx
    obtain ⟨hx,a,ha,he⟩ := mem_filter.mp hx
    dsimp only
    rw [show i-x = a by omega]
    exact mem_solutions.mpr ⟨⟨hx,ha⟩,he⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h

lemma size_total (F S : Finset ℕ) :
    ∑ i ∈ pairSum F S, (window F S i).card = F.card * S.card := by
  have hh (p) (hp : p ∈ F ×ˢ S) : total p ∈ pairSum F S := mem_image_of_mem _ hp
  simp_rw [← fiber_count]
  exact (card_eq_sum_card_fiberwise hh).symm.trans (card_product _ _)

lemma squares (F S : Finset ℕ) :
    gram F S (fun _ => 1) = ((∑ i ∈ pairSum F S, (window F S i).card ^ 2 : ℕ) : ℝ) := by
  simp [gram_eq,signal,fiber_count]

def flagged (bad : ℕ → ℕ → Prop) (F : Finset ℕ) :=
  (pairs F).filter fun z => bad z.1 z.2

lemma mass_count (bad : ℕ → ℕ → Prop) (F : Finset ℕ) :
    mass bad F = (flagged bad F).card := by
  have h (Q : Finset Pair) : Q.card = ∑ _ ∈ Q, (1:ℕ) := by simp
  rw [h,flagged,pairs,sum_filter,sum_product]
  simp [mass,degree]

def sheet (F S : Finset ℕ) (bad : ℕ → ℕ → Prop) :=
  (pairSum F S).sigma fun i => flagged bad (window F S i)

lemma sheet_count (F S : Finset ℕ) (bad : ℕ → ℕ → Prop) :
    (sheet F S bad).card = ∑ i ∈ pairSum F S, mass bad (window F S i) := by
  simp [sheet,mass_count,card_sigma]

def column (F : Finset ℕ) (bad : ℕ → ℕ → Prop) (p : Pair) :=
  (flagged bad F).filter fun z => z.1+p.1=z.2+p.2

def stream (F S : Finset ℕ) (bad : ℕ → ℕ → Prop) :=
  (pairs S).sigma fun p => column F bad p

lemma sheet_le (F S : Finset ℕ) (bad : ℕ → ℕ → Prop) :
    (sheet F S bad).card ≤ (stream F S bad).card := by
  let f : (Σ _ : ℕ, Pair) → (Σ _ : Pair, Pair) :=
    fun z => ⟨(z.1-z.2.1,z.1-z.2.2),z.2⟩
  apply card_le_card_of_injOn f
  · rintro ⟨i,x,y⟩ hz
    obtain ⟨hp,hq⟩ := mem_filter.mp (mem_sigma.mp hz).2
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx,a,ha,he⟩ := mem_filter.mp hx
    obtain ⟨hy,b,hb,hf⟩ := mem_filter.mp hy
    dsimp only [f] at *
    rw [show i-x=a by omega,show i-y=b by omega]
    exact mem_sigma.mpr ⟨mem_product.mpr ⟨ha,hb⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hq⟩,he.trans hf.symm⟩⟩
  · rintro ⟨i,x,y⟩ hz ⟨j,u,v⟩ hw he
    have hl := (mem_product.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1
    have hr := (mem_product.mp (mem_filter.mp (mem_sigma.mp hw).2).1).1
    obtain ⟨a,_,ha⟩ := (mem_filter.mp hl).2
    obtain ⟨b,_,hb⟩ := (mem_filter.mp hr).2
    have h₁ := congrArg (fun z : (Σ _ : Pair, Pair) => z.1) he
    have h₂ := congrArg (fun z : (Σ _ : Pair, Pair) => z.2) he
    simp only [f, Prod.mk.injEq] at h₁ h₂ ha hb
    obtain ⟨rfl,rfl⟩ := h₂
    rw [show i=j by omega]

end Erdos749.Glacier
