import Erdos749.GlacierWindow

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Two error accounts: K listed failures per displacement, or arbitrary
exceptional ordered pairs E. The first is charged against |S|² and the
second only against |S|.
-/

variable {veto : ListAt} {E : Finset Pair}

lemma off_diagonal (F : Finset ℕ) (hk : ∀ d, (veto d).card ≤ K)
    (h : a ≠ b) : (column F (banned veto) (a,b)).card ≤ K := by
  refine le_trans ?_ (hk (step a b))
  apply card_le_card_of_injOn (fun p => min p.1 p.2)
  · rintro ⟨x,y⟩ hp
    obtain ⟨hz,he⟩ := mem_filter.mp hp
    have hh := (mem_filter.mp hz).2
    dsimp only [banned] at hh he
    have hz' := hh.resolve_left (by omega)
    rw [show step a b = step x y by dsimp [step]; omega]
    exact hz'
  · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    dsimp only at hp' hq' he
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

lemma stream_bound (F S : Finset ℕ) (hk : ∀ d, (veto d).card ≤ K) :
    (stream F S (banned veto)).card ≤ K*S.card^2 + F.card*S.card := by
  have he (a b : ℕ) : (column F (banned veto) (a,b)).card ≤
      K + (if a=b then F.card else 0) := by
    by_cases h : a=b
    · rw [ite_eq_left h]
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine card_le_card_of_injOn Prod.fst
        (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1) ?_
      intro p hp q hq h₁
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      exact Prod.ext h₁ (by omega)
    · rw [ite_eq_right h,add_zero]
      exact off_diagonal F hk h
  rw [stream,card_sigma,pairs,sum_product]
  refine le_trans (sum_le_sum fun a (_ : a ∈ S) =>
    sum_le_sum fun b (_ : b ∈ S) => he a b) ?_
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq]
  have hu : ∑ a ∈ S, (if a ∈ S then F.card else 0) = S.card * F.card := by simp
  rw [hu]
  exact le_of_eq (by ring)

def listed (E : Finset Pair) (x y : ℕ) := (x,y) ∈ E

lemma exception_bound (F S : Finset ℕ) (E : Finset Pair) :
    (sheet F S (listed E)).card ≤ E.card * S.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : Σ _ : ℕ, Pair => (z.2,z.1-z.2.1))
  · rintro ⟨i,x,y⟩ hz
    obtain ⟨hp,hq⟩ := mem_filter.mp (mem_sigma.mp hz).2
    obtain ⟨a,ha,he⟩ := (mem_filter.mp (mem_product.mp hp).1).2
    dsimp only at he ⊢
    rw [show i-x=a by omega]
    exact mem_product.mpr ⟨hq,ha⟩
  · rintro ⟨i,x,y⟩ hz ⟨j,u,v⟩ hw he
    obtain ⟨a,_,ha⟩ := (mem_filter.mp (mem_product.mp
      (mem_filter.mp (mem_sigma.mp hz).2).1).1).2
    obtain ⟨b,_,hb⟩ := (mem_filter.mp (mem_product.mp
      (mem_filter.mp (mem_sigma.mp hw).2).1).1).2
    simp only [Prod.mk.injEq] at he ha hb
    obtain ⟨⟨rfl,rfl⟩,he⟩ := he
    rw [show i=j by omega]

def block (veto : ListAt) (E : Finset Pair) (x y : ℕ) := banned veto x y ∨ (x,y) ∈ E

lemma bill (F S : Finset ℕ) (E : Finset Pair) (hk : ∀ d, (veto d).card ≤ K) :
    ∑ i ∈ pairSum F S, mass (block veto E) (window F S i) ≤
      K*S.card^2 + F.card*S.card + E.card*S.card := by
  rw [← sheet_count]
  refine le_trans ?_ (add_le_add ((sheet_le F S _).trans (stream_bound _ _ hk))
    (exception_bound F S E))
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro z hz
  obtain ⟨hi,hp⟩ := mem_sigma.mp hz
  obtain ⟨hw,hh⟩ := mem_filter.mp hp
  rcases hh with h|h
  · exact mem_union.mpr (.inl (mem_sigma.mpr ⟨hi,mem_filter.mpr ⟨hw,h⟩⟩))
  · exact mem_union.mpr (.inr (mem_sigma.mpr ⟨hi,mem_filter.mpr ⟨hw,h⟩⟩))

end Erdos749.Glacier
