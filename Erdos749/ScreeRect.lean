import Erdos749.BasaltResults

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

/-! Each two-hit receipt has two orientations. Charge both against the
nontrivial alternatives to one fixed ordered representation. -/

def box (F S : Finset ℕ) :=
  S.sigma fun d => hits F d ×ˢ hits F d

def alternatives (F : Finset ℕ) :=
  (F ×ˢ F).sigma fun a => (solutions F F (a.1 + a.2)).erase a

lemma alternatives_le (hc : height F ≤ C) :
    (alternatives F).card ≤ F.card^2 * (C-1) := by
  rw [alternatives,card_sigma,sq,← card_product,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  rw [card_erase_of_mem (mem_solutions.mpr ⟨mem_product.mp hp,rfl⟩)]
  exact Nat.sub_le_sub_right ((le_height F _).trans hc) _

def turn (e : Bool) (x y d : ℕ) : Pair :=
  if e then (x+d,y) else (x,y+d)

def tag : Bool × (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : Pair, Pair)
  | (e,⟨d,(x,y)⟩) => ⟨turn e x y d,turn (!e) x y d⟩

lemma tag_mem (e : Bool) {z : Σ _ : ℕ, ℕ × ℕ} (h : z ∈ box F S) :
    tag (e,z) ∈ alternatives F := by
  obtain ⟨d,x,y⟩ := z
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp h).2
  obtain ⟨h₁,hd,h₂⟩ := mem_filter.mp hx
  obtain ⟨h₃,-,h₄⟩ := mem_filter.mp hy
  change 0 < d at hd
  cases e <;> simp only [tag,turn,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,alternatives,mem_sigma,mem_product,mem_erase,mem_solutions,
    ne_eq,Prod.mk.injEq] <;> exact ⟨⟨by assumption,by assumption⟩,by omega,
      ⟨by assumption,by assumption⟩,by omega⟩

lemma doubled (F S : Finset ℕ) :
    2 * ∑ d ∈ S, (hits F d).card^2 ≤ (alternatives F).card := by
  have he : 2 * ∑ d ∈ S, (hits F d).card^2 = ((univ : Finset Bool) ×ˢ box F S).card := by
    simp [box,card_sigma,sq]
  rw [he]
  refine card_le_card_of_injOn tag (fun z hz => tag_mem _ (mem_product.mp hz).2) ?_
  rintro ⟨e,⟨d,x,y⟩⟩ hz ⟨f,⟨r,u,v⟩⟩ hw he
  have h₁ : 0 < d :=
    (mem_filter.mp (mem_product.mp (mem_sigma.mp (mem_product.mp hz).2).2).1).2.1
  have h₂ : 0 < r :=
    (mem_filter.mp (mem_product.mp (mem_sigma.mp (mem_product.mp hw).2).2).1).2.1
  have hh := congrArg (fun z : Σ _ : Pair, Pair => (z.1,z.2)) he
  cases e <;> cases f <;> simp [tag,turn] at hh
  all_goals
    have : d = r := by omega
    have : x = u := by omega
    have : y = v := by omega
    subst r u v
    first | rfl | omega

def load (F : Finset ℕ) (d : ℕ) : ℝ := (hits F d).card

lemma diagonal (hc : height F ≤ C) (S : Finset ℕ) :
    2 * ∑ d ∈ S, (load F d)^2 ≤ (F.card:ℝ)^2 * ((C-1:ℕ):ℝ) := by
  unfold load
  exact_mod_cast (doubled F S).trans (alternatives_le hc)

end Erdos749.Scree
