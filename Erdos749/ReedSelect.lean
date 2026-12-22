import Erdos749.ReedMask

/-! Simultaneous high panels for arbitrary compressed catalogues.
Coverage and every peak are properties of the same single realization. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

open Draw Real

def links {K : Type*} [Field K] (B C : Finset K) (z : K) :=
  (B ×ˢ C).filter fun b => b.1 * b.2 = z

variable {I J K : Type*} [Field K] [Fintype K]

lemma link_cost (S : Finset (Vertex I K)) (A : Finset I) (z : I → I → K) :
    ∑ i ∈ A, ∑ j ∈ A, #(links (slice S i) (slice S j) (z i j)) ≤ #(arrows S z) := by
  let f (a : Vertex I K × Vertex I K) := (a.1.1,a.2.1)
  rw [← sum_product']
  refine le_trans (b := ∑ b ∈ A ×ˢ A, #((arrows S z).filter (fun a => f a = b))) ?_ ?_
  · refine sum_le_sum fun b _ => ?_
    refine card_le_card_of_injOn (fun a => ((b.1,a.1),(b.2,a.2))) ?_ ?_
    · rintro ⟨x,y⟩ h
      obtain ⟨hp,he⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_arrows.mpr ⟨mem_slice.mp hx,mem_slice.mp hy,he⟩,rfl⟩
    · intro a _ a' _ he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1.2 he.2.2
  · rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _

structure Menu (A : Finset I) (B : Finset J) (X : Finset (I → J → Finset K))
    (v u : ℕ) : Prop where
  size : ∀ F ∈ X, ∀ i ∈ A, ∀ j ∈ B, #(F i j) ≤ v
  overlap : ∀ F ∈ X, ∀ i ∈ A, ∀ j ∈ B, ∀ j' ∈ B, j ≠ j' → #(F i j ∩ F i j') ≤ u

/-- A single collection of high factors. -/
structure Ports (A : Finset I) (B : Finset J) (X : Finset (I → J → Finset K))
    (Z : Finset (I → I → K)) (ε : ℝ) (M E : ℕ) (S : Finset (Vertex I K)) : Prop where
  inside : S ⊆ base K A
  hits : ∀ F ∈ X, ∑ i ∈ A, ∑ j ∈ B, #(slice S i ∩ F i j) ≤ M
  pairs : ∀ z ∈ Z, ∑ i ∈ A, ∑ j ∈ A, #(links (slice S i) (slice S j) (z i j)) ≤ E
  cover : ∀ i ∈ A, ∀ j ∈ A, (#(holes S i j) : ℝ) < ε * ↑(Fintype.card K - 1)

def allowance (a r c b : ℕ) (L p ε : ℝ) :=
  r * exp (-L) + c * (2 * exp (-L)) +
    ↑(a * a) * exp (-((↑((b - 3) / 2) : ℝ) * p ^ 2)) / ε

def edgePrice (a m k : ℕ) := 2 * (m + k * 3 * (2*a)) + 2 * a

theorem select {A : Finset I} {B : Finset J} {X : Finset (I → J → Finset K)}
    {v u m k : ℕ} {p t L ε : ℝ} (Z : Finset (I → I → K)) (h : Menu A B X v u)
    (R : Rates (#A * (Fintype.card K - 1)) (2 * #A) (#A * (#B * v)) p t L m k)
    (he : 0 < ε) (hc : allowance #A #X #Z (Fintype.card K) L p ε < 1) :
    ∃ S, Ports A B X Z ε (m + #A * (#B * #B * u)) (edgePrice #A m k) S := by
  let T := base K A
  let F := X.image (mask A B)
  let G := Z.image (castNet T)
  have hr : Rates #T (2 * #A) (#A * (#B * v)) p t L m k := by
    rwa [show #T = _ from card_base (K:=K) A]
  have ha : ∀ x ∈ F, x ⊆ T ∧ #x ≤ #A * (#B * v) := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    exact mask_size (h.size f hf)
  have hb : ∀ g ∈ G, Fair T (2 * #A) g := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact arc_fair _ _
  have h₁ : (#F : ℝ) ≤ #X := by exact_mod_cast (show #F ≤ #X from card_image_le)
  have h₂ : (#G : ℝ) ≤ #Z := by exact_mod_cast (show #G ≤ #Z from card_image_le)
  have h₃ := add_le_add (mul_le_mul_of_nonneg_right h₁ (exp_pos (-L)).le)
    (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2 * exp (-L) by positivity))
  obtain ⟨S,hs,hp,hf,hg⟩ := sieve hr ha hb (cost:=cost A ε)
    (fun _ _ => cost_pos _ he _)
    ((add_le_add h₃ (cost_avg _ he R.pos R.prob)).trans_lt hc)
  refine ⟨S,hs,?_,?_,fun _ hi _ hj => cost_limit he hp hi hj⟩
  · intro f hfx
    refine (mask_price hs (h.overlap f hfx)).trans (Nat.add_le_add_right ?_ _)
    convert hf _ (mem_image_of_mem _ hfx) using 1
    congr!
  · intro z hz
    exact (link_cost S A z).trans ((arc_price hs z).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hg _ (mem_image_of_mem _ hz))) _))

end Erdos749.Reed
