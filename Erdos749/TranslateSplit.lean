import Erdos749.ProjectionBoot

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
A one-step obstruction for arbitrary translated covers, even when the
locations of the copies have no relation to a fixed base.
-/

def extra (F : Finset ℕ) (z : ℕ × ℕ) :=
  if z.1 < z.2 then links F (z.2-z.1) 0 ∪ links F (z.2-z.1) 1 else ∅

lemma extra_small (hc : Cap F (k+1)) (hB : ∀ G ⊆ F, Cap G k → G.card ≤ b)
    (z : ℕ × ℕ) : (extra F z).card ≤ 2*b := by
  rw [extra]
  split
  · have hh (j) : (links F (z.2-z.1) j).card ≤ b :=
      hB _ (filter_subset _ _) (links_cap hc (by omega) j)
    exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (hh 0) (hh 1))
  · simp

lemma extra_pair {U : Finset ℕ} {a x y : ℕ} (hx : x ∈ U) (hy : y ∈ U)
    (h₁ : a+x ∈ F) (h₂ : a+y ∈ F) (ht : x < y) :
    a+x ∈ (U ×ˢ U).biUnion (extra F) := by
  refine mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
  have he : a+x+(y-x) = a+y := by omega
  simp only [extra,ht,ite_true,mem_union,links,mem_filter,h₁,he,h₂,true_and]
  omega

lemma left_unique {S U : Finset ℕ} (h : F ⊆ S+U) :
    (F \ (U ×ˢ U).biUnion (extra F)).card ≤ S.card := by
  let R := F \ (U ×ˢ U).biUnion (extra F)
  have he (x) (hx : x ∈ R) : ∃ a ∈ S, ∃ y ∈ U, a+y=x :=
    Finset.mem_add.mp (h (mem_sdiff.mp hx).1)
  choose! f hf g hg e using he
  refine card_le_card_of_injOn f (fun x hx => hf x hx) ?_
  intro x hx y hy hu
  obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
  have h₁ := e x hx
  have h₂ := e y hy
  rw [← hu] at h₂
  rw [← h₁] at hx₁ hx₂
  rw [← h₂] at hy₁ hy₂
  rcases lt_trichotomy (g x) (g y) with hh|hh|hh
  · exact False.elim (hx₂ (extra_pair (hg x hx) (hg y hy) hx₁ hy₁ hh))
  · exact h₁.symm.trans ((congrArg (f x + ·) hh).trans h₂)
  · exact False.elim (hy₂ (extra_pair (hg y hy) (hg x hx) hy₁ hx₁ hh))

theorem translate_split {S U : Finset ℕ} (h : F ⊆ S+U) (hc : Cap F (k+1))
    (hB : ∀ G ⊆ F, Cap G k → G.card ≤ b) :
    F.card ≤ S.card + 2*U.card^2*b := by
  let E := (U ×ˢ U).biUnion (extra F)
  have hu := card_biUnion_le_card_mul (U ×ˢ U) (extra F) (2*b)
    (fun z _ => extra_small hc hB z)
  rw [card_product,← sq,mul_left_comm,← mul_assoc] at hu
  rw [← card_sdiff_add_card_inter F E]
  exact Nat.add_le_add (left_unique h) ((card_le_card inter_subset_right).trans hu)

/-- Each step may keep an arbitrary subset of arbitrarily translated
copies of a common dilation of the previous set. All choices can change
with the level, and the sets do not have to be nested. -/
def Branch (Z : ℕ → Finset ℕ) (p : ℕ) :=
  ∀ n : ℕ, ∃ (m : ℕ) (U : Finset ℕ), U.card ≤ p ∧ Z (n+1) ⊆ (Z n).image (m * ·) + U

variable {Z : ℕ → Finset ℕ}

lemma branch_chain (h : Branch Z p) (j r : ℕ) :
    ∃ (m : ℕ) (U : Finset ℕ), U.card ≤ p^r ∧ Z (j+r) ⊆ (Z j).image (m * ·) + U := by
  induction r with
  | zero =>
    refine ⟨1,{0},by simp,?_⟩
    intro x hx
    exact Finset.mem_add.mpr ⟨x,mem_image.mpr ⟨x,hx,one_mul x⟩,0,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨m,U,hu,h₁⟩ := ih
    obtain ⟨n,V,hv,h₂⟩ := h (j+r)
    refine ⟨n*m,U.image (n*·) + V,?_,?_⟩
    · rw [pow_succ]
      exact card_add_le.trans (Nat.mul_le_mul (card_image_le.trans hu) hv)
    intro x hx
    obtain ⟨a,ha,v,hv,rfl⟩ := Finset.mem_add.mp (h₂ hx)
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb,u,hu',rfl⟩ := Finset.mem_add.mp (h₁ ha')
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    exact Finset.mem_add.mpr ⟨_,mem_image_of_mem _ hb',_,
      Finset.mem_add.mpr ⟨_,mem_image_of_mem _ hu',v,hv,rfl⟩,by ring⟩

lemma branch_cover (h : Branch Z p) {n j : ℕ} (hj : j ≤ n) :
    ∃ S U : Finset ℕ, S.card ≤ (Z j).card ∧ U.card ≤ p^(n-j) ∧ Z n ⊆ S+U := by
  obtain ⟨m,U,hu,he⟩ := branch_chain h j (n-j)
  rw [Nat.add_sub_of_le hj] at he
  exact ⟨_,U,card_image_le,hu,he⟩

end Erdos749.Projection
