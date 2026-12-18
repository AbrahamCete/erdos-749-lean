import Erdos749.DyadicBudget

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic

open Erdos749.Affine
variable {F S : Finset ℕ} {V : Finset Profile} {u k D R n : ℕ} {ρ : ℝ}

/-!
A real dilation acting on a set of nonzero integers adds at most one
direction to the rational span of valuation profiles. Arbitrary new
elements can also be charged one direction apiece.
-/

theorem direction (q : ℝ) :
    ∃ v : Profile, ∀ x y : ℕ, x ≠ 0 → (x:ℝ) = q*y → vp x = v + vp y := by
  by_cases hn : ∃ a b : ℕ, a ≠ 0 ∧ (a:ℝ) = q*b
  · obtain ⟨a,b,ha,he⟩ := hn
    have hb : b ≠ 0 := by intro h; simp [h,ha] at he
    refine ⟨vp a - vp b,?_⟩
    intro x y hx hh
    have hy : y ≠ 0 := by intro h; simp [h,hx] at hh
    rw [← sub_eq_iff_eq_add]
    apply (ratio_iff (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)
      (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).mp
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have h : (x:ℝ)*b = (a:ℝ)*y := by rw [he,hh]; ring
    exact_mod_cast h
  · exact ⟨0,fun x y hx he => (hn ⟨x,y,hx,he⟩).elim⟩

def menu (F S : Finset ℕ) (R : ℕ) : Prop :=
  ∃ (L : Finset ℝ) (E : Finset ℕ), L.card+E.card ≤ R ∧
    ∀ x ∈ S, x ∈ E ∨ ∃ q ∈ L, ∃ y ∈ F, (x:ℝ) = q*y

lemma next_span (h : menu F S R) (hv : ∀ a ∈ F, vp a ∈ hull V) :
    ∃ W : Finset Profile, W.card ≤ V.card+R ∧ ∀ a ∈ S, vp a ∈ hull W := by
  obtain ⟨L,E,hr,he⟩ := h
  choose v hv' using direction
  let T := L.image v ∪ E.image vp
  let W := V ∪ T
  have ht : T.card ≤ R :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans hr)
  refine ⟨W,(card_union_le _ _).trans (Nat.add_le_add_left ht _),?_⟩
  intro a ha
  by_cases hz : a = 0
  · have hh : vp a = 0 := by ext; simp [vp,hz]
    rw [hh]
    exact (hull W).zero_mem
  rcases he _ ha with h|⟨q,hq,y,hy,hh⟩
  · exact Submodule.subset_span (mem_union_right V (mem_union_right _ (mem_image_of_mem _ h)))
  rw [hv' _ _ _ hz hh]
  apply (hull W).add_mem
  · exact Submodule.subset_span (mem_union_right V (mem_union_left _ (mem_image_of_mem _ hq)))
  · exact (Submodule.span_mono
      (show (↑V : Set Profile) ⊆ ↑W from fun _ hm => mem_union_left _ hm)) (hv _ hy)

lemma menu_span (Z : ℕ → Finset ℕ) (h : ∀ j < n, menu (Z j) (Z (j+1)) R) :
    ∃ V : Finset Profile, V.card ≤ (Z 0).card+n*R ∧ ∀ a ∈ Z n, vp a ∈ hull V := by
  induction n with
  | zero =>
    exact ⟨(Z 0).image vp,by simpa using card_image_le (s := Z 0) (f := vp),
      fun _ ha => Submodule.subset_span (mem_image_of_mem _ ha)⟩
  | succ n ih =>
    obtain ⟨V,hv,hh⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨W,hw,hm⟩ := next_span (h _ (Nat.lt_succ_self _)) hh
    rw [Nat.succ_mul]
    exact ⟨W,by omega,hm⟩

theorem dilation_bound (Z : ℕ → Finset ℕ) (h : ∀ j < n, menu (Z j) (Z (j+1)) R)
    (ht : ∀ a ∈ Z n, a ≤ 2^u) (hk : 1 ≤ k) (hu : 2^(2^k) ≤ u) :
    ((Z n).erase 0).card^(2^(k-1)) ≤ 2^(2*k*u + ((Z 0).card+n*R)) := by
  obtain ⟨V,hv,hh⟩ := menu_span Z h
  exact (rank_height ht hh hk hu).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hv _))

end Erdos749.Dyadic
