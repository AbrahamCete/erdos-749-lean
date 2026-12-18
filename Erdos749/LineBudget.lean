import Erdos749.LineChain

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

/-!
Choosing the horizon first allows the cost of the finitely many
translation differences to be paid by the lower-cap induction.
-/

structure Horizon (R k : ℕ) (θ ε : ℝ) (u r : ℕ) : Prop where
  time : 0 < r
  base : 4*R^2 ≤ 2^u
  high : 3*(2:ℝ)^(k+1) ≤ ε^2 * 4^r
  count : ∀ (T : Finset ℚ) (W : Finset Profile),
    (∀ x ∈ T, x = 0 ∨ small (2^(u*r)) x) → (∀ x ∈ T, profile x ∈ hull W) →
    W.card ≤ R*r → (T.card:ℝ) ≤ ε*θ^r

lemma choose_horizon (R k : ℕ) (ht : 1 < θ) (he : 0 < ε) :
    ∃ u r, Horizon R k θ ε u r := by
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (4*R^2) (by decide : 1 < 2)
  have hh := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually
    (eventually_ge_atTop (3*2^(k+1)/ε^2))
  obtain ⟨r,hc,hr,hr'⟩ := ((slope_rate ht he u R).and
    ((eventually_gt_atTop 0).and hh)).exists
  exact ⟨u,r,hr,hu.le,by rw [mul_comm (ε^2)]; exact (div_le_iff₀ (by positivity)).mp hr',hc⟩

def low (U : Finset Line) (H : ℕ) :=
  (U.filter fun g => small H g.1).image Prod.fst

def high (U : Finset Line) (H : ℕ) :=
  U.filter fun g => ¬small H g.1

def labels (U : Finset Line) (H : ℕ) (X : Finset ℕ) :=
  low U H * X.image (fun x : ℕ => (x:ℚ))

lemma label_count {W : Finset Profile} (hh : Horizon R k θ ε u r)
    (hw : W.card ≤ R*r) (hm : ∀ g ∈ U, profile g.1 ∈ hull W)
    (he : 0 < ε) (hx : (X.card:ℝ)*θ^r ≤ M) :
    ((labels U (2^(u*r)) X).card:ℝ) ≤ ε*M := by
  let L := low U (2^(u*r))
  have hl : (L.card:ℝ) ≤ ε*θ^r := by
    refine hh.count L W ?_ ?_ hw
    · intro x hx'
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx'
      exact Or.inr (mem_filter.mp hg).2
    · intro x hx'
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx'
      exact hm _ (mem_filter.mp hg).1
  have hc : (labels U (2^(u*r)) X).card ≤ L.card*X.card :=
    card_mul_le.trans (Nat.mul_le_mul_left _ card_image_le)
  refine (show ((labels U (2^(u*r)) X).card:ℝ) ≤ (L.card:ℝ)*X.card
    by exact_mod_cast hc).trans ((mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans ?_)
  rw [mul_assoc,mul_comm (θ^r)]
  exact mul_le_mul_of_nonneg_left hx he.le

lemma label_hit (H : ℕ) {x : ℕ} (hf : x ∈ F) (hy : hits X U x) :
    x ∈ (high U H).biUnion (trace F X) ∨
      ∃ s ∈ labels U H X, ∃ t ∈ U.image Prod.snd, (x:ℚ) = s+t := by
  obtain ⟨g,hg,y,hx,he⟩ := hy
  by_cases hh : small H g.1
  · have hl : g.1 ∈ low U H := mem_image_of_mem _ (mem_filter.mpr ⟨hg,hh⟩)
    exact Or.inr ⟨_,Finset.mem_mul.mpr ⟨_,hl,_,mem_image_of_mem _ hx,rfl⟩,
      _,mem_image_of_mem _ hg,he⟩
  · exact Or.inl (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hh⟩,mem_filter.mpr ⟨hf,y,hx,he⟩⟩)

lemma compress_lines {W : Finset Profile} {J : Finset ℕ} (hh : Horizon R k θ ε u r)
    (he : 0 < ε) (hf : F ⊆ range N) (hx : X ⊆ range N) (hc : Cap F k)
    (hN : 2^(u*r) ≤ N) (hM : √(N:ℝ) ≤ M) (hX : (X.card:ℝ)*θ^r ≤ M)
    (hu : U.card ≤ R^r) (hj : (J.card:ℝ) ≤ ε*M) (hw : W.card ≤ R*r)
    (hm : ∀ g ∈ U, profile g.1 ∈ hull W) (hy : ∀ x ∈ F, x ∈ J ∨ hits X U x) :
    ∃ (S T : Finset ℚ) (K : Finset ℕ),
      (S.card:ℝ) ≤ ε*M ∧ T.card ≤ R^r ∧ (K.card:ℝ) ≤ 2*(ε*M) ∧
      ∀ x ∈ F, x ∈ K ∨ ∃ s ∈ S, ∃ t ∈ T, (x:ℚ) = s+t := by
  let H := 2^(u*r)
  let A := (high U H).biUnion (trace F X)
  have hd : (A.card:ℝ) ≤ ε*M := discard_budget (U := high U H) hf hx hc hN hh.base
    ((card_filter_le _ _).trans hu) (fun _ hg => (mem_filter.mp hg).2) he hM hh.high
  refine ⟨labels U H X,U.image Prod.snd,J ∪ A,label_count hh hw hm he hX,
    card_image_le.trans hu,?_,?_⟩
  · rw [two_mul]
    exact (show ((J ∪ A).card:ℝ) ≤ J.card+(A.card:ℝ) by exact_mod_cast card_union_le J A).trans
      (add_le_add hj hd)
  intro x hx'
  rcases hy x hx' with h|h
  · exact Or.inl (mem_union_left _ h)
  · exact (label_hit H hx' h).imp_left (mem_union_right _)

end Erdos749.Affine
