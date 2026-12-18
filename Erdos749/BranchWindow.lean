import Erdos749.ApproxBranch

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

variable {L : Finset ℕ} {R n r : ℕ} {Z : ℕ → Finset ℕ} {E M θ ε δ : ℝ}

/-!
A finite obstruction. At fixed cap, a sufficiently long window of
low-error steps contracts the running maximum, with the geometric
weights θʲ of the past masses. No cap on those past sets is needed.
-/

lemma split_with_error {S U H : Finset ℕ} (h : F ⊆ (S+U) ∪ H)
    (hc : Cap F (k+1)) (hB : ∀ G ⊆ F, Cap G k → (G.card:ℝ) ≤ E) (he : 0 ≤ E) :
    (F.card:ℝ) ≤ S.card+2*(U.card:ℝ)^2*E+H.card := by
  have hh : F \ H ⊆ S+U := fun x hx =>
    (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  have ht := translate_split hh
    (fun n => (ways_mono sdiff_subset sdiff_subset n).trans_lt (hc n))
    (fun G hg hg' => Nat.le_floor (hB G (hg.trans sdiff_subset) hg'))
  have hu : F.card ≤ S.card+2*U.card^2*⌊E⌋₊+H.card := by
    rw [← card_sdiff_add_card_inter F H]
    exact Nat.add_le_add ht (card_le_card inter_subset_right)
  have he' : (F.card:ℝ) ≤ S.card+2*(U.card:ℝ)^2*⌊E⌋₊+H.card := by exact_mod_cast hu
  exact he'.trans (by gcongr; exact Nat.floor_le he)

structure Window (Z : ℕ → Finset ℕ) (L : Finset ℕ) (R : ℕ) (θ δ M : ℝ)
    (n r : ℕ) : Prop where
  length : r ≤ n
  large : θ^r ≤ M
  past : ∀ j, 0 < j → j ≤ r → ((Z (n-j)).card:ℝ)*θ^j ≤ M
  steps : ∀ j, n-r ≤ j → j < n → Step Z L R (δ*M) j

lemma Window.shrink (h : Window Z L R θ δ M n r) (ht : 1 < θ)
    {r' : ℕ} {δ' : ℝ} (hr : r' ≤ r) (hd : δ ≤ δ') : Window Z L R θ δ' M n r' where
  length := hr.trans h.length
  large := (pow_le_pow_right₀ ht.le hr).trans h.large
  past j hj h' := h.past j hj (h'.trans hr)
  steps j hj h' := (h.steps j (by omega) h').mono
    (mul_le_mul_of_nonneg_right hd ((pow_nonneg (by linarith : 0 ≤ θ) r).trans h.large))

lemma Window.cover (h : Window Z L R θ δ M n r) (ht : 1 < θ) (hd : 0 < δ)
    (hr : 0 < r) (hs : ((L^r).card:ℝ) ≤ ε * θ^r) (he : 0 < ε) :
    ∃ S U H : Finset ℕ, (S.card:ℝ) ≤ ε*M ∧ U.card ≤ (L.card*R)^r ∧
      (H.card:ℝ) ≤ ((L.card*R:ℝ)+1)^r * (δ*M) ∧ Z n ⊆ (S+U) ∪ H := by
  have hp := h.length
  have hm := (pow_pos (by linarith : 0 < θ) r).trans_le h.large
  obtain ⟨m,U,H,hu,hh,hc⟩ := affine_chain (show 0 ≤ δ*M by positivity)
    (fun j hj hj' => h.steps j hj (show j < n from hj'.trans_le (Nat.sub_add_cancel hp).le))
  rw [Nat.sub_add_cancel hp] at hc
  refine ⟨_,U,H,?_,hu,hh,hc⟩
  have hh' : ((copies (L^r) m (Z (n-r))).card:ℝ) ≤ ((L^r).card:ℝ)*(Z (n-r)).card :=
    by exact_mod_cast copies_size _ _ _
  apply hh'.trans
  refine (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc,mul_comm (θ^r)]
  exact mul_le_mul_of_nonneg_left (h.past r hr le_rfl) he.le

lemma window_cap_step {S U H : Finset ℕ} (h : F ⊆ (S+U) ∪ H)
    (hc : Cap F (k+1)) (he : 0 < ε) (hm : 0 < M) (hs : (S.card:ℝ) ≤ ε/3*M)
    (hu : U.card ≤ T) (hh : (H.card:ℝ) ≤ ε/3*M)
    (hB : ∀ G ⊆ F, Cap G k → (G.card:ℝ) ≤ ε/(3*(2*(T:ℝ)^2+1))*M) :
    (F.card:ℝ) ≤ ε*M := by
  let e := ε/(3*(2*(T:ℝ)^2+1))
  have hg : 2*(U.card:ℝ)^2*(e*M) ≤ ε/3*M := by
    calc
      _ ≤ (2*(T:ℝ)^2+1)*(e*M) := by
        apply mul_le_mul_of_nonneg_right _ (by unfold e; positivity)
        exact (show 2*(U.card:ℝ)^2 ≤ 2*(T:ℝ)^2 by gcongr).trans (by linarith)
      _ = _ := by unfold e; field_simp
  have hh' := split_with_error h hc hB (by positivity)
  unfold e at hg
  linarith only [hh',hs,hh,hg]

theorem finite_window (L : Finset ℕ) (R k : ℕ) (ht : 1 < θ) (he : 0 < ε) :
    ∃ (r : ℕ) (δ : ℝ), 0 < r ∧ 0 < δ ∧
      ∀ {Z : ℕ → Finset ℕ} {n : ℕ} {M : ℝ}, Window Z L R θ δ M n r →
        ∀ F ⊆ Z n, Cap F k → (F.card:ℝ) ≤ ε*M := by
  induction k generalizing ε with
  | zero =>
    obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (1/ε) ht
    refine ⟨s+1,1,by omega,by norm_num,?_⟩
    intro Z n M hw F _ hc
    have hu := hs.le.trans ((pow_le_pow_right₀ ht.le (by omega : s ≤ s+1)).trans hw.large)
    rw [mul_comm]
    exact (show (F.card:ℝ) ≤ 1 by exact_mod_cast cap_one hc).trans ((div_le_iff₀ he).mp hu)
  | succ k ih =>
    obtain ⟨r,hr,hs⟩ := slope_saving ht (show 0 < ε/3 by positivity) L
    let T := (L.card*R)^r
    let B := ((L.card*R:ℝ)+1)^r
    have hb : 0 < B := by unfold B; positivity
    obtain ⟨l,d,_,hd,hi⟩ := ih (show 0 < ε/(3*(2*(T:ℝ)^2+1)) by positivity)
    let e := ε/3/B
    have he' : 0 < e := by unfold e; positivity
    refine ⟨max l r,min d e,by omega,lt_min hd he',?_⟩
    intro Z n M hw F hf hc
    have hm := (one_le_pow₀ ht.le (n := max l r)).trans hw.large
    have h₁ := hw.shrink ht (le_max_right l r) (min_le_right d e)
    have h₂ := hw.shrink ht (le_max_left l r) (min_le_left d e)
    obtain ⟨S,U,H,hu,hv,hh,hy⟩ := h₁.cover ht he' hr hs (by positivity)
    refine window_cap_step (hf.trans hy) hc he (by linarith) hu hv ?_
      (fun G hg hg' => hi h₂ G (hg.trans hf) hg')
    refine hh.trans_eq ?_
    change B * (e*M) = _
    rw [← mul_assoc,show B*e=ε/3 by unfold e; field_simp]

end Erdos749.Projection
