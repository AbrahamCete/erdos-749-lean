import Erdos749.ClusterChain

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Packets.Clusters

variable {h K : ℕ}

variable {f : ℕ → ℕ}

theorem valley (hh : 0 < h) (hf : Scalable h K f) :
    (allParts hh hf + allParts hh hf).lowerDensity = 0 := by
  let A := allParts hh hf
  refine le_antisymm ?_ (lower_nn _)
  by_contra! hpos
  let d := (A+A).lowerDensity / 2
  have hd : 0 < d := half_pos hpos
  obtain ⟨T,hT⟩ := eventually_atTop.mp (density_margin (half_lt_self hpos))
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop T).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (1/d))).exists
  let D := part hh hf j
  let m := guardAt D j
  have hl : d*m ≤ preCount (A+A) m := hT m (hj.trans (guard_time D j).le)
  have he : preCount A m ≤ D.card := by
    unfold preCount
    exact_mod_cast card_le_card (freeze hh hf j (n := m) le_rfl)
  have hu : preCount (A+A) m ≤ (size D:ℝ) := by
    apply (sumset_upper A m).trans
    apply (pow_le_pow_left₀ (preCount_nn A m) he 2).trans
    exact_mod_cast (show D.card^2 ≤ size D by unfold size; omega)
  have hh' : (j:ℝ) * (size D:ℝ) ≤ m := by
    exact_mod_cast Nat.mul_le_mul_right (size D) (Nat.le_succ j)
  have hs : 0 < (size D:ℝ) := Nat.cast_pos.mpr (by unfold size; omega)
  have hx := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hj') hs
  linarith only [hx,hl,hu,mul_le_mul_of_nonneg_left hh' hd.le]

lemma good_density {D : Finset ℕ} {A : Set ℕ} {X Y : ℕ}
    (hD : Good h K X Y D) (ha : ∀ a ∈ D, a ∈ A)
    (hx : 0 < X) (hy : 0 < Y) {i : ℕ} (hi : i < h) :
    1 - (372:ℝ)/(K+6) ≤ (A+A).partialDensity Set.univ (X*Y^i) := by
  let M := X * Y^i
  have hm : 0 < (M:ℝ) := by unfold M; positivity
  have he : ((K:ℝ)+6)*M ≤ (372:ℝ)*M + ((K:ℝ)+6)*preCount (A+A) M := by
    have hu := Nat.mul_le_mul_left (K+6) (prefix_holes ha M)
    rw [mul_add] at hu
    have ht := hu.trans (Nat.add_le_add_right (hD i hi) _)
    unfold preCount
    exact_mod_cast ht
  change _ ≤ (A+A).partialDensity Set.univ M
  rw [partial_eq,le_div_iff₀ hm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ)+6)
  rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]
  linarith only [he]

/-- Any prescribed, sufficiently large ratio function for which X/f(X)
can be made large. The cap is paid once, not once per cluster. -/
theorem recurring (hh : 0 < h) (hf : Scalable h K f) :
    ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 144*(64*K+20)*(2*h+4) + 48) ∧
      (A+A).lowerDensity = 0 ∧
      ∃ᶠ X in atTop, ∀ i < h, 1 - (372:ℝ)/(K+6) ≤
        (A+A).partialDensity Set.univ (X*(f X)^i) := by
  refine ⟨allParts hh hf,fun n => (all_bound hh hf n).trans_eq (ceiling_eq _ _),
    valley hh hf,frequently_atTop.mpr ?_⟩
  intro j
  obtain ⟨X,hx,hy,hg⟩ := (link hh hf j).2.2
  have ht := (guard_time _ _).trans_le hx
  exact ⟨X,ht.le,fun i hi => good_density (A := allParts hh hf) hg (fun _ ha => ⟨j+1,ha⟩)
    (Nat.zero_lt_of_lt ht) (ratio_pos hy) hi⟩

end Erdos749.Packets.Clusters
