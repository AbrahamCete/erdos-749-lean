import Erdos749.CrownOverlay

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma no_extra (h : Mosaic.Safe D) (hc : D.card = 12) (n) :
    ∃ i ∈ D, ∀ G ⊆ D, Quint.reps n (insert i G) = Quint.reps n G := by
  have he : ¬ D ⊆ Quint.reps n D := by
    intro hy
    have hh := card_le_card hy
    rw [Quint.reps_card] at hh
    exact (show 8 < D.card by omega).not_ge (hh.trans (h n))
  obtain ⟨i,hi,hu⟩ := not_subset.mp he
  refine ⟨i,hi,fun G hg => ?_⟩
  ext j
  simp only [Quint.reps,mem_filter,mem_range,mem_insert]
  have hw (z) (hz : z ∈ G) : z ∈ D := hg hz
  have hn : i < n+1 → n-i ∉ D := fun he hh =>
    hu (mem_filter.mpr ⟨mem_range.mpr he,hi,hh⟩)
  grind

lemma event (a : Coin) (S : V) (n) (q : M) :
    law a R τ S (q ∘ Quint.reps n) = Mosaic.E a R S (q ∘ Quint.reps n) := by
  rw [law_eval,patch_eval]
  suffices hh : ∀ D ∈ panels S, Apex.diff ∅ D (q ∘ Quint.reps n) = 0 by
    rw [sum_eq_zero (fun D hd => by rw [hh D hd,mul_zero]),mul_zero,add_zero]
  intro D hd
  obtain ⟨_,hc,h⟩ := panel_iff.mp hd
  obtain ⟨i,hi,he⟩ := no_extra h hc n
  apply Apex.diff_flat hi
  intro F hf
  rw [empty_union] at hf
  simp only [Function.comp_apply,he _ hf]

lemma law_unit (a : Coin) (R : ℕ) (τ : ℝ) (S : V) (x : ℝ) : law a R τ S (fun _ => x) = x :=
  (event (R := R) (τ := τ) a S 0 (fun _ => x)).trans (Mosaic.unit a R S x)

lemma same_miss (a : Coin) (S : V) (n) :
    law a R τ S (Exposure.miss n) = Mosaic.E a R S (Exposure.miss n) := by
  have hh : Exposure.miss n = (fun X => if X.card = 0 then (1:ℝ) else 0) ∘ Quint.reps n := by
    ext F
    simp only [Function.comp_apply,Quint.reps_card,Exposure.miss]
  rw [hh,event]

lemma Overlay.patches (h : Overlay a s R δ σ τ) (ht : T ⊆ range L) (hhT : T.card ≤ s)
    (hb : B ⊆ range L) (hs : B.card + 16*T.card ≤ R) :
    ∃ v : Exposure.Draw V, v.On (Mosaic.Allowed L) ∧ ∀ f, Reads L T B f → law a R τ (range L) f = v.E f := by
  let C := family L T B
  choose! g hg using (fun z (hz : z ∈ C) => Mosaic.splits hz)
  let w := fun z => law a R τ (range L) (cell T B (g z))
  have hw (z) (hz : z ∈ C) : 0 ≤ w z :=
    h.cell_nonneg ht hhT hb hs (hg z hz).1.1 (hg z hz).1.2
  have he (f) (hf : Reads L T B f) :
      law a R τ (range L) f = ∑ z ∈ C, w z * f (g z) := by
    have hh (F) (hF : F ⊆ range L) (hc : Mosaic.Safe F) :
        f F = (∑ z ∈ C, f (g z) • cell T B (g z)) F := by
      have hv : view T B F ∈ C :=
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr hF,hc⟩)
      rw [Finset.sum_apply,sum_eq_single_of_mem _ hv]
      · have ht' := hg _ hv
        rw [Pi.smul_apply,smul_eq_mul,cell,ite_eq_left ht'.2,mul_one]
        exact (hf _ _ ht'.1 ⟨hF,hc⟩ ht'.2).symm
      · intro z hz hn
        rw [Pi.smul_apply,smul_eq_mul,cell,(hg z hz).2,ite_eq_right hn,mul_zero]
    rw [domain a hh,map_sum]
    exact sum_congr rfl fun z _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hh : ∑ z ∈ C, w z = 1 := by
    simpa [law_unit] using (he (fun _ => 1) (fun _ _ _ _ _ => rfl)).symm
  let v := Exposure.Draw.weighted C w hw hh
  have hv : v.On (· ∈ C) := Exposure.Draw.on_weighted _ _ _ _ fun _ hz => hz
  exact ⟨v.map g,hv.map (fun z hz => (hg z hz).1),he⟩

theorem Overlay.joint (h : Overlay a s R δ σ τ) (ht : T ⊆ range L) (hhT : T.card ≤ s)
    (hb : B ⊆ range L) (hs : B.card + 17*T.card ≤ R) :
    ∃ v : Exposure.Draw V, v.On (Mosaic.Allowed L) ∧ ∀ f, Observes L T B f → law a R τ (range L) f = v.E f := by
  have hh : T.image (· / 2) ⊆ range L := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.div_le_self n _).trans_lt (mem_range.mp (ht hn)))
  obtain ⟨v,hv,he⟩ := h.patches ht hhT (union_subset hb hh) (by
    have he := (card_union_le B (T.image (· / 2))).trans (Nat.add_le_add_left card_image_le B.card)
    omega)
  exact ⟨v,hv,fun _ hf => he _ (lift_reads hf)⟩

end Erdos749.Moment.Crown
