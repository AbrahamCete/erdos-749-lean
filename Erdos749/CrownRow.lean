import Erdos749.CrownRoute

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma exits_bound (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 6) :
    weightSum a (exits a P N) ≤ 3*K/4 := by
  apply (split_le a fun _ hd => mem_union.mp hd).trans
  have hh (i : ℕ) (_ : i ∈ trail P) : wt a {i} ≤ 1 :=
    (show wt a {i} ≤ σ by simpa [wt] using h.point i).trans (h.tiny.trans h.small)
  have he : weightSum a ((trail P).image (fun i => ({i}:V))) ≤ K/4 := by
    apply (sum_image_le_of_nonneg (fun _ _ => wt_pos a _)).trans
    apply (sum_le_card_nsmul _ _ _ hh).trans
    rw [nsmul_eq_mul,mul_one]
    have hu : ((trail P).card:ℝ) ≤ 20000 := by exact_mod_cast trail_card hp
    linarith only [hu,h.large]
  linarith only [he,h.deck (by omega : P.card ≤ 30)]

lemma by_exit (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 6)
    (hc : Loose P N C) (he : ∀ D ∈ C, D.Nonempty → Draw (exits a P N) D) :
    weightSum a C ≤ K^6 := by
  have hk := h.kp
  apply (nonempty_part a C).trans
  have hh : weightSum a (C.filter Finset.Nonempty) ≤ 3*K/4*K^5 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (exits_bound h hp) (by positivity))
    apply shave (fun _ hd => he _ (mem_filter.mp hd).1 (mem_filter.mp hd).2)
    intro X hx G hg hf
    obtain ⟨h1,h2⟩ := exits_size hx
    exact h.series (by have := card_union_le P X;omega)
      (hc.next a (hg.trans (filter_subset _ _)) h1 hf)
  have hu : 4 ≤ K^6 := (show 4 ≤ K by linarith [h.large]).trans
    (le_self_pow₀ (by linarith [h.large] : 1 ≤ K) (by decide : 6 ≠ 0))
  linarith only [hh,hu]

lemma unhooked (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) (he : ∀ Y ∈ C, ¬ Hook X Y) :
    ∑ Y ∈ C, |matrix a R S X Y| ≤ K^7*wt a X := by
  let G := C.filter fun Y => matrix a R S X Y ≠ 0
  have hh : G ⊆ six N := (filter_subset _ _).trans hc
  have hg : (∑ Y ∈ C, |matrix a R S X Y|) = ∑ Y ∈ G, |matrix a R S X Y| := by
    exact (sum_subset (filter_subset _ _) fun i hi hu =>
      abs_eq_zero.mpr (by by_contra ht; exact hu (mem_filter.mpr ⟨hi,ht⟩))).symm
  have hp := (small_iff.mp hx).2
  have hb : Loose X N (G.image (· \ X)) := by
    intro D hd
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
    have hu := small_iff.mp (small_sub (hh hy) (sdiff_subset (t := X)))
    exact ⟨(reflected_row hr hs hx (hh hy) (mem_filter.mp hy).2).seen,hu⟩
  have hw : weightSum a (G.image (· \ X)) ≤ K^6 := by
    apply by_exit h hp hb
    intro D hd
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
    obtain ⟨hc',hn⟩ := mem_filter.mp hy
    exact fun hd => escape hp (hh hy) (reflected_row hr hs hx (hh hy) hn)
      (reflected_row hr hs (hh hy) hx (by rwa [symmetric])) hd (he Y hc')
  rw [hg]
  apply (cap_row a hr hs hx hh).trans
  have hut := wt_pos a X
  have hk := h.kp
  calc
    _ ≤ K * wt a X * K^6 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [h.large]) hut) hw
        (sum_nonneg fun D _ => wt_pos a D) (by positivity)
    _ = _ := by ring

def cold (a : Coin) (R : ℕ) (S X Y : V) :=
  if Hook X Y ∨ Hook Y X then 0 else matrix a R S X Y

lemma cold_sym (a : Coin) (R S X Y) : cold a R S X Y = cold a R S Y X := by
  by_cases h : Hook X Y ∨ Hook Y X <;> simp [cold,h,or_comm (a := Hook Y X),symmetric a R S X Y]

lemma cold_row (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) :
    ∑ Y ∈ C, |cold a R S X Y| ≤ K^7*wt a X := by
  have he : ∀ Y, |cold a R S X Y| =
      if ¬(Hook X Y ∨ Hook Y X) then |matrix a R S X Y| else 0 := by
    intro Y
    by_cases h : Hook X Y ∨ Hook Y X <;> simp [cold,h]
  simp_rw [he]
  rw [← sum_filter]
  exact unhooked h hr hs hx ((filter_subset _ _).trans hc)
    fun _ hy hd => (mem_filter.mp hy).2 (Or.inl hd)

lemma cold_price (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S) :
    Price a N (fun X Y => |cold a R S X Y|) (1*K^7) := by
  apply weigh (κ := 1) (x := 1) (y := 1) (fun _ _ => abs_nonneg _)
      _ _ h.kp zero_lt_one (by norm_num) (by norm_num)
  · intro X hx G hg
    rw [one_mul]; exact cold_row h hr hs hx hg
  intro Y hy C hc
  rw [one_mul]
  simpa only [cold_sym a R S Y] using cold_row h hr hs hy hc

end Erdos749.Moment.Crown
