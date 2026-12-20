import Erdos749.ZenithTally

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def double (X Y : V) := Twice X (Y \ X)
def ordinary (X Y : V) := ¬ double X Y ∧ ¬ double Y X

lemma flip (X Y : V) : ordinary X Y ↔ ordinary Y X := and_comm

lemma Capacity.row (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) (hk : 0 ≤ κ)
    (he : κ = Ω ∨ (κ = σ^2 ∧ ∀ Y ∈ C, double X Y) ∨
      ((∀ Y ∈ C, ordinary X Y) ∧ (κ = 1 ∨ κ = ρ ∧ ∀ Y ∈ C, Burn X (Y \ X)))) :
    ∑ Y ∈ C, |matrix a R S X Y| ≤ κ*K^7*wt a X := by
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
  have hw : weightSum a (G.image (· \ X)) ≤ κ*K^6 := by
    rcases he with rfl | ⟨rfl,he⟩ | ⟨ht,he⟩
    · exact h.loose (by omega) hb
    · apply h.twice (by omega) hb
      intro D hd
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
      exact he _ (mem_filter.mp hy).1
    have hq : Series a X N 6 (G.image (· \ X)) := by
      intro D hd
      obtain ⟨hv,hr',hd'⟩ := hb _ hd
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
      exact ⟨visible_sweep a hv (mild_of_reverse (small_iff.mp (hh hy)).2
        (ht Y (mem_filter.mp hy).1).2) hr',hd'⟩
    rcases he with rfl | ⟨rfl,he⟩
    · rw [one_mul]
      exact h.series (by omega) hq
    apply h.burn (by omega) hq
    intro D hd
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
    exact he _ (mem_filter.mp hy).1
  have hu := wt_pos a X
  have ht := h.kp
  rw [hg]
  apply (cap_row a hr hs hx hh).trans
  calc
    _ ≤ K * wt a X * (κ*K^6) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [h.large]) hu) hw
        (sum_nonneg fun D _ => wt_pos a D) (by positivity)
    _ = _ := by ring

def pay (a : Coin) (R : ℕ) (S : V) (f : V → V → Prop) (X Y : V) :=
  if f X Y then |matrix a R S X Y| else 0
def rare (X Y : V) := ordinary X Y ∧ Burn X (Y \ X)

lemma pay_nn (a : Coin) (R S f X Y) : 0 ≤ pay a R S f X Y := by
  unfold pay;split
  · exact abs_nonneg _
  · exact le_rfl

lemma Capacity.double_row (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) :
    ∑ Y ∈ C, pay a R S double X Y ≤ σ^2*K^7*wt a X := by
  unfold pay
  rw [← sum_filter]
  exact h.row hr hs hx ((filter_subset _ _).trans hc) (sq_nonneg _)
    (Or.inr (Or.inl ⟨rfl,fun _ hy => (mem_filter.mp hy).2⟩))

lemma Capacity.double_col (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) :
    ∑ Y ∈ C, pay a R S double Y X ≤ Ω*K^7*wt a X := by
  unfold pay
  rw [← sum_filter]
  simp_rw [symmetric a R S _ X]
  exact h.row hr hs hx ((filter_subset _ _).trans hc) h.op.le (Or.inl rfl)

lemma Capacity.normal_row (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) :
    ∑ Y ∈ C, pay a R S ordinary X Y ≤ 1*K^7*wt a X := by
  unfold pay
  rw [← sum_filter]
  exact h.row hr hs hx ((filter_subset _ _).trans hc) zero_le_one
    (Or.inr (Or.inr ⟨fun _ hy => (mem_filter.mp hy).2,Or.inl rfl⟩))

lemma Capacity.rare_row (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) :
    ∑ Y ∈ C, pay a R S rare X Y ≤ ρ*K^7*wt a X := by
  unfold pay
  rw [← sum_filter]
  exact h.row hr hs hx ((filter_subset _ _).trans hc) h.rp.le
    (Or.inr (Or.inr ⟨fun _ hy => (mem_filter.mp hy).2.1,Or.inr ⟨rfl,
      fun _ hy => (mem_filter.mp hy).2.2⟩⟩))

lemma Capacity.rare_col (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) :
    ∑ Y ∈ C, pay a R S rare Y X ≤ 1*K^7*wt a X := by
  unfold pay
  rw [← sum_filter]
  simp_rw [symmetric a R S _ X]
  exact h.row hr hs hx ((filter_subset _ _).trans hc) zero_le_one
    (Or.inr (Or.inr ⟨fun _ hy => (flip _ _).mp (mem_filter.mp hy).2.1,Or.inl rfl⟩))

end Erdos749.Moment.Zenith
