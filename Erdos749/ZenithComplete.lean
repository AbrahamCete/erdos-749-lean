import Erdos749.ZenithTally
import Erdos749.SextetCompletion

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma plain (a : Coin) (N : ℕ) (hx : extra n X ⊆ P) (hz : Z ⊆ P) (hn : n ∈ values P) :
    Sweep a P (X \ Z) N := by
  intro Q B hp hb hc i hi
  have hh := (mem_sdiff.mp (hb hi)).1
  by_cases hu : i ∈ spine n X
  · obtain ⟨_,j,hj,hne,he⟩ := core_iff.mp hu
    have hm := values_mono hp hn
    by_cases hq : j ∈ Q
    · exact Or.inl (mate hm hq he)
    have hJ := hc (mem_sdiff.mpr ⟨hj,fun q => hq (hp (hz q))⟩)
    exact Or.inr (Or.inl ⟨j,(mem_union.mp hJ).resolve_left hq,hne,by rwa [he]⟩)
  exact Or.inl (listed (hp (hx (mem_sdiff.mpr ⟨hh,hu⟩))))

lemma Capacity.complete (h : Capacity a N σ ρ K Ω) (hu : U ∈ six N) (hz : Z ∈ six N)
    (he : (ρ = τ ∧ Z ∉ block N n U) ∨ τ = 1) :
    ∑ X ∈ above (block N n U) Z, wt a (X \ Z) ≤ τ*K^6 := by
  let G := above (block N n U) Z
  let P := insert 0 (insert n (U ∪ Z))
  have hi : Set.InjOn (fun X : V => X \ Z) G := by
    intro X hX Y hY hh
    rw [← union_sdiff_of_subset (above_iff.mp hX).2,
      ← union_sdiff_of_subset (above_iff.mp hY).2]
    exact congrArg (Z ∪ ·) hh
  have hp : P.card ≤ 14 := by
    have h1 := (small_iff.mp hu).2
    have h2 := (small_iff.mp hz).2
    unfold P
    have h3 := card_insert_le 0 (insert n (U ∪ Z))
    have h4 := card_insert_le n (U ∪ Z)
    have h5 := card_union_le U Z
    omega
  have pn : n ∈ values P := sum_known (mem_insert_self 0 _)
    (mem_insert_of_mem (mem_insert_self n _)) (zero_add _)
  have pz : Z ⊆ P := fun i hi => mem_insert_of_mem
    (mem_insert_of_mem (mem_union_right _ hi))
  have px (X) (hx : X ∈ G) : extra n X ⊆ P := by
    rw [(block_iff.mp (above_iff.mp hx).1).2]
    exact fun i hi => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hi))
  have hb : Series a P N 6 (G.image (· \ Z)) := by
    intro D hd
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hd
    have hs := small_iff.mp (small_sub (block_iff.mp (above_iff.mp hX).1).1
      (sdiff_subset (t := Z)))
    exact ⟨plain a N (px X hX) pz pn,hs.2⟩
  change (∑ X ∈ G, wt a (X \ Z)) ≤ _
  rw [← sum_image hi]
  rcases he with ⟨rfl,he⟩|rfl
  · refine h.burn hp hb (fun D hd => ?_)
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hd
    apply forced (px X hX) pz pn (above_iff.mp hX).2
    intro hh
    exact he (block_iff.mpr ⟨hz,hh.trans (block_iff.mp (above_iff.mp hX).1).2⟩)
  rw [one_mul]
  exact h.series (by omega) hb

lemma Capacity.rates (h : Capacity a N σ ρ K Ω) : Rates a N ρ (2*K) := by
  refine ⟨h.rp,by linarith [h.large],?_⟩
  intro U Z n τ hu hz he
  apply (h.complete hu hz he).trans
  have ht : 0 < τ := by rcases he with ⟨rfl,_⟩|rfl; exact h.rp; norm_num
  have hk := h.kp
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le (by linarith) 6) ht.le

end Erdos749.Moment.Zenith
