import Erdos749.SextetPartition

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

def above (C : Finset V) (Z : V) := C.filter fun X => Z ⊆ X
def below (C : Finset V) (X : V) := C.filter fun Z => Z ⊆ X
lemma above_iff : X ∈ above C Z ↔ X ∈ C ∧ Z ⊆ X := mem_filter
lemma below_iff : Z ∈ below C X ↔ Z ∈ C ∧ Z ⊆ X := mem_filter

lemma below_card (hx : X ∈ six N) (C : Finset V) : (below C X).card ≤ 64 :=
  le_trans (card_le_card fun _ h => mem_powerset.mpr (below_iff.mp h).2)
    (six_count (small_iff.mp hx).2)

lemma turnover {G : Finset V} (f : V → V → ℝ) :
    (∑ Z ∈ G, ∑ X ∈ above C Z, f Z X) =
    (∑ X ∈ C, ∑ Z ∈ below G X, f Z X) := by
  simp only [above,below,sum_filter]
  rw [sum_comm]

lemma completion (hx : extra n X ⊆ P) (hz : Z ⊆ P) (hn : n ∈ values P) :
    Reach P (X \ Z) := by
  intro Q B hp hb hc hd
  obtain ⟨i,hi⟩ := hd
  refine ⟨i,hi,?_⟩
  have hh := (mem_sdiff.mp (hb hi)).1
  by_cases hu : i ∈ spine n X
  · obtain ⟨_,j,hj,hne,he⟩ := core_iff.mp hu
    have hm := values_mono hp hn
    by_cases hq : j ∈ Q
    · exact Or.inl (mate hm hq he)
    have hJ := hc (mem_sdiff.mpr ⟨hj,fun q => hq (hp (hz q))⟩)
    exact Or.inr ⟨j,(mem_union.mp hJ).resolve_left hq,hne,matched hm he⟩
  exact Or.inl (listed (hp (hx (mem_sdiff.mpr ⟨hh,hu⟩))))

lemma forced (hx : extra n X ⊆ P) (hz : Z ⊆ P) (hn : n ∈ values P)
    (he : Z ⊆ X) (hne : extra n Z ≠ extra n X) : Burn P (X \ Z) := by
  left
  by_contra ht
  apply hne
  apply Subset.antisymm
  · intro i hi
    have hh := (mem_sdiff.mp hi).1
    refine mem_sdiff.mpr ⟨he hh,fun h => ?_⟩
    obtain ⟨_,j,hj,hji,hij⟩ := core_iff.mp h
    have h0 : j ∉ Z := fun e => (mem_sdiff.mp hi).2 (core_in hh e hji hij)
    exact ht ⟨j,mem_sdiff.mpr ⟨hj,h0⟩,mate hn (hz hh) (by omega)⟩
  intro i hi
  refine mem_sdiff.mpr ⟨?_,fun h => (mem_sdiff.mp hi).2 (core_mono he _ h)⟩
  by_contra h0
  exact ht ⟨i,mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h0⟩,listed (hx hi)⟩

lemma Size.complete (h : Size a N σ K) (hu : U ∈ six N) (hz : Z ∈ six N)
    (he : (σ = τ ∧ Z ∉ block N n U) ∨ τ = 1) :
    ∑ X ∈ above (block N n U) Z, wt a (X \ Z) ≤ τ*K^6 := by
  let G := above (block N n U) Z
  let P := insert 0 (insert n (U ∪ Z))
  have hi : Set.InjOn (fun X : V => X \ Z) G := by
    intro X hX Y hY hh
    rw [← union_sdiff_of_subset (above_iff.mp hX).2,
      ← union_sdiff_of_subset (above_iff.mp hY).2]
    exact congrArg (Z ∪ ·) hh
  have hp : P.card ≤ 18 := by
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
  have hb : Batch P N 6 (G.image (· \ Z)) := by
    intro D hd
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hd
    have hs := small_iff.mp (small_sub (block_iff.mp (above_iff.mp hX).1).1
      (sdiff_subset (t := Z)))
    exact ⟨hs.1,completion (px X hX) pz pn,hs.2⟩
  change (∑ X ∈ G, wt a (X \ Z)) ≤ _
  rw [← sum_image hi]
  rcases he with ⟨rfl,he⟩|rfl
  · refine h.scorched hp hb (fun D hd => ?_)
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hd
    apply forced (px X hX) pz pn (above_iff.mp hX).2
    intro hh
    exact he (block_iff.mpr ⟨hz,hh.trans (block_iff.mp (above_iff.mp hX).1).2⟩)
  rw [one_mul]
  exact h.reachable (by omega) hb

/-- Interface for completion prices at a fixed sum. -/
structure Rates (a : Coin) (N : ℕ) (σ K : ℝ) : Prop where
  pos : 0 < σ
  large : 10000000000 ≤ K
  complete : ∀ {U Z : V} {n : ℕ} {τ : ℝ}, U ∈ six N → Z ∈ six N →
    ((σ = τ ∧ Z ∉ block N n U) ∨ τ = 1) →
    ∑ X ∈ above (block N n U) Z, wt a (X \ Z) ≤ τ*K^6

lemma Size.rates (h : Size a N σ K) : Rates a N σ K :=
  ⟨h.pos,h.large,fun hu hz he => h.complete hu hz he⟩

lemma Rates.kp (h : Rates a N σ K) : 0 < K := by linarith [h.large]

lemma Rates.all_supersets (h : Rates a N σ K) (hu : U ∈ six N) (hz : Z ∈ six N) (n) :
    ∑ X ∈ above (block N n U) Z, wt a (X \ Z) ≤ K^6 := by
  simpa only [one_mul] using h.complete (n := n) hu hz (Or.inr rfl)

lemma Rates.all_weight (h : Rates a N σ K) (hu : U ∈ six N) (hz : Z ∈ six N) (n) :
    ∑ X ∈ above (block N n U) Z, wt a X ≤ K^6*wt a Z := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.all_supersets hu hz n) (wt_pos a Z))
  rw [Finset.sum_mul]
  exact le_of_eq (sum_congr rfl fun X hx => (prod_sdiff (above_iff.mp hx).2).symm)

lemma Size.all_supersets (h : Size a N σ K) (hu : U ∈ six N) (hz : Z ∈ six N) (n) :
    ∑ X ∈ above (block N n U) Z, wt a (X \ Z) ≤ K^6 :=
  h.rates.all_supersets hu hz n

lemma Size.all_weight (h : Size a N σ K) (hu : U ∈ six N) (hz : Z ∈ six N) (n) :
    ∑ X ∈ above (block N n U) Z, wt a X ≤ K^6*wt a Z :=
  h.rates.all_weight hu hz n

end Erdos749.Moment.Sextet
