import Erdos749.CrownHook

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def turns (P : V) := (image₂ (· - ·) (values P) (values P)).image (· / 4)

def trail (P : V) := image₂ (· + ·) P (turns P) ∪ image₂ (· - ·) P (turns P)

lemma trail_card (hp : P.card ≤ 6) : (trail P).card ≤ 20000 := by
  have hh : (values P).card ≤ 36 := (card_image₂_le _ _ _).trans (Nat.mul_le_mul hp hp)
  have he : (turns P).card ≤ 1296 :=
    card_image_le.trans ((card_image₂_le _ _ _).trans (Nat.mul_le_mul hh hh))
  exact (card_union_le _ _).trans ((Nat.add_le_add
    ((card_image₂_le _ _ _).trans (Nat.mul_le_mul hp he))
    ((card_image₂_le _ _ _).trans (Nat.mul_le_mul hp he))).trans (by decide))

lemma Hook.total (h : Hook I Y) (hs : Quint.Sym n (I ∪ Y)) :
    (∑ i ∈ I, i) + (∑ i ∈ Y, i) = 4*n := by
  let W := I ∪ Y
  have hh : (∑ i ∈ W, i) = ∑ i ∈ W, (n-i) := by
    refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) (fun i hi => (hs i hi).2)
      (fun i hi => (hs i hi).2) (fun i hi => Nat.sub_sub_self (hs i hi).1)
      (fun i hi => Nat.sub_sub_self (hs i hi).1) (fun i hi => ?_)
    exact (Nat.sub_sub_self (hs i hi).1).symm
  have he : (∑ i ∈ W, i) + (∑ i ∈ W, (n-i)) = 8*n := by
    rw [← sum_add_distrib]
    apply (sum_congr rfl fun i hi => Nat.add_sub_of_le (hs i hi).1).trans
    simp [h.eight]
  rw [← sum_union h.dis]
  change (∑ i ∈ W, i) = 4*n
  omega

lemma sum_tag (hi : I ⊆ P) (hh : I.card = 2) : (∑ i ∈ I, i) ∈ values P := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hh
  have he := insert_subset_iff.mp hi
  simpa [hij] using (sum_known he.1 (singleton_subset_iff.mp he.2) (rfl : i+j=i+j))

/-- If two different hooks have the same column, a column point costs
only one of a bounded list of singleton choices from the old anchors.
Use the largest point d that pairs within the first column: d+(m-n)
cannot also pair within that column. -/
lemma twin_lt (hi : I ⊆ P) (hj : J ⊆ P) (h : Hook I Y) (g : Hook J Y)
    (hs : Quint.Sym n (I ∪ Y)) (ht : Quint.Sym m (J ∪ Y)) (hm : n < m) :
    ∃ i ∈ Y, i ∈ trail P := by
  have ht' : m-n ∈ turns P := by
    refine mem_image.mpr ⟨_,mem_image₂.mpr ⟨_,sum_tag hj g.two,_,sum_tag hi h.two,rfl⟩,?_⟩
    have := h.total hs; have := g.total ht
    omega
  let H := Y.filter (fun d => n-d ∈ Y)
  have he : H.Nonempty := by
    obtain ⟨i,h1,j,h2,h3⟩ := mem_image₂.mp (h.internal hs)
    change i+j=n at h3
    exact ⟨i,mem_filter.mpr ⟨h1,by rwa [show n-i=j by omega]⟩⟩
  let d := H.max' he
  obtain ⟨hd,hk⟩ := mem_filter.mp (H.max'_mem he)
  change d ∈ Y at hd
  change n-d ∈ Y at hk
  have hu := (hs _ (mem_union_right _ hd)).1
  have hv := (ht _ (mem_union_right _ hk)).2
  rcases mem_union.mp hv with h1|h1
  · exact ⟨_,hd,mem_union_right _ (mem_image₂.mpr ⟨_,hj h1,_,ht',by omega⟩)⟩
  obtain ⟨hn,hs'⟩ := hs _ (mem_union_right _ h1)
  rcases mem_union.mp hs' with h2|h2
  · exact ⟨_,hk,mem_union_left _ (mem_image₂.mpr ⟨_,hi h2,_,ht',by omega⟩)⟩
  have hh : m-(n-d) ≤ d := H.le_max' _ (mem_filter.mpr ⟨h1,h2⟩)
  omega

lemma twin (hi : I ⊆ P) (hj : J ⊆ P) (h : Hook I Y) (g : Hook J Y) (he : I ≠ J) :
    ∃ i ∈ Y, i ∈ trail P := by
  obtain ⟨n,hs,hn⟩ := h.axis
  obtain ⟨m,ht,_⟩ := g.axis
  rcases lt_trichotomy n m with hm|rfl|hm
  · exact twin_lt hi hj h g hs ht hm
  · exact (he (anchors_eq h g hs ht hn)).elim
  exact twin_lt hj hi g h ht hs hm

end Erdos749.Moment.Crown
