import Erdos749.CrownGate

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma Hook.residual (h : Hook I Y) (P : V) :
    Visible P ((I ∪ Y) \ P) := by
  obtain ⟨n,hs,_⟩ := h.axis
  refine fun i hi => ⟨_,n,(mem_sdiff.mp hi).1,⟨?_,hs,h.eight.ge⟩⟩
  intro j hj
  by_cases hh : j ∈ P
  · exact mem_union_left _ hh
  exact mem_union_right _ (mem_sdiff.mpr ⟨hj,hh⟩)

lemma Hook.known (h : Hook I Y) (hs : Quint.Sym n (I ∪ Y))
    (hf : (I ∪ Y) \ P ∈ gates P N) (hg : ¬ cheap a P N ((I ∪ Y) \ P)) :
    n ∈ values P := by
  obtain ⟨hd,_,hh⟩ := gate_iff.mp hf
  by_contra ht
  have hw : Witness P ((I ∪ Y) \ P) (I ∪ Y) n :=
    ⟨by rw [union_sdiff_self_eq_union]; exact subset_union_right,hs,h.eight.ge⟩
  have hc : 2 < ((I ∪ Y) ∩ P).card := by
    have := card_sdiff_add_card_inter (I ∪ Y) P; have := h.eight; omega
  obtain ⟨Z,hz,he⟩ := reveal a hw ht hd hc
  exact hg (Or.inr ⟨_,mem_union_right _ hz,he⟩)

lemma Hook.shut (h : Hook I Y) (hs : Quint.Sym n (I ∪ Y)) (hn : n ∉ values I)
    (hf : (I ∪ Y) \ P ∈ gates P N) (hg : ¬ cheap a P N ((I ∪ Y) \ P))
    (hi : i ∈ I) (hp : i ∈ P) : n-i ∈ P := by
  by_contra he
  obtain ⟨h1,h2⟩ := h.cross hs hn hi
  exact hg (Or.inl (Or.inl ⟨_,mem_sdiff.mpr ⟨mem_union_right _ h2,he⟩,
    mate (h.known hs hf hg) hp (by omega)⟩))

/-- If the second reflection spends nothing, both mates of the shared
anchors must have been published up front. Their difference forces
the second anchor once the first anchor and its first mate are known. -/
theorem spark (h : Hook I Y) (g : Hook I Z) (hi : Disjoint I X) (hy : Disjoint Y Z)
    (hu : (I ∪ Y) \ X ∈ gates X N)
    (hv : (I ∪ Z) \ (X ∪ ((I ∪ Y) \ X)) ∈ gates (X ∪ ((I ∪ Y) \ X)) N) :
    cheap a X N ((I ∪ Y) \ X) ∨
    cheap a (X ∪ ((I ∪ Y) \ X)) N ((I ∪ Z) \ (X ∪ ((I ∪ Y) \ X))) := by
  by_contra! hh
  obtain ⟨h1,h2⟩ := hh
  obtain ⟨n,hs,hn⟩ := h.axis
  obtain ⟨m,ht,hm⟩ := g.axis
  have he (i) (hi' : i ∈ I) : i ∈ (I ∪ Y) \ X :=
    mem_sdiff.mpr ⟨mem_union_left _ hi',disjoint_left.mp hi hi'⟩
  have hf (i) (hi' : i ∈ I) : m-i ∈ X := by
    have hd := g.shut ht hm hv h2 hi' (mem_union_right _ (he _ hi'))
    have hz := (g.cross ht hm hi').2
    refine (mem_union.mp hd).resolve_right (fun hk => ?_)
    exact (mem_union.mp (mem_sdiff.mp hk).1).elim
      (fun hl => disjoint_left.mp g.dis hl hz) (fun hl => disjoint_left.mp hy hl hz)
  obtain ⟨i,hi',j,hj,hij⟩ := one_lt_card.mp (show 1 < I.card by rw [h.two];decide)
  obtain ⟨hl,hk⟩ := h.cross hs hn hi'
  have hu' := h.known hs hu h1
  have hi'' := (g.cross ht hm hi').1
  have hj' := (g.cross ht hm hj).1
  have hw : n-i ∉ X := by
    intro hq
    exact h1 (Or.inl (Or.inl ⟨i,he _ hi',mate hu' hq (by omega)⟩))
  have hr : n-i ∈ (I ∪ Y) \ X := mem_sdiff.mpr ⟨mem_union_right _ hk,hw⟩
  have hg (x) (hx : x ∈ X) : x ∈ X ∪ {i,n-i} := mem_union_left _ hx
  have ho : i ∈ X ∪ {i,n-i} := mem_union_right _ (mem_insert_self _ _)
  have he' : m ∈ values (X ∪ {i,n-i}) := sum_known ho (hg _ (hf i hi')) (by omega)
  exact h1 (Or.inl (Or.inr ⟨i,he _ hi',n-i,hr,fun hq => disjoint_left.mp h.dis hi'
    (hq ▸ hk),matched hu' (by omega),j,he _ hj,hij.symm,
    fun hq => disjoint_left.mp h.dis hj (hq.symm ▸ hk),mate he' (hg _ (hf j hj)) (by omega)⟩))

end Erdos749.Moment.Crown
