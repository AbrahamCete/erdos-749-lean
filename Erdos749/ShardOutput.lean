import Erdos749.ShardRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

/-! Feed the physical output words to the usual shell encoder with
the zero outer shear. Transfer only at this stage, after pruning. -/

variable (a : Pulse.Kit) (R : Matrix a) {k l : ℕ} {X : Book}

def pages (X : Book) : Book := fun k => (X k).image ((lens a).write R k)
abbrev outSize := ambient (a.D+3)

lemma adjust (hk : X k ⊆ a.full k) : (pages a R X k).card = (X k).card :=
  card_image_of_injOn fun _ hu _ hv he =>
    (lens a).write_inj (raw a (hk hu)) (raw a (hk hv)) he

lemma decode {x : Link} (hx : x ∈ Cascade.pairs (pages a R X) k l) :
    ∃ y ∈ Cascade.pairs X k l, (lens a).send R k l y = x := by
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  obtain ⟨u,hu,heu⟩ := mem_image.mp hu
  obtain ⟨v,hv,hev⟩ := mem_image.mp hv
  exact ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,Prod.ext heu hev⟩

lemma through {t : ℕ} (hl : l ≤ k) (hm : Cascade.pairs X k l ⊆ a.whole k l)
    (ht : ∀ x ∈ Cascade.pairs X k l, ((lens a).group R k l (Cascade.pairs X k l) x).card ≤ t) :
    ∀ x ∈ Cascade.pairs (pages a R X) k l, freq (0 : Row (outSize a)) (pages a R X) k l x ≤ t := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := decode a R hx
  let G := (lens a).group R k l (Cascade.pairs X k l) z
  have hh : fibre (0 : Row (outSize a)) k l (Cascade.pairs (pages a R X) k l)
      ((lens a).send R k l z) ⊆ G.image ((lens a).send R k l) := by
    intro w hw
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    obtain ⟨y,hy,rfl⟩ := decode a R hw
    have hu := fits a k l _ (hm hz)
    have hv := fits a k l _ (hm hy)
    have hp : fieldSize a ≤ outSize a :=
      (range_bound a).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (ambient_bounds (a.D+3)).2.1.le)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,(lens a).transfer hp hl hu.1 hv.1 hu.2 hv.2 h⟩,rfl⟩
  exact (card_le_card hh).trans (card_image_le.trans (ht z hz))

lemma publish {J N loss : ℕ}
    (hs : ∀ k, J ≤ k → k ≤ N → X k ⊆ a.full k)
    (hn : ∀ k, J ≤ k → k ≤ N → 2^((a.e-loss)*k) ≤ (X k).card)
    (hJ : a.start ≤ J)
    (hm : ∀ k l, J ≤ l → l < k → k ≤ N →
      ∀ x ∈ Cascade.pairs X k l, ((lens a).group R k l (Cascade.pairs X k l) x).card ≤ a.g) :
    Stock ⟨J,N,a.g,fun _ _ => 0⟩ (0 : Row (outSize a)) (pages a R X)
      a.e (a.D+3) loss 0 (2^a.m) := by
  have ht (k : ℕ) (hk : J ≤ k) (hk' : k ≤ N) : (pages a R X k).card ≤ 2^(a.e*k) := by
    have h := hs _ hk hk'
    rw [adjust a R h]
    apply (card_le_card h).trans
    rw [a.supply (hJ.trans hk)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  constructor
  · intro k _ y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact ((lens a).small_write R k u).mono (range_bound a)
  · intro k hk
    rw [adjust a R (hs _ hk.1 hk.2)]
    exact hn _ hk.1 hk.2
  · exact fun k hk => ht _ hk.1 hk.2
  · intro k hk
    have hu : Cascade.pairs X k k ⊆ a.whole k k :=
      product_subset_product (hs _ hk.1 hk.2) (hs _ hk.1 hk.2)
    apply through a R le_rfl hu
    intro x hx
    apply le_trans _ (a.diagonal (R := (0 : Row 1)) (hu hx))
    exact card_le_card fun _ hy => mem_filter.mpr
      ⟨hu (mem_filter.mp hy).1,Lens.dummy (mem_filter.mp hy).2.1.1⟩
  · intro k l hl
    have hu : Cascade.pairs X k l ⊆ a.whole k l :=
      product_subset_product (hs _ hl.left.1 hl.left.2) (hs _ hl.right.1 hl.right.2)
    exact through a R hl.2.1.le hu (hm k l hl.1 hl.2.1 hl.2.2)
  · intro k l hl _ _
    simpa [Cascade.mass,Cascade.weight,power] using ht k hl.left.1 hl.left.2

end Erdos749.Shard
