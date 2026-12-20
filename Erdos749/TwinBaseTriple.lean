import Erdos749.TwinBasePair

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade.TwinBase

/-! Erase upper endpoints of fresh triples. This count can use the
entire pool: only the eventual surviving words need to be spherical. -/

open Erdos749.Tagged.Scheme (flip_sum)

variable {k l N p T : ℕ} [Fact p.Prime] {S : Finset Link} {x : Link}

def tests (p l : ℕ) (S : Finset Link) (x : Link) :=
  let B := S.filter (Aligned l x)
  (B ×ˢ B).filter fun yz => x ≠ yz.1 ∧ Fresh p l x (fun _ : Fin 1 => yz.1) yz.2

def triples (R : Row p) (k l : ℕ) (S : Finset Link) :=
  S.filter fun x => ∃ yz ∈ tests p l S x, Same R k l x yz.1 ∧ Same R k l x yz.2

lemma triple_total (hN : k ≤ N) (hs : Bounded p k l S)
    (ht : ∀ x ∈ S, (S.filter (Aligned l x)).card ≤ T) :
    (∑ w ∈ space p N, (triples (extend w) k l S).card) * (p^(k-l))^2 ≤
      S.card*T^2*(space p N).card := by
  let B := fun x => (space p N).filter fun w => x ∈ triples (extend w) k l S
  have he := flip_sum (space p N) S (fun w => triples (extend w) k l S) B
    (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _)
    (fun w hw _ _ => by simp [B,hw]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he,Finset.sum_mul,mul_assoc,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  let E := tests p l S x
  let F (yz : Link × Link) := pairEvent p N k l x yz.1 yz.2
  have hb : B x ⊆ E.biUnion F := by
    intro w hw
    obtain ⟨hw,hh⟩ := mem_filter.mp hw
    obtain ⟨yz,hz,hy⟩ := (mem_filter.mp hh).2
    exact mem_biUnion.mpr ⟨yz,hz,mem_filter.mpr ⟨hw,hy⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card hb).trans card_biUnion_le))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ E, (space p N).card := by
      refine sum_le_sum fun yz hyz => ?_
      obtain ⟨hh,hne,hf⟩ := mem_filter.mp hyz
      obtain ⟨hy,hz⟩ := mem_product.mp hh
      exact pair_count hN hs hx (mem_filter.mp hy).1 (mem_filter.mp hz).1 hne hf
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      apply le_trans (card_filter_le _ _)
      rw [card_product,sq]
      exact Nat.mul_le_mul (ht x hx) (ht x hx)

omit [Fact p.Prime] in
lemma no_triple {A : ℕ} {R : Row p} {Y : Finset Link} (hY : Y ⊆ S)
    (hu : ∀ y ∈ Y, Short l A y.2)
    (he : ∀ y ∈ Y, radius l x.2 = radius l y.2)
    (hi : ∀ y ∈ Y, ∀ z ∈ Y, Same R k l y z → y.2 = z.2 → y = z)
    (hp : A*A*2 ≤ p) (hx : x ∈ Y) (ht : x ∉ triples R k l S) :
    (fibre R k l Y x).card ≤ 2 := by
  let B := fibre R k l Y x
  have hb : (B.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hxy,hy⟩ := mem_erase.mp hy
    obtain ⟨hxz,hz⟩ := mem_erase.mp hz
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    by_contra hne
    have hf := fresh (hu _ hx) (hu _ hy) (hu _ hz) (he _ hy) (he _ hz)
      (fun hh => hxy.symm (hi _ hx _ hy hy' hh))
      (fun hh => hxz.symm (hi _ hx _ hz hz' hh))
      (fun hh => hne (hi _ hy _ hz (hy'.symm.trans hz') hh)) hy'.1 hz'.1 hp
    exact ht (mem_filter.mpr ⟨hY hx, (y,z),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hY hy,hy'.1⟩,mem_filter.mpr ⟨hY hz,hz'.1⟩⟩,hxy.symm,hf⟩,hy',hz'⟩)
  have hh : x ∈ B := mem_filter.mpr ⟨hx,Same.refl _ _ _ _⟩
  change B.card ≤ 2
  rw [← card_erase_add_one hh]
  omega

end Erdos749.Cascade.TwinBase
