import Erdos749.ShardMoment

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

namespace Lens

/-! The two competitors have to span two directions on the
*upper* halves. Inactive lower labels have already been reset. -/

open Erdos749.Tagged.Scheme (flip_sum)

variable {k l N p T : ℕ} [Fact p.Prime] (s : Lens p) {S : Finset Link} {x y z : Link}

lemma one_hit (hN : 2*k ≤ N) (hs : s.Fits k l S) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ((space p N).filter (fun w => s.Match (extend w) k l x y)).card * p^(k-l) ≤ (space p N).card := by
  let U := (space p N).filter (fun w => s.Match (extend w) k l x y)
  rcases U.eq_empty_or_nonempty with h|⟨r,hr⟩
  · change U.card * _ ≤ _
    simp [h]
  let f : Fin 0 → Link := Fin.elim0
  have hf : s.Free l x f y := by
    by_contra hn
    apply hne
    refine s.from_tests (x := x) hs hx hy (mem_filter.mp hr).2 (fun a => ?_)
    have he : test (s.spread x) (s.spread y) a = 0 := by
      by_contra h
      exact hn ⟨a,fun i => Fin.elim0 i,h⟩
    rw [he]; simp [test]
  have sub : U ⊆ s.also N k l S x f y := by
    intro w hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => Fin.elim0 i⟩,
      mem_filter.mpr ⟨hy,(mem_filter.mp hw).2⟩⟩
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
    ((s.fresh_count hN hf).trans (card_le_card (filter_subset _ _)))

def pairEvent (N k l : ℕ) (x y z : Link) :=
  (space p N).filter fun w => s.Match (extend w) k l x y ∧ s.Match (extend w) k l x z

lemma pair_count (hN : 2*k ≤ N) (hs : s.Fits k l S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hne : x ≠ y)
    (hf : s.Free l x (fun _ : Fin 1 => y) z) :
    (s.pairEvent N k l x y z).card * (p^(k-l))^2 ≤ (space p N).card := by
  let f := fun _ : Fin 1 => y
  have hh : s.pairEvent N k l x y z ⊆ s.also N k l S x f z := by
    intro w hw
    obtain ⟨hw,hm,hn⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,fun _ => mem_filter.mpr ⟨hy,hm⟩⟩,
      mem_filter.mpr ⟨hz,hn⟩⟩
  have ha : s.holds N k l S x f ⊆ (space p N).filter fun w => s.Match (extend w) k l x y :=
    fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((mem_filter.mp hw).2 0)).2⟩
  rw [sq,← mul_assoc]
  exact (Nat.mul_le_mul_right _ (((Nat.mul_le_mul_right _ (card_le_card hh)).trans
    (s.fresh_count hN hf)).trans (card_le_card ha))).trans (s.one_hit hN hs hx hy hne)

def tests (l : ℕ) (S : Finset Link) (x : Link) :=
  let B := S.filter (Aligned l x)
  (B ×ˢ B).filter fun yz => x ≠ yz.1 ∧ s.Free l x (fun _ : Fin 1 => yz.1) yz.2

def triples (R : Row p) (k l : ℕ) (S : Finset Link) :=
  S.filter fun x => ∃ yz ∈ s.tests l S x, s.Match R k l x yz.1 ∧ s.Match R k l x yz.2

lemma triple_total (hN : 2*k ≤ N) (hs : s.Fits k l S)
    (ht : ∀ x ∈ S, (S.filter (Aligned l x)).card ≤ T) :
    (∑ w ∈ space p N, (s.triples (extend w) k l S).card) * (p^(k-l))^2 ≤
      S.card*T^2*(space p N).card := by
  let B := fun x => (space p N).filter fun w => x ∈ s.triples (extend w) k l S
  have he := flip_sum (space p N) S (fun w => s.triples (extend w) k l S) B
    (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _)
    (fun w hw _ _ => by simp [B,hw]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he,Finset.sum_mul,mul_assoc,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  let E := s.tests l S x
  let F (yz : Link × Link) := s.pairEvent N k l x yz.1 yz.2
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
      exact s.pair_count hN hs hx (mem_filter.mp hy).1 (mem_filter.mp hz).1 hne hf
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      apply le_trans (card_filter_le _ _)
      rw [card_product,sq]
      exact Nat.mul_le_mul (ht x hx) (ht x hx)

end Lens

end Erdos749.Shard
