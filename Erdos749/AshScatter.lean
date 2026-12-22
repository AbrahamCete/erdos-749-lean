import Erdos749.AshMix

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Choose a family of CRT coordinates with many distinct attainable
residues. A large alphabet is only paid for on discarded coordinates.
-/

variable {S T : Finset ℕ}

lemma Mix.expand {V : Finset ℕ} (h : V ⊆ S) {δ : ℝ} (hm : Mix k L M V δ) :
    Mix k L M S δ := by
  intro _ f hf
  obtain ⟨v,hv,he⟩ := hm f hf
  exact ⟨v,fun i => h (hv i),he⟩

lemma rise [NeZero d] [Fact p.Prime] {I : Finset ℕ}
    (ht : ∀ q ∈ T, q.Prime ∧ q ≤ L) (hp : p ≤ L)
    (hc : p.Coprime (base T)) (hi : I ⊆ T) (hn : p ∉ I)
    (hk : 16*L^3*2^k ≤ d^k)
    (hw : Mix k L (base I) (broad p (base T) d S) (I.card * loss L)) :
    Mix k L (base (insert p I)) S ((insert p I).card * loss L) := by
  have hI : base I ∣ base T := prod_dvd_prod_of_subset _ _ id hi
  have : NeZero (base I) := ⟨(base_pos fun _ hx => (ht _ (hi hx)).1).ne'⟩
  have hb : base (insert p I) = p * base I := prod_insert hn
  rw [hb,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  intro _
  exact extend hp hI (hc.of_dvd_right hI) hk hw

theorem strata {D : ℕ} [NeZero d] [NeZero D] (hs : S.Nonempty)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≤ L) (hk : 16*L^3*2^k ≤ d^k) (hu : 16*L^3*2^u ≤ D^u) :
    ∃ I ⊆ T, ∃ J ⊆ T, Mix k L (base I) S (I.card * loss L) ∧
      Mix u L (base J) S (J.card * loss L) ∧
      (tails (base T) S).card ≤ (4*d)^T.card * (4*D)^I.card * (4*L)^J.card := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have hh (k : ℕ) : Mix k L (base ∅) S ((∅ : Finset ℕ).card * loss L) := by
      simp only [base,prod_empty,card_empty,Nat.cast_zero,zero_mul]
      intro _
      exact trivial_mix hs
    refine ⟨∅,Subset.rfl,∅,Subset.rfl,hh k,hh u,?_⟩
    simp only [card_empty,pow_zero,mul_one]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hy
    simp [base,Nat.mod_one]
  | @insert p T hp ih =>
    simp only [forall_mem_insert] at ht
    obtain ⟨⟨h0,h1⟩,ht⟩ := ht
    have hc : p.Coprime (base T) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes h0 (ht _ hq).1).mpr (by rintro rfl;contradiction)
    have hm := base_pos (T:=T) fun _ hx => (ht _ hx).1
    have : Fact p.Prime := ⟨h0⟩
    have he : base (insert p T) = p * base T := prod_insert hp
    rw [he,card_insert_of_notMem hp]
    rcases three (S:=S) h0.pos hm hc d D with h|h|h
    · obtain ⟨I,hi,J,hj,hw,hv,hr⟩ := ih hs ht
      refine ⟨I,hi.trans (subset_insert ..),J,hj.trans (subset_insert ..),hw,hv,h.trans ?_⟩
      rw [pow_succ',mul_assoc (4*d),mul_assoc (4*d)]
      exact Nat.mul_le_mul_left _ hr
    · have hy : (broad p (base T) d S).Nonempty :=
        image_nonempty.mp (card_pos.mp (Nat.pos_of_mul_pos_left ((peer hs _).trans_le h)))
      obtain ⟨I,hi,J,hj,hw,hv,hr⟩ := ih hy ht
      have hn : p ∉ I := fun hh => hp (hi hh)
      refine ⟨_,insert_subset_insert p hi,J,hj.trans (subset_insert ..),
        rise ht h1 hc hi hn hk hw,hv.expand (filter_subset _ _),h.trans ?_⟩
      have hz := Nat.le_mul_of_pos_left (4*D) (by have := NeZero.pos d;omega : 0 < 4*d)
      apply (Nat.mul_le_mul hz hr).trans_eq
      rw [card_insert_of_notMem hn,pow_succ (4*d),pow_succ (4*D)]
      ring
    · have hy : (broad p (base T) D S).Nonempty :=
        image_nonempty.mp (card_pos.mp (Nat.pos_of_mul_pos_left ((peer hs _).trans_le h)))
      obtain ⟨I,hi,J,hj,hw,hv,hr⟩ := ih hy ht
      have hn : p ∉ J := fun hh => hp (hj hh)
      refine ⟨I,hi.trans (subset_insert ..),_,insert_subset_insert p hj,
        hw.expand (filter_subset _ _),rise ht h1 hc hj hn hu hv,h.trans ?_⟩
      have hz : 4*p ≤ 4*d*(4*L) :=
        (Nat.mul_le_mul_left 4 h1).trans (Nat.le_mul_of_pos_left _ (by have := NeZero.pos d;omega))
      apply (Nat.mul_le_mul hz hr).trans_eq
      rw [card_insert_of_notMem hn,pow_succ (4*d),pow_succ (4*L)]
      ring

end Erdos749.Ash
