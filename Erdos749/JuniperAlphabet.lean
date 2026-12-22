import Erdos749.JuniperRack

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! A many-letter shattering bound for CRT boxes, with a price
depending only on the primes on which letters are retained. -/

variable {S T E I : Finset ℕ} {W : Tray}

def base (T : Finset ℕ) := ∏ p ∈ T, p

lemma base_pos (ht : ∀ p ∈ T, p.Prime) : 0 < base T :=
  prod_pos fun _ hp => (ht _ hp).pos

lemma base_mem (hp : p ∈ T) : p ∣ base T := dvd_prod_of_mem id hp

lemma base_eq (ht : ∀ p ∈ T, p.Prime) (he : ∀ p ∈ T, (a : ZMod p) = b) :
    a ≡ b [MOD base T] := by
  induction T using Finset.induction_on with
  | empty => simp [base,Nat.ModEq,Nat.mod_one]
  | @insert p T hp ih =>
    simp only [forall_mem_insert] at ht he
    rw [base,prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes ht.1 (ht.2 _ hq)).mpr (by rintro rfl;contradiction)))).mp
      ⟨(ZMod.natCast_eq_natCast_iff ..).mp he.1,ih ht.2 he.2⟩

lemma peer (hn : S.Nonempty) (M) : 0 < (tails M S).card :=
  card_pos.mpr (hn.image _)

lemma spare {p : ℕ} (hi : p ∉ I) (hw : I ⊆ T)
    (h : Lands I W (retain p (base T) S E)) (he : E ⊆ range p) :
    ∃ V : Tray, Lands (insert p I) V S ∧ (V p).card = E.card ∧
      ∀ q ∈ I, V q = W q := by
  let V : Tray := fun q => if q = p then E.image (Nat.cast : ℕ → ZMod q) else W q
  have hp : V p = E.image (Nat.cast : ℕ → ZMod p) := by simp [V]
  have hv (q) (hq : q ∈ I) : V q = W q := by
    have hh : q ≠ p := by rintro rfl;contradiction
    simp [V,hh]
  refine ⟨V,?_,?_,hv⟩
  · intro z hz
    obtain ⟨b,hb,hb'⟩ := h z (fun q hq => by
      rw [← hv q hq];exact hz _ (mem_insert_of_mem hq))
    have hj := hz _ (mem_insert_self ..)
    rw [hp] at hj
    obtain ⟨u,hu,hu'⟩ := mem_image.mp hj
    obtain ⟨a,ha,ha',ha''⟩ := rack_mem.mp ((mem_filter.mp hb).2 hu)
    refine ⟨a,ha,fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl|hq
    · rw [← hu']
      exact (ZMod.natCast_eq_natCast_iff ..).mpr (ha'' ▸ Nat.mod_modEq _ _).symm
    rw [← hb' _ hq]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd (base_mem (hw hq)) ha')
  · rw [hp]
    apply card_image_of_injOn
    intro x hx y hy he'
    exact ((ZMod.natCast_eq_natCast_iff ..).mp he').eq_of_lt_of_lt
      (mem_range.mp (he hx)) (mem_range.mp (he hy))

theorem alphabet (hd : 0 < d) (hs : S.Nonempty)
    (ht : ∀ p ∈ T, p.Prime ∧ d ≤ p ∧ p ≤ L) :
    ∃ I ⊆ T, ∃ W : Tray, Lands I W S ∧ (∀ p ∈ I, (W p).card=d) ∧
      (tails (base T) S).card ≤ (2*d)^T.card * (L^(d+1))^I.card := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    refine ⟨∅,Subset.rfl,fun _ => ∅,fun _ _ => ?_,by simp,?_⟩
    · obtain ⟨a,ha⟩ := hs
      exact ⟨a,ha,by simp⟩
    · simp only [card_empty,pow_zero,mul_one]
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hy
      simp [base,Nat.mod_one]
  | @insert p T hp ih =>
    simp only [forall_mem_insert] at ht
    obtain ⟨⟨h0,h1,h2⟩,ht⟩ := ht
    have hc : p.Coprime (base T) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes h0 (ht _ hq).1).mpr (by rintro rfl;contradiction)
    have hm := base_pos (T:=T) fun _ hx => (ht _ hx).1
    have he : base (insert p T) = p * base T := prod_insert hp
    rw [he,card_insert_of_notMem hp]
    rcases extract (S:=S) h0.pos hm hc h1 with h|⟨E,he,hE,h⟩
    · obtain ⟨I,hi,W,hw,hv,hu⟩ := ih hs ht
      refine ⟨I,hi.trans (subset_insert ..),W,hw,hv,h.trans ?_⟩
      rw [pow_succ',mul_assoc (2*d)]
      exact Nat.mul_le_mul_left _ hu
    have hy : (retain p (base T) S E).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn] at h
      simp [tails] at h
      exact hs.ne_empty h
    obtain ⟨I,hi,W,hw,hv,hu⟩ := ih hy ht
    have hn : p ∉ I := fun hh => hp (hi hh)
    obtain ⟨V,hV,hp',hI⟩ := spare hn hi hw he
    refine ⟨_,insert_subset_insert p hi,V,hV,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact hp'.trans hE
      rw [hI _ hq,hv _ hq]
    apply h.trans
    have hz : 2*p^(d+1) ≤ 2*d*L^(d+1) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hd) (Nat.pow_le_pow_left h2 _)
    apply (Nat.mul_le_mul hz hu).trans_eq
    rw [card_insert_of_notMem hn,pow_succ (2*d),pow_succ (L^(d+1))]
    ring

end Erdos749.Juniper
