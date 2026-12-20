import Erdos749.SplitPools

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-- The two columns of a pair of joint labels. -/
abbrev Link := Pair × Pair
def left (u : Link) : Pair := (u.1.1,u.2.1)
def right (u : Link) : Pair := (u.1.2,u.2.2)
def split (u : Link) : Link := (left u,right u)

lemma involution : Function.Involutive split := fun _ => rfl

variable {k l : ℕ} {u v : Link}

lemma columns (hk : start ≤ k) (hl : start ≤ l) (hu : u ∈ outer.links k l) :
    left u ∈ primary.pairs k l ∧ right u ∈ aux.pairs k l ∧ right u ∈ inner.links k l := by
  obtain ⟨hp,hq⟩ := mem_product.mp hu
  have ha := mem_product.mp ((outer_spec hk).1 hp)
  have hb := mem_product.mp ((outer_spec hl).1 hq)
  exact ⟨mem_product.mpr ⟨ha.1,hb.1⟩,
    mem_product.mpr ⟨(inner_spec hk).1 ha.2,(inner_spec hl).1 hb.2⟩,
    mem_product.mpr ⟨ha.2,hb.2⟩⟩

lemma close_cols (hk : start ≤ k) (hl : start ≤ l) (hkl : l ≤ k)
    (hv : v ∈ outer.near k l u) :
    left v ∈ primary.mates first k l (left u) ∧
    right v ∈ aux.mates second k l (right u) ∧ right v ∈ inner.near k l (right u) := by
  obtain ⟨hv',he⟩ := mem_filter.mp hv
  obtain ⟨hp,hq,ha⟩ := columns hk hl hv'
  have ht := low_split (u := u.1) (v := u.2) (w := v.1) (z := v.2) hkl he
  exact ⟨mem_filter.mpr ⟨hp,ht.1⟩,mem_filter.mpr ⟨hq,ht.2⟩,
    mem_filter.mpr ⟨ha,(sub_low hkl).mpr ht.2⟩⟩

lemma inner_valid : inner.Valid := by
  constructor
  · exact fun hk => (inner_spec hk).2.2
  · intro k hk u hu v hv he
    apply aux.inject second_tuned hk ((inner_spec hk).1 hu) ((inner_spec hk).1 hv)
    intro i hi
    have hh : Shear.x i (subword k u) = Shear.x i (subword k v) := he i hi
    rwa [sub_spec _ hi,sub_spec _ hi] at hh
  · exact fun hk => (card_le_card (inner_spec hk).1).trans (aux.pool_size hk)
  · intro k l hk hl hkl ha u hu
    have hsub : inner.links k l ⊆ aux.pairs k l := fun v hv =>
      mem_product.mpr ⟨(inner_spec hk).1 (mem_product.mp hv).1,
        (inner_spec hl).1 (mem_product.mp hv).2⟩
    have he : inner.near k l u ⊆ aux.mates second k l u := by
      intro v hv
      have hh := mem_filter.mp hv
      exact mem_filter.mpr ⟨hsub hh.1,(sub_low hkl).mp hh.2⟩
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card he))
      ((aux.count hk hl (hsub hu) (show Active second r k l from ha)).trans ?_)
    exact Nat.pow_le_pow_right (by norm_num) (by change _ ≤ bits r k+bits r l+8; omega)
  · exact fun hk hl ha => aux_price hk hl ha

lemma outer_size (hk : start ≤ k) : (outer.pool k).card ≤ 2^budget k := by
  have ht := card_le_card (outer_spec hk).1
  rw [card_product] at ht
  rw [budget,pow_add]
  exact ht.trans (Nat.mul_le_mul (primary.pool_size hk) (inner_valid.size hk))

lemma paired_count (hk : start ≤ k) (hl : start ≤ l) (hkl : l ≤ k) (ha : Active first e k l)
    (hu : u ∈ outer.links k l) :
    (outer.near k l u).card * 2^(l^2) ≤ 2^(budget k+budget l+8) := by
  have hm : (outer.near k l u).card ≤
      (primary.mates first k l (left u) ×ˢ aux.mates second k l (right u)).card := by
    apply card_le_card_of_injOn split _ involution.injective.injOn
    intro v hv
    have hx := close_cols hk hl hkl hv
    exact mem_product.mpr ⟨hx.1,hx.2.1⟩
  rw [card_product] at hm
  obtain ⟨hx,hy,_⟩ := columns hk hl hu
  have he := Nat.mul_le_mul (primary.count hk hl hx ha) (aux.count hk hl hy (both_active hk hl ha))
  rw [mul_mul_mul_comm,res,res,← pow_add,clocks,← pow_add] at he
  apply (Nat.mul_le_mul_right _ hm).trans
  apply he.trans
  unfold budget
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma outer_valid : outer.Valid := by
  constructor
  · exact fun hk => (outer_spec hk).2.2
  · exact fun hk _ hu _ hv => joint_inj hk (outer_mem hk hu) (outer_mem hk hv)
  · exact fun hk => outer_size hk
  · exact fun hk hl hkl ha _ hu => paired_count hk hl hkl ha hu
  · exact fun hk hl ha => joint_price hk hl ha

end Erdos749.Split
