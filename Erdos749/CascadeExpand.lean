import Erdos749.CascadeAverage

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! Remove a whole repeated-primary group before looking at another
representative. The truncated exponential counts every possible
multiplicity, including repetitions inside a group. -/

namespace Level
variable (d : Level) {p k l loss toll cap : ℕ} [Fact p.Prime] {R : Row p}
    {X : Book} {s : State} {τ : Deal} {x y : Link} {S : Finset Link}

def hits (X : Book) (τ : Deal) (k l : ℕ) (S : Finset Link) :=
  S.filter (d.Ret X τ k l)

def after (k l : ℕ) (x : Link) (S : Finset Link) := S.filter (d.Apart k l x)

def expand (s : State) (R : Row p) (X : Book) (k l : ℕ) (τ : Deal) :
    ℕ → Finset Link → ℕ
  | 0, _ => 1
  | j+1, S => 1 + ∑ y ∈ S, power s.w k l * d.charge s R X k l τ y *
      expand s R X k l τ j (d.after k l y S)

lemma remove (hp : 2*d.A < p) (hl : l ≤ k) (hs : S ⊆ fibre R k l (d.links k l) x)
    (hy : y ∈ d.hits X τ k l S) :
    (d.hits X τ k l S).card ≤ freq R X k l (d.tails τ k l y) +
      (d.hits X τ k l (d.after k l y S)).card := by
  let T := d.hits X τ k l S
  let U := T.filter (fun z => ¬d.Apart k l y z)
  have he : T.filter (d.Apart k l y) = d.hits X τ k l (d.after k l y S) := by
    ext z
    simp only [T,hits,after,mem_filter]
    tauto
  obtain ⟨hy,hk⟩ := mem_filter.mp hy
  obtain ⟨hy,ha⟩ := mem_filter.mp (hs hy)
  have hb : U.card ≤ freq R X k l (d.tails τ k l y) := by
    apply d.group_bound hp (d.pairs_info.mpr ⟨hy,hk⟩)
    · intro z hz
      obtain ⟨hz,hq⟩ := mem_filter.mp (mem_filter.mp hz).1
      obtain ⟨hz,he'⟩ := mem_filter.mp (hs hz)
      exact mem_filter.mpr ⟨d.pairs_info.mpr ⟨hz,hq⟩,ha.symm.trans he'⟩
    · intro z hz
      obtain ⟨hz,hn⟩ := mem_filter.mp hz
      obtain ⟨hz,he'⟩ := mem_filter.mp (hs (mem_filter.mp hz).1)
      exact d.together hl hy hz (ha.symm.trans he').1 hn
  have hh : (T.filter (d.Apart k l y)).card + U.card = T.card :=
    card_filter_add_card_filter_not _
  rw [← he]
  change T.card ≤ _
  omega

lemma majorize (h : Stock s R X d.r d.b loss toll cap) (hp : 2*d.A < p)
    (hkl : Mixed s k l) (τ : Deal) (j : ℕ) (hs : S ⊆ fibre R k l (d.links k l) x) :
    power s.w k l ^ min j (d.hits X τ k l S).card ≤ d.expand s R X k l τ j S := by
  induction j generalizing S with
  | zero => simp [expand]
  | succ j ih =>
    rw [expand]
    rcases (d.hits X τ k l S).eq_empty_or_nonempty with he|⟨y,hy⟩
    · simp [he]
    have hy' := (mem_filter.mp hy).2
    have hc := h.mixed _ _ hkl _ (d.tails_mem hy')
    have hh := d.remove hp hkl.2.1.le hs hy
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (single_le_sum (f := fun y => power s.w k l * d.charge s R X k l τ y *
      d.expand s R X k l τ j (d.after k l y S)) (fun _ _ => Nat.zero_le _) (mem_filter.mp hy).1)
    apply le_trans _ (Nat.mul_le_mul_left _ (ih ((filter_subset _ _).trans hs)))
    simp only [charge,hy',↓reduceIte,mass,weight]
    rw [← pow_succ',← pow_add]
    unfold after at hh
    apply Nat.pow_le_pow_right (power_pos _ _ _)
    omega

lemma base_term (h : Stock s R X d.r d.b loss toll cap) (hp : 2*d.A < p)
    (hkl : Mixed s k l) (hx : x ∈ pairs (d.batch X τ) k l) :
    mass R (d.batch X τ) s.g (power s.w k l) k l x ≤ d.charge s R X k l τ x *
      d.expand s R X k l τ s.g (d.after k l x (fibre R k l (d.links k l) x)) := by
  let S := fibre R k l (d.links k l) x
  have he : fibre R k l (pairs (d.batch X τ) k l) x = d.hits X τ k l S := by
    ext z
    simp only [S,hits,fibre,mem_filter,d.pairs_info]
    tauto
  obtain ⟨hx',ht⟩ := d.pairs_info.mp hx
  have hh := d.remove (τ := τ) (X := X) (x := x) (y := x) hp hkl.2.1.le (Subset.refl S)
    (mem_filter.mpr ⟨mem_filter.mpr ⟨hx',Same.refl _ _ _ _⟩,ht⟩)
  have hc := h.mixed _ _ hkl _ (d.tails_mem ht)
  apply le_trans _ (Nat.mul_le_mul_left _ (d.majorize h hp hkl τ s.g
    (show d.after k l x S ⊆ S from filter_subset _ _)))
  simp only [charge,ht,↓reduceIte,mass,weight]
  rw [← pow_add,show freq R (d.batch X τ) k l x = (d.hits X τ k l S).card from congrArg Finset.card he]
  apply Nat.pow_le_pow_right (power_pos _ _ _)
  omega

end Level

end Erdos749.Cascade
