import Erdos749.CascadeUniform

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

open Erdos749.Tagged.Scheme (flip_sum)

/-! Only the innermost clock must pay for ordinary double hits. -/

variable {k l N p D : ℕ} [Fact p.Prime] {S : Finset Link} {x y : Link}

def repeaters (R : Row p) (k l : ℕ) (S : Finset Link) :=
  S.filter fun x => ∃ y ∈ S, Same R k l x y ∧ x ≠ y

lemma one_hit (hN : k ≤ N) (hs : Bounded p k l S) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ((space p N).filter (fun w => Same (extend w) k l x y)).card * p^(k-l) ≤ (space p N).card := by
  let U := (space p N).filter (fun w => Same (extend w) k l x y)
  rcases U.eq_empty_or_nonempty with h|⟨r,hr⟩
  · change U.card * _ ≤ _
    simp [h]
  let f : Fin 0 → Link := Fin.elim0
  have hf : Fresh p l x f y := by
    by_contra hn
    apply hne
    refine from_tests (x := x) hs hx hy (mem_filter.mp hr).2 (fun a => ?_)
    have he : test x y a = 0 := by
      by_contra h
      exact hn ⟨a,fun i => Fin.elim0 i,h⟩
    rw [he]; simp [test]
  have sub : U ⊆ accept p N k l S x f y := by
    intro w hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => Fin.elim0 i⟩,
      mem_filter.mpr ⟨hy,(mem_filter.mp hw).2⟩⟩
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
    ((fresh_count hN hf).trans (card_le_card (filter_subset _ _)))

lemma repeat_total (hN : k ≤ N) (hs : Bounded p k l S) {T : ℕ}
    (ht : ∀ x ∈ S, (S.filter (Aligned l x)).card ≤ T) :
    (∑ w ∈ space p N, (repeaters (extend w) k l S).card) * p^(k-l) ≤
      S.card*T*(space p N).card := by
  let B := fun x => (space p N).filter fun w => x ∈ repeaters (extend w) k l S
  have he := flip_sum (space p N) S (fun w => repeaters (extend w) k l S) B
    (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _)
    (fun w hw _ _ => by simp [B,hw]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he,Finset.sum_mul,mul_assoc,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  let E := (S.filter (Aligned l x)).erase x
  let F := fun y => (space p N).filter fun w => Same (extend w) k l x y
  have hb : B x ⊆ E.biUnion F := by
    intro w hw
    obtain ⟨hw,hh⟩ := mem_filter.mp hw
    obtain ⟨y,hy,hy',hne⟩ := (mem_filter.mp hh).2
    exact mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨Ne.symm hne,mem_filter.mpr ⟨hy,hy'.1⟩⟩,
      mem_filter.mpr ⟨hw,hy'⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card hb).trans card_biUnion_le))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _y ∈ E, (space p N).card := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      exact one_hit hN hs hx (mem_filter.mp hy).1 (Ne.symm hne)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans (ht x hx))

namespace Clock
variable (c : Clock)

def trouble (R : Row p) (k l : ℕ) := repeaters R k l (c.words k ×ˢ c.words l)
def Quiet (k l : ℕ) (R : Row p) := (c.trouble R k l).card ≤ 2^((c.e-5)*k)

def BottomRate (D k l : ℕ) :=
  2*(c.e*(k+l))+4+4*k ≤ (c.e-5)*k+c.h*l+D*(k-l)

lemma budget (hN : k ≤ N) (hp : 2^D ≤ p) (hD : c.h ≤ D) (hl : l < k)
    (ht : c.Active k l → c.BottomRate D k l) :
    Risk (space p N) (2^(4*k)) (fun w => c.Quiet k l (extend w)) := by
  by_cases ha : c.Active k l
  · let S := c.words k ×ˢ c.words l
    have H := (Nat.pow_le_pow_right (by decide : 0 < 2) hD).trans hp
    have hs : Bounded p k l S := by
      intro x hx
      exact ⟨(c.small _ _ (mem_product.mp hx).1).mono H,
        (c.small _ _ (mem_product.mp hx).2).mono H⟩
    have he := repeat_total hN hs (fun _ hx => c.count hl.le ha hx)
    have hc : S.card ≤ 2^(c.e*(k+l)) := by
      rw [mul_add,pow_add,show S.card = _ from card_product _ _]
      exact Nat.mul_le_mul (c.upper k) (c.upper l)
    have hw : c.s.width k l * 2^(c.h*l) ≤ 2 * 2^(c.e*(k+l)) := by
      have hh := Nat.div_mul_le_self (2*c.s.P k*c.s.P l) (c.s.D^l)
      change c.s.width k l * c.s.D^l ≤ 2*c.s.P k*c.s.P l at hh
      rw [Tagged.Scheme.P,Tagged.Scheme.P,mul_assoc,← pow_add,← mul_add,c.s.D_power] at hh
      exact hh
    apply Risk.markov (T := 2^((c.e-5)*k)) (f := fun w => (c.trouble (extend w) k l).card)
      (by positivity) _ (fun _ _ h => h)
    apply le_of_mul_le_mul_right _ (show 0 < p^(k-l)*2^(c.h*l) from
      Nat.mul_pos (pow_pos (Fact.out (p := p.Prime)).pos _) (by positivity))
    calc
      _ = ((∑ w ∈ space p N, (repeaters (extend w) k l S).card)*p^(k-l)) *
            (2^(c.h*l)*2^(4*k)) := by unfold trouble S; ring
      _ ≤ S.card*(6*c.s.width k l)*(space p N).card * (2^(c.h*l)*2^(4*k)) :=
        Nat.mul_le_mul_right _ he
      _ = S.card*(6*(c.s.width k l*2^(c.h*l)))*2^(4*k)*(space p N).card := by ring
      _ ≤ 2^(c.e*(k+l))*(6*(2*2^(c.e*(k+l))))*2^(4*k)*(space p N).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hw)))
      _ ≤ 2^(2*(c.e*(k+l))+4+4*k)*(space p N).card := by
        rw [pow_add,pow_add,two_mul (c.e*(k+l)),pow_add (2:ℕ) (c.e*(k+l))]
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        rw [← mul_assoc 6,mul_comm (6*2),← mul_assoc]
        exact Nat.mul_le_mul_left _ (by decide)
      _ ≤ 2^((c.e-5)*k+c.h*l+D*(k-l))*(space p N).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (ht ha))
      _ = 2^((c.e-5)*k)*(space p N).card*((2^D)^(k-l)*2^(c.h*l)) := by
        rw [pow_add,pow_add,pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _))
  · apply Risk.sure
    intro w _
    have he : c.trouble (extend w) k l = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hx,y,hy,he,hn⟩ := mem_filter.mp hx
      exact hn (c.pinned hl ha hx hy he.1)
    simp [Quiet,he]

end Clock

end Erdos749.Cascade
