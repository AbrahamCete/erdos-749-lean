import Erdos749.CascadeExpand

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! The transfer inequality needs no upper bound on the number of
actual links with a common primary pair other than the tail's own cap. -/

namespace Level
variable (d : Level) {p k l D loss toll cap : ℕ} {R : Row p}
    {X : Book} {s : State} {S : Finset Link} {F : Deal → ℕ}

def Pay (D toll : ℕ) (s : State) (k l : ℕ) :=
  s.w k l + (d.excess D k l + 3*k) + (d.r*exposure k l + toll*k) ≤ d.b*exposure k l

lemma one_more (h : Stock s R X d.r d.b loss toll cap) (hkl : Mixed s k l)
    (ht : d.Pay D toll s k l) (hs : S ⊆ d.links k l) (hc : S.card ≤ d.ceiling D k l)
    (hf : ∀ x ∈ S, d.Blind k l (k < 2*l) x F) :
    (∑ x ∈ S, power s.w k l * ∑ τ ∈ d.deck s.N, F τ * d.charge s R X k l τ x) ≤
      ∑ τ ∈ d.deck s.N, F τ := by
  let B := 2^(d.b*exposure k l)
  let A := 2^(d.r*exposure k l+toll*k)
  have he : power s.w k l * d.ceiling D k l * A ≤ B := by
    unfold B power ceiling A
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) ht
  apply le_of_mul_le_mul_right _ (show 0 < B by unfold B; positivity)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _x ∈ S, power s.w k l * ((∑ τ ∈ d.deck s.N, F τ)*A) := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (d.average h hkl (hs hx) (hf x hx))
    _ = (∑ τ ∈ d.deck s.N, F τ) * (power s.w k l * S.card * A) := by
      rw [sum_const,smul_eq_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hc)).trans he)

lemma mean (h : Stock s R X d.r d.b loss toll cap) (hkl : Mixed s k l)
    (ht : d.Pay D toll s k l) (j : ℕ) (hs : S ⊆ d.links k l) (hc : S.card ≤ d.ceiling D k l)
    (hf : ∀ x ∈ S, d.Blind k l (k < 2*l) x F) :
    (∑ τ ∈ d.deck s.N, F τ * d.expand s R X k l τ j S) ≤
      (j+1)*∑ τ ∈ d.deck s.N, F τ := by
  induction j generalizing S F with
  | zero => simp [expand]
  | succ j ih =>
    conv_lhs => simp only [expand,mul_add,mul_one,Finset.mul_sum,sum_add_distrib]
    rw [add_mul,one_mul,add_comm]
    apply Nat.add_le_add_right
    rw [sum_comm]
    apply le_trans _ (Nat.mul_le_mul_left (j+1) (d.one_more h hkl ht hs hc hf))
    rw [Finset.mul_sum]
    refine sum_le_sum fun x hx => ?_
    let G := fun τ => F τ * d.charge s R X k l τ x
    have hg : ∀ y ∈ d.after k l x S, d.Blind k l (k < 2*l) y G := by
      intro y hy τ σ hh
      obtain ⟨hy,ha⟩ := mem_filter.mp hy
      exact congrArg₂ (· * ·) (hf y hy _ _ hh) (d.not_seen hkl.2.1 s R X ha τ σ hh)
    have hh := ih ((filter_subset _ _).trans hs) ((card_filter_le _ _).trans hc) hg
    calc
      _ = power s.w k l * ∑ τ ∈ d.deck s.N,
          G τ * d.expand s R X k l τ j (d.after k l x S) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by unfold G; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hh).trans (le_of_eq (by unfold G; ring))

def base (s : State) (R : Row p) (X : Book) (k l : ℕ) (τ : Deal) (x : Link) :=
  d.charge s R X k l τ x *
    d.expand s R X k l τ s.g (d.after k l x (fibre R k l (d.links k l) x))

lemma base_sum (h : Stock s R X d.r d.b loss toll cap) (hkl : Mixed s k l)
    (ht : d.Pay D toll s k l) (hu : d.Uniform D k l R) (ha : d.c.Active k l)
    (x : Link) (hx : x ∈ d.links k l) :
    (∑ τ ∈ d.deck s.N, d.base s R X k l τ x) * 2^(d.b*(k+l)) ≤
      (s.g+1)*((d.deck s.N).card*2^(d.r*(k+l)+toll*k)) := by
  let S := d.after k l x (fibre R k l (d.links k l) x)
  have hs : S ⊆ d.links k l := (filter_subset _ _).trans (filter_subset _ _)
  have hc : S.card ≤ d.ceiling D k l := (card_filter_le _ _).trans (hu ha _ hx)
  have hf : ∀ y ∈ S, d.Blind k l (k < 2*l) y (fun τ => d.charge s R X k l τ x) :=
    fun _ hy => d.not_seen hkl.2.1 s R X (mem_filter.mp hy).2
  apply le_trans (Nat.mul_le_mul_right _ (d.mean h hkl ht s.g hs hc hf))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (d.base_price h hkl hx)

end Level

end Erdos749.Cascade
