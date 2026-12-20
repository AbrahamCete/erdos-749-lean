import Erdos749.CascadePins

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

open Function (update update_of_ne)

/-! Conditional charge bounds. For remote links only the upper shift
has to be fresh; a whole previously exposed lower label is harmless. -/

namespace Level
variable (d : Level) {p k l loss toll cap : ℕ} {R : Row p}
    {X : Book} {s : State} {x y : Link}

def Blind (k l : ℕ) (close : Prop) (x : Link) (F : Deal → ℕ) :=
  ∀ τ σ, (∀ a, a ≠ d.up k x → (close → a ≠ d.down l x) → τ a = σ a) → F τ = F σ

lemma not_seen (hl : l < k) (s : State) (R : Row p) (X : Book) (h : d.Apart k l x y) :
    d.Blind k l (k < 2*l) y (fun τ => d.charge s R X k l τ x) := by
  intro τ σ hh
  apply d.same_charge
  · exact hh _ (fun he => h.1 (congrArg Prod.snd he))
      (fun _ he => hl.ne' (congrArg Prod.fst he))
  · exact hh _ (fun he => hl.ne (congrArg Prod.fst he))
      (fun hc he => h.2 hc (congrArg Prod.snd he))

lemma average_both (h : Stock s R X d.r d.b loss toll cap) (hkl : Mixed s k l)
    (hx : x ∈ d.links k l) {F : Deal → ℕ} {close : Prop} (hc : close)
    (hf : d.Blind k l close x F) :
    (∑ τ ∈ d.deck s.N, F τ * d.charge s R X k l τ x) * 2^(d.b*(k+l)) ≤
      (∑ τ ∈ d.deck s.N, F τ)*2^(d.r*(k+l)+toll*k) := by
  have ha : d.up k x ∈ d.keys s.N := d.mem_keys hkl.left.2 (mem_product.mp (d.labels hx)).1
  have hb : d.down l x ∈ d.keys s.N := d.mem_keys hkl.right.2 (mem_product.mp (d.labels hx)).2
  have hm : 2^(d.b*(k+l)) = (d.slots (d.up k x)).card*(d.slots (d.down l x)).card := by
    rw [slots,slots,box_card,box_card,mul_add,pow_add,pow_mul,pow_mul]
    rfl
  rw [hm,d.resample_pair ha hb,Finset.sum_mul]
  apply sum_le_sum
  intro τ _
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (F τ) (d.both h hkl τ x))
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  have he : F (d.replace k l τ x a) = F τ := by
    apply hf
    intro i hi hj
    rw [replace,update_of_ne (hj hc),update_of_ne hi]
  exact congrArg (· * d.charge s R X k l (d.replace k l τ x a) x) he

lemma average (h : Stock s R X d.r d.b loss toll cap) (hkl : Mixed s k l)
    (hx : x ∈ d.links k l) {F : Deal → ℕ} (hf : d.Blind k l (k < 2*l) x F) :
    (∑ τ ∈ d.deck s.N, F τ * d.charge s R X k l τ x) * 2^(d.b*exposure k l) ≤
      (∑ τ ∈ d.deck s.N, F τ)*2^(d.r*exposure k l+toll*k) := by
  by_cases hc : k < 2*l
  · simpa only [exposure,hc,↓reduceIte] using d.average_both h hkl hx hc hf
  have ha : d.up k x ∈ d.keys s.N := d.mem_keys hkl.left.2 (mem_product.mp (d.labels hx)).1
  have hm : 2^(d.b*exposure k l) = (d.slots (d.up k x)).card := by
    simp only [exposure,hc,↓reduceIte,slots,box_card,pow_mul]
    rfl
  rw [hm,d.resample ha,Finset.sum_mul]
  simp only [exposure,hc,↓reduceIte]
  apply sum_le_sum
  intro τ _
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (F τ) (d.once h hkl τ x))
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  have he : F (update τ (d.up k x) u) = F τ :=
    hf _ _ (fun _ hi _ => update_of_ne hi _ _)
  rw [he]

lemma base_price (h : Stock s R X d.r d.b loss toll cap) (hkl : Mixed s k l)
    (hx : x ∈ d.links k l) :
    (∑ τ ∈ d.deck s.N, d.charge s R X k l τ x) * 2^(d.b*(k+l)) ≤
      (d.deck s.N).card*2^(d.r*(k+l)+toll*k) := by
  simpa using d.average_both h hkl hx trivial (F := fun _ => 1) (fun _ _ _ => rfl)

end Level

end Erdos749.Cascade
