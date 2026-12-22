import Erdos749.BasaltCascade

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

/-- At scale r, every colouring whose monochromatic differences lie in
such a small alphabet must spend strictly more than its label budget. -/
def Open (F : Finset ℕ) (w b r : ℕ) :=
  ∀ (p : ℕ → ℕ) (Y : Finset ℕ), Stencil F p Y → Y.card ≤ 2^(w*r) →
    2^b * F.card < 2^r * (F.image p).card

theorem crossing {r : ℕ → ℕ} (hf : F.Nonempty) (hb : b+1 ≤ r 0)
    (hs : ∀ i, r i + w*r i + 2 ≤ r (i+1)) (hh : height F < 2^(k+1)) :
    ∃ i ≤ k, Open F w b (r i) := by
  by_contra! h
  have hn : ∀ i, ∃ p Y, i ≤ k → Stencil F p Y ∧ Y.card ≤ 2^(w*r i) ∧
      2^(r i) * (F.image p).card ≤ 2^b*F.card := by
    intro i
    by_cases hi : i ≤ k
    · have h' := h _ hi
      unfold Open at h'
      push Not at h'
      obtain ⟨p,Y,hp,hc,hl⟩ := h'
      exact ⟨p,Y,fun _ => ⟨hp,hc,hl⟩⟩
    · exact ⟨id,∅,by simp [hi]⟩
  choose p Y hp using hn
  let T (i : ℕ) := 2^(r i-(b+1))
  have hr (i : ℕ) : b+1 ≤ r i := by
    induction i with
    | zero => exact hb
    | succ i ih => have := hs i;omega
  apply hh.not_ge
  refine stop (p := p) (Y := Y) (T := T) hf (by unfold T;exact Nat.one_le_two_pow)
    (fun i hi => (hp i (by omega)).1) ?_ ?_
  · intro i hi
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^b by positivity)
    have he : 2^b*T i*2=2^(r i) := by
      unfold T
      rw [← pow_add,← pow_succ]
      congr 1; have := hr i;omega
    rw [← mul_assoc,← mul_assoc,he]
    exact (hp i (by omega)).2.2
  · intro i hi
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp i (by omega)).2.1)) ?_
    unfold T
    rw [show 4=2^2 by rfl,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := hs i
    have := hr i
    omega

def stride (w b i : ℕ) := (w+1)^i * (b+2) - 1

lemma stride_start (w b : ℕ) : stride w b 0 = b+1 := by simp [stride]

lemma stride_step (hw : 2 ≤ w) (b i : ℕ) :
    stride w b i + w*stride w b i + 2 ≤ stride w b (i+1) := by
  unfold stride
  rw [pow_succ', mul_assoc]
  have h : 0 < (w+1)^i*(b+2) := by positivity
  rw [Nat.mul_sub, mul_one]
  rw [Nat.succ_mul]
  have := Nat.mul_le_mul_left w h
  omega

/-- Only h+1 tests, predetermined by the cap and the loss b, are
needed to separate *every* map at one and the same scale. -/
theorem reveal (hf : F.Nonempty) (hc : height F ≤ C) (hw : 2 ≤ w) (b : ℕ) :
    ∃ i ≤ Nat.log 2 C, Open F w b (stride w b i) :=
  crossing hf (stride_start ..).ge (stride_step hw b)
    (hc.trans_lt (Nat.lt_pow_succ_log_self (by decide) _))

end Erdos749.Basalt
