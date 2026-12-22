import Erdos749.SoundGroup

/-! Fragment estimates add over a history. Their individual bounds are
used for the mean only, not for the maximum size of a common row. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

variable {p M S h t c m C g b : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    {K I : Type} [Fintype K] {T : K → Finset ℕ}

lemma small_square (hb : Trellis.Bound B B c) : #B * #B ≤ p * c := by
  rw [← card_product]
  conv_rhs => rw [← ZMod.card p,← card_univ]
  refine Trellis.count_rows (B ×ˢ B) (fun z => z.1+z.2) univ
    (fun _ _ => mem_univ _) ?_
  intro z _
  apply le_trans _ (hb z)
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨h,hz⟩ := Trellis.mem_cell.mp h
    change x+y=z at hz
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact Trellis.mem_meet.mpr ⟨hx,by simpa [← hz] using hy⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' hx
    have hu : x+y=z := (Trellis.mem_cell.mp h).2
    have hv : x'+y'=z := (Trellis.mem_cell.mp h').2
    exact Prod.ext hx (add_left_cancel ((congrArg (· + y) hx.symm).trans (hu.trans hv.symm)))

/-- The factor on the left allows absorption of exponentially small
means without any rounding of per-word probabilities. -/
theorem tariff_le (hb : Trellis.Bound B B c) (hg : 0 < g)
    (ht : (∑ x, #(T x)) * g ≤ b * #B) :
    tariff B T ≤ (b:ℝ) * c / g := by
  have hp := (Fact.out : p.Prime).pos
  rw [tariff,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (∑ x, #(T x)) * #B * g ≤ b * c * p := calc
    _ = (∑ x, #(T x)) * g * #B := by ring
    _ ≤ b * #B * #B := Nat.mul_le_mul_right _ ht
    _ = b * (#B * #B) := mul_assoc ..
    _ ≤ b * (p*c) := Nat.mul_le_mul_left b (small_square hb)
    _ = _ := by ring
  exact_mod_cast he

structure History (B : Finset (ZMod p)) (M S h t m C : ℕ) (T : K → Finset ℕ)
    (V : Finset I) (w : I → ℕ) (l : K → ℕ) (a : K → ZMod h)
    (U : K → Finset ℕ) (Y : I → K → Finset ℕ) : Prop where
  cover : ∀ x, T x ⊆ V.biUnion fun i => Y i x
  piece : ∀ i ∈ V, ∀ x, Fragment B M S h t (w i) (l x) m C (a x) (U x) (Y i x)

variable {V : Finset I} {w : I → ℕ} {l : K → ℕ} {a : K → ZMod h}
    {U : K → Finset ℕ} {Y : I → K → Finset ℕ} {r : ℕ}

def retained (Y : I → K → Finset ℕ) (i : I) := univ.filter fun x => (Y i x).Nonempty

lemma History.count (H : History B M S h t m C T V w l a U Y)
    (hS : 0 < S) (hh : 0 < h) (hm : m ≤ h) (hc : Nat.Coprime (M*S) h)
    (hn : ((M*(S*h):ℕ) : ZMod p) ≠ 0) (hb : Flat B (M*(S*h)) (S*h))
    (hr : ∀ x, #(U x) ≤ r) :
    (∑ x, #(T x)) * (S*m) ≤
      (∑ i ∈ V, #(retained Y i) * w i) * (340 * r * #B) := by
  rw [sum_mul]
  calc
    _ ≤ ∑ x, ∑ i ∈ V, #(Y i x) * (S*m) := by
      apply sum_le_sum
      intro x _
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (H.cover x)).trans card_biUnion_le)
    _ = ∑ i ∈ V, ∑ x, #(Y i x) * (S*m) := sum_comm
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hu : (∑ x, #(Y i x) * (S*m)) =
          ∑ x ∈ retained Y i, #(Y i x) * (S*m) := by
        apply Eq.symm
        exact sum_filter_of_ne fun x _ h =>
          card_pos.mp (Nat.pos_of_ne_zero (by intro he; simp [he] at h))
      rw [hu]
      conv_rhs => rw [mul_assoc,← Nat.nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x _
      rw [← mul_assoc]
      have h := (H.piece i hi x).pruned hS hh hm hc hn hb
      calc
        _ ≤ 340 * w i * #(U x) * #B := h
        _ ≤ 340 * w i * r * #B := by gcongr; exact hr x
        _ = _ := by ring

end Erdos749.Sound
