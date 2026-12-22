import Erdos749.BasaltLatency

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

lemma Free.weaken (h : Free F n w d r) (hf : F ⊆ G) (he : e ≤ d) :
    Free G n w e r := by
  intro p Y hp hy
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left he _)) ((h p Y (hp.subset hf) hy).trans_le
      (card_le_card (image_mono _ hf)))

lemma separate (hw : 2 ≤ w) (hm : M ≤ a) (hm' : a < 2*M)
    (hb : M ≤ b) (hb' : b < 2*M)
    (he : (w+1)^i*a - 1 = (w+1)^j*b - 1) : a = b := by
  have ha : 0 < (w+1)^i*a := Nat.mul_pos (by positivity) (by omega)
  have hc : 0 < (w+1)^j*b := Nat.mul_pos (by positivity) (by omega)
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hh : (w+1)^i*a < (w+1)^j*b := by
      calc
        _ < (w+1)^i*((w+1)*b) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc,← pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hij)
    omega
  · exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (w+1)^i) (by omega)
  · have hh : (w+1)^j*b < (w+1)^i*a := by
      calc
        _ < (w+1)^j*((w+1)*a) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc,← pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hji)
    omega

def exposed (F : Finset ℕ) (n w d : ℕ) :=
  (range (n+1)).filter (fun r => Free F n w d r)

/-- Each scale in an entire starting window supplies a separate obstruction.
Even maps chosen independently at every cut fail at the same family of cuts. -/
theorem windows (hc : height F ≤ C) (hs : 2^n ≤ 2^b*F.card) (hw : 2 ≤ w)
    (hb : b+d+2 ≤ M) (hm : span w C * (2*M) ≤ n+1) :
    M ≤ (exposed F n w d).card := by
  have he (m : ℕ) (h : m ∈ Ico M (2*M)) :
      ∃ i ≤ Nat.log 2 C, (w+1)^i*m - 1 ∈ exposed F n w d := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    let d' := m-(b+2)
    have h' : b+d'+2=m := by unfold d';omega
    obtain ⟨i,hi,hr,ho⟩ := several (d := d') hc hs hw
      (by rw [h'];exact (Nat.mul_le_mul_left _ hu.le).trans hm)
    unfold stride at hr ho
    rw [h'] at hr ho
    exact ⟨i,hi,mem_filter.mpr ⟨mem_range.mpr (by omega),
      ho.weaken subset_rfl (by unfold d';omega)⟩⟩
  choose! f hf hf' using he
  rw [← show (Ico M (2*M)).card=M by rw [Nat.card_Ico];omega]
  apply card_le_card_of_injOn (fun m => (w+1)^(f m)*m-1) (fun m hm => hf' m hm)
  intro x hx y hy hxy
  exact separate hw (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
    (mem_Ico.mp hy).1 (mem_Ico.mp hy).2 hxy

end Erdos749.Basalt
