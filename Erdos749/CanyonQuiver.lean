import Erdos749.CanyonLayer

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

variable {C J : ℕ}

lemma quiver (hw : Window C d d)
    {Y : Finset (ZMod (16^d))} {y : Bool → Finset (ZMod (16^d))}
    (h : Beacon.Mark (fun _ : Unit => Y) (fun b _ => y b) (16^d) C J)
    (hs : Y.card ≤ C*4^d) (n : ℕ) : Nonempty (Stock ((16^d)^n) C J d n) := by
  induction n with
  | zero => rw [pow_zero];exact ⟨first C J d⟩
  | succ n ih =>
    rw [pow_succ]
    exact ⟨ih.some.push hw h le_rfl hs⟩

lemma stockpile {b B : ℝ} (h : Beacon.Source C J b B)
    (hw : Window C d d) (hd : 100000000 ≤ 2*d) (n : ℕ) :
    Nonempty (Stock ((16^d)^n) C J d n) := by
  have he : 4^(2*d) = 16^d := by rw [pow_mul];rfl
  have hm : Sized (2*d) (∅ : Finset (Finset (Word (2*d)))) ∅ :=
    ⟨by simp,by simp,by simp,by simp⟩
  obtain ⟨Ω,i,j,f,g,hf,-⟩ := h.supply (2*d) _ hd le_rfl
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) _ hm
  obtain ⟨w⟩ := j
  have hh : Beacon.Mark (fun _ : Unit => f w) (fun b _ => g b w) (4^(2*d)) C J :=
    ⟨fun _ _ => hf.cover w w,fun _ _ => hf.cap w w,fun _ _ => hf.inside ..,
      fun _ _ => hf.mass ..,fun _ _ => hf.opposite w w⟩
  have hs : (f w).card ≤ C*4^d := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    apply (Trident.size (hf.cover w w) (hf.cap w w)).2.trans
    rw [mul_pow,← pow_mul,mul_comm d]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have hc : ∃ (Y : Finset (Word (2*d))) (y : Bool → Finset (Word (2*d))),
      Beacon.Mark (fun _ : Unit => Y) (fun b _ => y b) (4^(2*d)) C J ∧ Y.card ≤ C*4^d :=
    ⟨f w,fun b => g b w,hh,hs⟩
  unfold Word at hc
  rw [he] at hc
  obtain ⟨Y,y,h₁,h₂⟩ := hc
  exact quiver hw h₁ h₂ n

end Erdos749.Canyon
