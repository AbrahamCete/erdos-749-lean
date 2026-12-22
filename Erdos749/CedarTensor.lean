import Erdos749.CedarRest

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Serial product of two tapes. At every boundary of a complete
right factor, all of its state is packed back into the left tape. -/

variable {U V : Bars} {B S : ℕ} {p q : Rod}

def deck (A B : ℕ → Bars) (q : Rod) (i : ℕ) :=
  if i % q.size = 0 then scale (A (i / q.size)) q
  else B (i % q.size) ++ scale (A (i / q.size + 1)) q

lemma deck_zero (A B : ℕ → Bars) (q : Rod) (k : ℕ) :
    deck A B q (q.size*k) = scale (A k) q := by
  simp [deck,Nat.mul_div_cancel_left _ q.pos]

lemma deck_step {A B : ℕ → Bars} (he : B q.size = []) (k : ℕ) (hu : 0 < u) (hv : u ≤ q.size) :
    deck A B q (q.size*k+u) = B u ++ scale (A (k+1)) q := by
  rcases hv.eq_or_lt with rfl|h
  · rw [← Nat.mul_succ,deck_zero,he,List.nil_append]
  · have hd : (q.size*k+u) / q.size = k := by
      rw [add_comm,Nat.add_mul_div_left _ _ q.pos,Nat.div_eq_of_lt h,zero_add]
    have hm : (q.size*k+u) % q.size = u := by
      rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    simp [deck,hd,hm,hu.ne']

lemma Run.tensor (h : Run L a c t [p]) (g : Run L b d s [q]) :
    Run L (a+b) (max c (d+a)) (t+s) [p.join q] := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := g
  have he : B q.size = [] := by simpa using hB.stop
  refine ⟨deck A B q,?_,?_,fun i => ?_,fun i hi => ?_⟩
  · simpa [hA.start,scale] using deck_zero A B q 0
  · rw [width_single,Rod.join_size,mul_comm,deck_zero]
    have : A p.size = [] := by simpa using hA.stop
    simp [this,scale]
  · unfold deck; split
    · rw [scale_length]; exact (hA.many _).trans (Nat.le_add_right _ _)
    · rw [List.length_append,scale_length,add_comm]
      exact Nat.add_le_add (hA.many _) (hB.many _)
  · rw [width_single,Rod.join_size] at hi
    let k := i / q.size
    let u := i % q.size
    have hk : k < p.size := (Nat.div_lt_iff_lt_mul q.pos).mpr hi
    have hu : u < q.size := Nat.mod_lt _ q.pos
    have hi' : q.size*k+u = i := Nat.div_add_mod _ _
    have hr := ((hB.unwind u (by simpa)).book [] (scale (A (k+1)) q)).pad
      (b:=max c (d+a)) (by simp; have := hA.many (k+1); omega) le_rfl
    simp only [List.nil_append,List.cons_append] at hr
    rw [← hi',add_assoc,deck_step he k (by omega) hu]
    by_cases hz : u = 0
    · rw [hz,hB.start] at hr
      have hl := ((hA.unwind k (by simpa)).scale q).pad (le_max_left c (d+a)) le_rfl
      rw [hz,add_zero,deck_zero]
      exact hl.chain hr
    · rw [deck_step he k (by omega) hu.le]
      exact hr.pad le_rfl (Nat.le_add_left _ _)

end Erdos749.Cedar
