import Erdos749.SpliceProbe

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

variable {D : Lane n} {P : Packet D k} {S : Bands D} {α : Tags k}
variable {Ω Γ I : Type} [Fintype Ω] {b₀ u₀ : ℝ} {f : Ω → Finset (Word D.width)}
variable {B : ℝ} {L : ℕ} {W : Finset (Word D.width)}

def peak (D : Lane n) :=
  tensor D.width (univ : Finset (Word D.a)) ({0} : Finset (Word (n-D.b)))

def peakAt (P : Packet D k) (v : Word (n-D.b)) :=
  P.tickets.filter fun z => D.high z.2 = v

lemma peak_size (hd : Scale D k B) : (peak D).card ≤ 2^(D.width-D.a) := by
  rw [peak,tensor_size D.width_def,card_singleton,mul_one,card_univ,word_card,
    show 4 = 2^2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := hd.narrow; omega)

lemma peak_bound (hd : Scale D k B) {A : Finset (Finset (Word D.width))}
    (hr : Regular P A L) (hw : peak D ∈ A) (v : Word (n-D.b)) :
    (peakAt P v).card ≤ 2*L := by
  let f (e : Fin 2) := join D.width (0:Word D.a) (v + (e.val:Word (n-D.b)))
  rw [show 2 = (univ : Finset (Fin 2)).card by simp]
  apply by_bound _ _ _ (fun i => P.query (peak D) (f i))
  · intro z hz
    obtain ⟨ht,hh⟩ := mem_filter.mp hz
    let U := join D.width (-D.low z.2) (0:Word (n-D.b))
    have hu : U ∈ peak D := by
      rw [peak,tensor_mem D.width_def]
      exact ⟨mem_univ _,by rw [top_join D.width_def];simp⟩
    obtain ⟨e,he,h⟩ := add_menu D.width_def z.2 U 0 v
      (by unfold U Lane.low; rw [bot_join D.width_def,add_neg_cancel])
      (by unfold U; rw [top_join D.width_def,add_zero]; exact hh)
    refine ⟨⟨e,he⟩,mem_univ _,mem_filter.mpr ⟨ht,?_⟩⟩
    dsimp only [f]
    rwa [← h,add_sub_cancel_left]
  exact fun _ _ => hr.short hw (peak_size hd) _

end Erdos749.Splice
