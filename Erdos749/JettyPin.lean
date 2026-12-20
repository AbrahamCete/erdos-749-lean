import Erdos749.JettyRecognize

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

def narrowed (R : Shell l j) (n t : ℕ) (w : Word (lane n).width) :=
  univ.biUnion fun e => fixAt R (lane n).b (trim l (lane n).b)
    (bot (lane l).a ((lane n).low w)) (trial l n t e)
    (bot (l-(lane n).b) ((lane n).high w))

lemma narrow_size (h : Near l n) (hr : Licensed R L) (t : ℕ)
    (w : Word (lane n).width) : (narrowed R n t w).card ≤ 8*L := by
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _e : Fin 2, 4*L)
  · apply sum_le_sum
    intro e _
    exact pin_bound (high_mono h.2.le) h.1.le hr.regular (pin_in h.spot)
      (trim_size (high_mono h.2.le) (high_edge n)) _ _ _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

lemma narrow_mem (h : Near l n) {i : Tags j} (hy : (y:Word l) ∈ R.layer (fabric l) i)
    (hv : viable l n t y) :
    (i,(lane l).front y) ∈ narrowed R n t ((lane n).front y) := by
  obtain ⟨e,he⟩ := hv
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_fixAt.mpr ⟨R.ticket _ hy,?_,?_,?_⟩⟩
  · dsimp only
    rw [Lane.low_val,Lane.low_val,bot_cast (low_mono h.2.le)]
  · dsimp only
    rw [(lane l).mid_val h.1.le]
    exact he
  · dsimp only
    rw [(lane l).end_val (high_mono h.2.le) h.1.le,Lane.high_val, bottom h.2.le]

lemma low_match {w : Word (lane n).width} (hy : (lane n).front y = w) :
    (y:Word (lane n).a) = ((((lane n).low w).val:Word n).val : Word (lane n).a) := by
  rw [← hy,Lane.low_val]
  exact (ZMod.natCast_zmod_val _).symm.trans
    (bot_cast ((lane n).left.trans (lane n).right) _).symm

lemma narrow_count (hn : Mature n) (h : Near l n) (hr : Sealed R L)
    {w : Word (lane n).width}
    (hy : ∀ y ∈ Y, y ∈ shell (R.store (fabric l)))
    (hw : ∀ y ∈ Y, (lane n).front y = w) (hv : ∀ y ∈ Y, agrees u V y) :
    Y.card ≤ 544*L*clash n l := by
  rcases Y.eq_empty_or_nonempty with he|⟨y,he⟩
  · simp [he]
  have hl := hr.opened (mem_shell.mp (hy _ he)).2
  have hh : Y.card ≤ (narrowed R n V.val w).card*(68*clash n l) := by
    apply ticket_bound (R := R) hn hl.ready h.2.le _
      _ (fun y hy' => low_match (hw y hy')) hv
    intro x hx
    obtain ⟨ht,hx'⟩ := mem_shell.mp (hy _ hx)
    obtain ⟨i,hi⟩ := (R.store_mem _).mp hx'
    rw [← hw x hx]
    exact ⟨ht.2, i, hi, narrow_mem h hi (viable_step h hn (hv x hx) rfl)⟩
  apply hh.trans
  apply (Nat.mul_le_mul_right _ (narrow_size h hl V.val w)).trans
  exact le_of_eq (by ring)

end Erdos749.Jetty
