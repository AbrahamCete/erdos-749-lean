import Erdos749.KeelFilter

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}
variable {W : Zone}
open Jetty (fill fill_eq)

open Jetty (low_match scales scale_window)

def narrowed (R : Plate l) (u : Mark n) (t : ℕ) (w : Word (lane n).width) :=
  univ.biUnion fun e => fixAt (stamp R) (lane n).b (trim l (lane n).b u)
    (bot (lane l).a ((lane n).low w)) (trial l (lane n).b t e)
    (bot (l-(lane n).b) ((lane n).high w))

lemma narrow_size (h : Near l n) (hn : Mature n) (hr : Licensed R L) (u : Mark n) (t : ℕ)
    (w : Word (lane n).width) : (narrowed R u t w).card ≤ 8*L := by
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _e : Fin 2, 4*L)
  · apply sum_le_sum
    intro e _
    exact pin_bound (high_mono h.2.le) h.1.le hr.regular (pin_in (future h hn) h.spot u)
      (trim_size hn (high_mono h.2.le) (high_edge n) u) _ _ _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

lemma narrow_mem (h : Near l n) {i : Mark l} (hy : (y:Word l) ∈ launch R i)
    {u : Mark n} (hv : viable l (lane n).b t u y) :
    (i,(lane l).front y) ∈ narrowed R u t ((lane n).front y) := by
  obtain ⟨e,he⟩ := hv
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_fixAt.mpr ⟨ticket hy,?_,?_,?_⟩⟩
  · dsimp only
    rw [Lane.low_val,Lane.low_val,bot_cast (low_mono h.2.le)]
  · dsimp only
    rw [(lane l).mid_val h.1.le]
    exact he
  · dsimp only
    rw [(lane l).end_val (high_mono h.2.le) h.1.le,Lane.high_val, bottom h.2.le]

lemma narrow_count (hn : Mature n) (h : Near l n) (hr : Sealed R L)
    {w : Word (lane n).width}
    (hy : ∀ y ∈ Y, y ∈ shell (store R))
    (hw : ∀ y ∈ Y, (lane n).front y = w) (hv : ∀ y ∈ Y, agrees iₙ V y) :
    Y.card ≤ 544*L*clash n l := by
  rcases Y.eq_empty_or_nonempty with he|⟨y,he⟩
  · simp [he]
  have hl := hr.opened (mem_shell.mp (hy _ he)).2
  have hh : Y.card ≤ (narrowed R iₙ V.val w).card*(68*clash n l) := by
    apply ticket_bound (R := R) hn hl.ready h.2.le _
      _ (fun y hy' => low_match (hw y hy')) hv
    intro x hx
    obtain ⟨ht,hx'⟩ := mem_shell.mp (hy _ hx)
    obtain ⟨i,hi⟩ := store_mem.mp hx'
    rw [← hw x hx]
    exact ⟨ht.2, i, hi, narrow_mem h hi (viable_step h hn (hv x hx) le_rfl rfl)⟩
  apply hh.trans
  apply (Nat.mul_le_mul_right _ (narrow_size h hn hl iₙ V.val w)).trans
  exact le_of_eq (by ring)

lemma scales_mem {S : Finset (Word l)} (h : Near l n) (hy : y ∈ shell S) :
    l ∈ scales n ((lane n).front y) := by
  let b := (lane n).b
  let q := y/4^b
  let i := q/4^(n-b)
  have he : i < 17 := by
    unfold i q
    rw [Nat.div_div_eq_div_mul, ← pow_add,Nat.add_sub_of_le (lane n).right]
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact (mem_shell.mp hy).1.2.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) h.2.le))
  refine mem_biUnion.mpr ⟨i,mem_range.mpr he,?_⟩
  rw [Lane.high_val,Splice.cut,ZMod.val_natCast]
  change l ∈ window ((q%4^(n-b) + 4^(n-b)*(q/4^(n-b)))*4^b)
  rw [Nat.mod_add_div]
  exact scale_window (mem_shell.mp hy).1.1 (mem_shell.mp hy).1.2 h.1.le

end Erdos749.Keel
