import Erdos749.ReefDial

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {x y T : ℕ}

lemma high_decomp [NeZero N] (hn : N = L*M) (x : ZMod N) :
    x.val / L < M ∧ (↑(x.val%L + L*(x.val/L)) : ZMod N) = x := by
  have hp := NeZero.pos N
  rw [hn] at hp
  have hl := Nat.pos_of_dvd_of_pos (dvd_mul_right L M) hp
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr (by rw [mul_comm,← hn];exact x.val_lt),
    by rw [Nat.mod_add_div,ZMod.natCast_zmod_val]⟩

lemma high_cap [NeZero N] (hn : N = L*M) (hs : T < L)
    {A : Finset (ZMod N)} (h : Bound A A B)
    {U : Finset ℕ} (hu : Sits M U) (ha : ∀ x ∈ U, (↑(T+L*x) : ZMod N) ∈ A) :
    Calm M U U B := by
  intro t
  apply le_trans _ (h (↑(T+T+L*t)))
  refine card_le_card_of_injOn (fun z => (↑(T+L*z.1) : ZMod N)) ?_ ?_
  · intro z hz
    obtain ⟨⟨hx,hy⟩,he⟩ := receipts_mem.mp hz
    apply mem_meet.mpr
    have H := (he.mul_left' L).add_left (T+T)
    rw [← hn,mul_add,show T+T+(L*z.1+L*z.2)= (T+L*z.1)+(T+L*z.2) by ring] at H
    rw [← (ZMod.natCast_eq_natCast_iff ..).mpr H,Nat.cast_add,add_sub_cancel_left]
    exact ⟨ha _ hx,ha _ hy⟩
  · intro z hz w hw hzw
    obtain ⟨⟨hx,hy⟩,he⟩ := receipts_mem.mp hz
    obtain ⟨⟨hx',hy'⟩,hf⟩ := receipts_mem.mp hw
    have H := Nat.ModEq.add_left_cancel' T ((ZMod.natCast_eq_natCast_iff ..).mp hzw)
    rw [hn] at H
    have H' := Nat.ModEq.mul_left_cancel' (by omega : L ≠ 0) H
    exact Prod.ext (H'.eq_of_lt_of_lt (hu _ hx) (hu _ hx'))
      ((H'.add_left_cancel (he.trans hf.symm)).eq_of_lt_of_lt (hu _ hy) (hu _ hy'))

lemma high_size (hL : 0 < L) (hN : N = L*M)
    (h1 : N ≤ x^2 * B) (h2 : y^2 ≤ L * B) (h3 : x ≤ y*T) :
    M ≤ T^2 * B^2 := by
  have h := h1.trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_left h3 2))
  rw [hN,mul_pow] at h
  apply Nat.le_of_mul_le_mul_left _ hL
  exact (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))).trans_eq (by ring)

/-- Extract one high alphabet from any sufficiently dense tower. -/
theorem harvest [NeZero N] [NeZero L] (hN : N = L*M)
    {A : Finset (ZMod N)} {Y : Finset (ZMod L)}
    (hp : ∀ x ∈ A, sectionAt L x ∈ Y)
    (h : Bound A A B) (h1 : N ≤ A.card^2*B) (h2 : Y.card^2 ≤ L*B) :
    ∃ T < L, ∃ U, Sits M U ∧ (∀ x ∈ U, (↑(T+L*x) : ZMod N) ∈ A) ∧
      Calm M U U B ∧ Rich M U (B^2) := by
  let f := sectionAt (R := N) L
  let V (t : ZMod L) := A.filter fun x => f x = t
  have hn : A.Nonempty := card_pos.mp (by
    by_contra! h
    have := NeZero.pos N
    rw [Nat.eq_zero_of_le_zero h] at h1; simp at h1; omega)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨t,_,ht⟩ := exists_max_image Y (fun t => (V t).card) ⟨_,hp a ha⟩
  let U := (V t).image fun x => x.val/L
  have hu : Sits M U := by
    intro x hx; obtain ⟨z,-,rfl⟩ := mem_image.mp hx
    exact (high_decomp hN z).1
  have eq (z : ZMod N) (hz : z ∈ V t) :
      (↑(t.val + L*(z.val/L)) : ZMod N) = z := by
    rw [← (mem_filter.mp hz).2]
    simpa only [f,sectionAt,ZMod.val_natCast] using (high_decomp hN z).2
  have hu' (x) (hx : x ∈ U) : (↑(t.val+L*x) : ZMod N) ∈ A := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [eq z hz]; exact (mem_filter.mp hz).1
  refine ⟨_,t.val_lt,U,hu,hu',high_cap hN t.val_lt h hu hu',
    high_size (NeZero.pos L) hN h1 h2 ?_⟩
  have hc : U.card = (V t).card := card_image_of_injOn (by
    intro x hx y hy he
    change x.val/L = y.val/L at he
    calc
      x = (↑(t.val + L*(x.val/L)) : ZMod N) := (eq x hx).symm
      _ = y := by rw [he,eq y hy])
  have he : A.card = ∑ t ∈ Y, (V t).card := card_eq_sum_card_fiberwise hp
  rw [he,hc]
  exact (sum_le_sum ht).trans_eq (by rw [sum_const,smul_eq_mul])

end Erdos749.Reef
