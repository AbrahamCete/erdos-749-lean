import Erdos749.ShearRow
import Mathlib.Algebra.Field.ZMod

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! The two high-digit constraints cut a random row by a factor
of the squared modulus. The proof is an injection by two translations. -/

variable {i a b c : ℕ}

lemma offset_eq {s t : Fin i} {r r' : Row i} {u v u' v' : ZMod (modulus i)}
    (hr : r ∈ fails i a b c) (hr' : r' ∈ fails i a b c)
    (he : offset r s t u v = offset r' s t u' v')
    (hm : (minor a b c s.val t.val : ZMod (modulus i)) ≠ 0) :
    r = r' ∧ u = u' ∧ v = v' := by
  obtain ⟨hb,hc⟩ := (mem_filter.mp hr).2
  obtain ⟨hb',hc'⟩ := (mem_filter.mp hr').2
  have hx (p) : Y r p + u*x s.val p + v*x t.val p =
      Y r' p + u'*x s.val p + v'*x t.val p := by
    rw [← shift_Y,← shift_Y,he]
  have hy (p) (hp : Y r a = Y r p) (hp' : Y r' a = Y r' p) :
      (u-u')*(gap p a s.val : ZMod (modulus i)) +
        (v-v')*(gap p a t.val : ZMod (modulus i)) = 0 := by
    have hh := hx p
    rw [← hp, ← hp'] at hh
    unfold gap
    push_cast
    linear_combination hh - hx a
  unfold minor at hm
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,mul_comm (gap c a s.val : ZMod (modulus i))] at hm
  obtain ⟨hu,hv⟩ := two_by_two (K := ZMod (modulus i)) hm (hy b hb hb') (hy c hc hc')
  obtain rfl := sub_eq_zero.mp hu
  obtain rfl := sub_eq_zero.mp hv
  refine ⟨?_,rfl,rfl⟩
  ext j
  simpa only [offset, add_left_inj] using congrFun he j

theorem row_saving {s t : ℕ} (hs : s < i) (ht : t < i)
    (hm : (minor a b c s t : ZMod (modulus i)) ≠ 0) :
    (fails i a b c).card * radix i ^ 2 ≤ Fintype.card (Row i) := by
  let S := ↥(fails i a b c) × ZMod (modulus i) × ZMod (modulus i)
  let f : S → Row i := fun z => offset z.1.val ⟨s,hs⟩ ⟨t,ht⟩ z.2.1 z.2.2
  have hi : Function.Injective f := by
    rintro ⟨⟨r,hr⟩,u,v⟩ ⟨⟨r',hr'⟩,u',v'⟩ h
    obtain ⟨rfl,rfl,rfl⟩ := offset_eq (s := ⟨s,hs⟩) (t := ⟨t,ht⟩)
      (u := u) (v := v) (u' := u') (v' := v') hr hr' h hm
    rfl
  have he := Fintype.card_le_of_injective f hi
  simp only [S,Fintype.card_prod,Fintype.card_coe,ZMod.card,← sq] at he
  apply le_trans _ he
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := (modulus_spec i).2.1; omega) _)

abbrev Draw (N : ℕ) := (i : Fin N) → Row i.val

def extend {N : ℕ} (w : Draw N) : Table := fun i =>
  if hi : i < N then w ⟨i,hi⟩ else 0

def upper (w : Table) (k l a b c : ℕ) :=
  ∀ i ∈ Ico l k, w i ∈ fails i a b c

def rowEvent (k l a b c i : ℕ) : Finset (Row i) :=
  if i ∈ Ico l k then fails i a b c else univ

def event (N k l a b c : ℕ) : Finset (Draw N) :=
  Fintype.piFinset fun i : Fin N => rowEvent k l a b c i.val

lemma event_iff {N k l : ℕ} {w : Draw N} (h : k ≤ N) :
    w ∈ event N k l a b c ↔ upper (extend w) k l a b c := by
  rw [event,Fintype.mem_piFinset]
  constructor
  · intro hw i hi
    have ht : i < N := (mem_Ico.mp hi).2.trans_le h
    simpa [extend,ht,rowEvent,hi] using hw ⟨i,ht⟩
  · intro hu i
    by_cases hi : i.val ∈ Ico l k
    · simpa [rowEvent,hi,extend,i.isLt] using hu i.val hi
    · simp [rowEvent,hi]

lemma event_card (N k l a b c : ℕ) :
    (event N k l a b c).card = ∏ i ∈ range N, (rowEvent k l a b c i).card := by
  rw [event,Fintype.card_piFinset]
  exact Fin.prod_univ_eq_prod_range (fun i => (rowEvent k l a b c i).card) N

lemma draw_card (N : ℕ) :
    Fintype.card (Draw N) = ∏ i ∈ range N, Fintype.card (Row i) := by
  rw [Fintype.card_pi]
  exact Fin.prod_univ_eq_prod_range (fun i => Fintype.card (Row i)) N

end Erdos749.Shear
