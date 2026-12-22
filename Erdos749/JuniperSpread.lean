import Erdos749.JuniperSun

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Ratio growth for an arbitrary set, with a fixed positive
operation at each step. No hypotheses about multiplicative structure. -/

variable [Fact p.Prime] {A : Finset (ZMod p)} {r : ZMod p}

def fit (A : Finset (ZMod p)) (r : ZMod p) :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ a-b = r*(c-d)

lemma strict (h : ¬ fit A r) : (shade A r).card = A.card^2 := by
  unfold shade
  rw [card_image_of_injOn,card_product,pow_two]
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  simp only [ray] at he
  by_cases hv' : v = y
  · subst v
    exact Prod.ext (add_right_cancel he) rfl
  · exact False.elim (h ⟨_,hx,_,hu,_,hv,_,hy,hv',by linear_combination he⟩)

lemma reach (ha : 2 ≤ A.card) (h : ∀ r : ZMod p, fit A r → fit A (r+1)) :
    ∀ r : ZMod p, fit A r := by
  have hh (n : ℕ) : fit A n := by
    induction n with
    | zero =>
      obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp ha
      exact ⟨_,hx,_,hx,_,hx,_,hy,he,by simp⟩
    | succ n ih => rw [Nat.cast_succ]; exact h _ ih
  intro r
  exact (ZMod.natCast_zmod_val r) ▸ hh r.val

def box (A : Finset (ZMod p)) := pair (pair (A*A))

lemma spread {e : ZMod p} (h : fit A r) (he : e = 0 ∨ e = 1) :
    (shade A (r+e)).card ≤ (box A - box A).card := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hn,hf⟩ := h
  apply card_le_card_of_injOn ((c-d)*·) _ (fun _ _ _ _ hh => mul_left_cancel₀ (sub_ne_zero.mpr hn) hh)
  intro z hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hu := add_mem_add (mul_mem_mul hc hx) (mul_mem_mul ha hy)
  have hv := add_mem_add (mul_mem_mul hd hx) (mul_mem_mul hb hy)
  have hk := mul_mem_mul hx hx
  simp only [ray]
  rcases he with rfl|rfl
  · have hs := add_mem_add hk hk
    exact mem_sub.mpr ⟨_,add_mem_add hu hs,_,add_mem_add hv hs,by linear_combination y*hf⟩
  · exact mem_sub.mpr ⟨_,add_mem_add hu (add_mem_add (mul_mem_mul hc hy) hk),
      _,add_mem_add hv (add_mem_add (mul_mem_mul hd hy) hk),by linear_combination y*hf⟩

lemma enlarge (ha : 2 ≤ A.card) (hc : A.card^2 ≤ 16*p) :
    A.card^2 ≤ 17*(box A - box A).card := by
  by_cases h : ∀ r : ZMod p, fit A r → fit A (r+1)
  · obtain ⟨r,hr⟩ := view A (card_pos.mp (by omega))
    have hh := hr r (by simp)
    rw [ZMod.card] at hh
    have hu := spread (reach ha h r) (e:=0) (Or.inl rfl)
    rw [add_zero] at hu
    apply Nat.le_of_mul_le_mul_left _ (Fact.out (p:=p.Prime)).pos
    exact hh.trans ((Nat.mul_le_mul hu (show p+A.card^2 ≤ 17*p by omega)).trans_eq (by ring))
  · push Not at h
    obtain ⟨r,hr,hn⟩ := h
    have hh := spread hr (e:=1) (Or.inr rfl)
    rw [strict hn] at hh
    omega

lemma many (ha : 2 ≤ A.card) : A.card ≤ (box A).card := by
  obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp ha
  have hu : ∃ t ∈ A, t ≠ 0 := by
    by_cases h : x=0
    · exact ⟨_,hy,he.symm.trans_eq h⟩
    exact ⟨_,hx,h⟩
  obtain ⟨t,ht,hn⟩ := hu
  have hh : A.card ≤ (A*A).card :=
    card_le_card_of_injOn (t*·) (fun _ hz => mul_mem_mul ht hz)
      (fun _ _ _ _ hw => mul_left_cancel₀ hn hw)
  have hw : (A*A).Nonempty := card_pos.mp (by omega)
  exact (hh.trans (card_le_card_add_right hw)).trans
    (card_le_card_add_right (add_nonempty.mpr ⟨hw,hw⟩))

lemma boost (ha : 2 ≤ A.card) (hc : A.card^2 ≤ 16*p) :
    A.card^2*A.card ≤ 17*(sun A).card^2 := by
  apply (Nat.mul_le_mul (enlarge ha hc) (many ha)).trans
  rw [mul_assoc,pow_two]
  exact Nat.mul_le_mul_left 17 (ruzsa_triangle_inequality_sub_add_add (box A) (box A) (box A))

end Erdos749.Juniper
