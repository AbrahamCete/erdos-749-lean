import Erdos749.BasaltOpen

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

def Free (F : Finset ℕ) (n w d r : ℕ) :=
  ∀ (p : ℕ → ℕ) (Y : Finset ℕ), Stencil F p Y → Y.card ≤ 2^(w*r) →
    2^(n-r+d) < (F.image p).card

lemma Open.free (h : Open F w (b+d) r) (hs : 2^n ≤ 2^b*F.card) (hr : r ≤ n) :
    Free F n w d r := by
  intro p Y hp hy
  apply Nat.lt_of_mul_lt_mul_left (a := 2^r)
  refine lt_of_le_of_lt ?_ (h p Y hp hy)
  rw [← pow_add,show r+(n-r+d) = d+n by omega,pow_add,add_comm b,pow_add _ d b,mul_assoc]
  exact Nat.mul_le_mul_left _ hs

def span (w C : ℕ) := (w+1)^(Nat.log 2 C)

lemma scale (hi : i ≤ Nat.log 2 C) (h : span w C * (b+2) ≤ n+1) :
    stride w b i ≤ n := by
  have hh : (w+1)^i * (b+2) ≤ n+1 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hi)).trans h
  unfold stride;omega

theorem several (hc : height F ≤ C) (hs : 2^n ≤ 2^b*F.card)
    (hw : 2 ≤ w) (h : span w C * (b+d+2) ≤ n+1) :
    ∃ i ≤ Nat.log 2 C, let r := stride w (b+d) i
      r ≤ n ∧ Free F n w d r := by
  have hf : F.Nonempty := card_pos.mp (Nat.pos_of_dvd_of_pos (dvd_mul_left ..)
    (lt_of_lt_of_le (by positivity) hs))
  obtain ⟨i,hi,ho⟩ := reveal hf hc hw (b+d)
  exact ⟨i,hi,scale hi h,ho.free hs (scale hi h)⟩

def Cheap (F : Finset ℕ) (n w d : ℕ) :=
  ∀ r ≤ n, ∃ p Y, Stencil F p Y ∧ Y.card ≤ 2^(w*r) ∧ (F.image p).card ≤ 2^(n-r+d)

theorem power (hc : height F ≤ C) (hs : 2^n ≤ 2^b*F.card)
    (hw : 2 ≤ w) (h : Cheap F n w d) :
    n+1 < span w C * (b+d+2) := by
  by_contra! h'
  obtain ⟨i,hi,hr,ho⟩ := several hc hs hw h'
  obtain ⟨p,Y,hp,hy,hl⟩ := h _ hr
  exact hl.not_gt (ho p Y hp hy)

lemma direction {p₀ : ℕ → ℕ} (h : Palette F p₀ U) :
    Stencil F p₀ ((U ×ˢ U).image (fun z => z.1 - z.2)) := by
  intro x hx y hy hxy he
  obtain ⟨ha,hb⟩ := h x hx
  obtain ⟨hc,hd⟩ := h y hy
  exact mem_image.mpr ⟨(y-p₀ y,x-p₀ x),mem_product.mpr ⟨hd,hb⟩,by dsimp;omega⟩

end Erdos749.Basalt
