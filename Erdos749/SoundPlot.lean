import Erdos749.SoundCover

/-! A contact sees a rounded interval of width comparable to the gap's
smaller digit, plus an exact congruence. All heights are charged together. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}

abbrev Chart (I : Type) := I → I → ℕ

def figure (u r t : ℕ) (Z O : Chart I) (V : Finset ℕ) (x y : Letter I) : Prop :=
  x.1 = u ∧ y.1 ∈ V ∧
  O x.2.1 y.2.1 + 8*2^y.1 ≤ x.2.2 + r ∧
  x.2.2 + r < O x.2.1 y.2.1 + 66*2^y.1 ∧
  (x.2.2 + y.2.2 + t ≡ Z x.2.1 y.2.1 [MOD 2^y.1])

def plot (L : Finset I) (u r t : ℕ) (Z O : Chart I) (V : Finset ℕ) :=
  (stockade L u ×ˢ stockade L u).filter fun z => figure u r t Z O V z.1 z.2

def bar {X : Type} (A : Arrows X) := A.filter fun z => z.1 ≠ z.2
def band (L : Finset I) (w u : ℕ) := (stockade L u).filter fun x => w ≤ x.1

variable {L : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}

@[simp] lemma mem_plot : (x,y) ∈ plot L u r t Z O V ↔
    x ∈ stockade L u ∧ y ∈ stockade L u ∧ figure u r t Z O V x y := by
  simp [plot,and_assoc]

lemma plot_ends {x y : Letter I} (hx : (x,y) ∈ plot L u r t Z O V) :
    x.1=u ∧ x.2.1∈L ∧ x.2.2<2^u ∧ y.1 ∈ V ∧ y.1 ≤ u ∧ y.2.1 ∈ L ∧ y.2.2 < 2^y.1 := by
  obtain ⟨hl,hr,he⟩ := mem_plot.mp hx
  obtain ⟨_,h₁,h₂⟩ := mem_stockade.mp hl
  obtain ⟨h₃,h₄,h₅⟩ := mem_stockade.mp hr
  exact ⟨he.1,h₁,by rwa [← he.1],he.2.1,h₃,h₄,h₅⟩

lemma band_in {M : Finset I} (hu : u ≤ h) (hl : L ⊆ M) (a w : ℕ) :
    band L w u ⊆ (toss M a h).pool := by
  rintro ⟨v,i,x⟩ hx
  obtain ⟨hv,hi,hx⟩ := mem_stockade.mp (mem_filter.mp hx).1
  exact mem_stockade.mpr ⟨hv.trans hu,hl hi,hx⟩

lemma one_way {v w : ℕ} (h : 8*2^v < 66*2^w) (hm : v%4=w%4) : v ≤ w := by
  by_contra! hn
  have he : w+4 ≤ v := by omega
  have hh := Nat.pow_le_pow_right (n:=2) (by decide) he
  rw [pow_add] at hh
  omega

lemma at_tail {X : Type} {A : Arrows X} {x : X} {z : X × X} :
    z ∈ tails A x ↔ z ∈ A ∧ z.1=x := mem_filter

lemma at_head {X : Type} {A : Arrows X} {x : X} {z : X × X} :
    z ∈ heads A x ↔ z ∈ A ∧ z.2=x := mem_filter

lemma plot_out (x : Letter I) :
    #(tails (plot L u r t Z O V) x) ≤ #L*4 := by
  rw [← card_range 4,← card_product]
  refine card_le_card_of_injOn (fun z => (z.2.2.1,z.2.1%4)) ?_ ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨_,_,_,_,_,hi,_⟩ := plot_ends (at_tail.mp hz).1
    exact mem_product.mpr ⟨hi,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  · rintro ⟨x',v,i,b⟩ hx0 ⟨x'',v',i',b'⟩ hy0 he0
    obtain ⟨hx,rfl⟩ := at_tail.mp hx0
    obtain ⟨hy,hx'⟩ := at_tail.mp hy0
    simp only [Prod.mk.injEq] at he0
    obtain ⟨rfl,he⟩ := he0
    simp only at hx'
    subst x''
    have hp := (plot_ends hx).2.2.2.2.2.2
    have hq := (plot_ends hy).2.2.2.2.2.2
    obtain ⟨_,_,h₁,h₂,h₃⟩ := (mem_plot.mp hx).2.2
    obtain ⟨_,_,h₄,h₅,h₆⟩ := (mem_plot.mp hy).2.2
    simp only at h₁ h₂ h₃ h₄ h₅ h₆ hp hq
    have hv : v=v' := le_antisymm (one_way (by omega) he) (one_way (by omega) he.symm)
    subst v'
    have hb := (Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _
      (h₃.trans h₆.symm))).eq_of_lt_of_lt hp hq
    rw [hb]

lemma bucket {t x y : ℕ} (hx : t ≤ x+r) (hy : t ≤ y+r)
    (he : (x+r-t)/m = (y+r-t)/m) (hz : x ≡ y [MOD m]) : x=y := by
  have ha := Nat.mod_add_div (x+r-t) m
  have hb := Nat.mod_add_div (y+r-t) m
  have h₁ : (x+r-t)%m = (y+r-t)%m := Nat.ModEq.sub hx hy (hz.add_right _) (Nat.ModEq.refl t)
  rw [he,h₁] at ha
  omega

lemma plot_in (y : Letter I) :
    #(heads (plot L u r t Z O V) y) ≤ #L*66 := by
  rw [← card_range 66,← card_product]
  refine card_le_card_of_injOn (fun z =>
    (z.1.2.1,(z.1.2.2+r-O z.1.2.1 y.2.1)/2^y.1)) ?_ ?_
  · rintro ⟨x,y'⟩ hz0
    obtain ⟨hz,rfl⟩ := at_head.mp hz0
    obtain ⟨_,hi,_⟩ := plot_ends hz
    have hh := (mem_plot.mp hz).2.2.2.2.2.1
    refine mem_product.mpr ⟨hi,mem_range.mpr ((Nat.div_lt_iff_lt_mul
      (Nat.two_pow_pos _)).mpr ?_)⟩
    simp only
    have := Nat.two_pow_pos y'.1
    omega
  · rintro ⟨⟨v,i,b⟩,y'⟩ hx0 ⟨⟨v',i',b'⟩,y''⟩ hy0 he0
    obtain ⟨hx,rfl⟩ := at_head.mp hx0
    obtain ⟨hy,hy'⟩ := at_head.mp hy0
    simp only [Prod.mk.injEq] at he0
    obtain ⟨rfl,he⟩ := he0
    simp only at hy'
    subst y''
    obtain ⟨hv,_,h₁,_,h₃⟩ := (mem_plot.mp hx).2.2
    obtain ⟨hv',_,h₄,_,h₆⟩ := (mem_plot.mp hy).2.2
    simp only at hv hv' h₁ h₃ h₄ h₆
    have hb := bucket (by omega) (by omega) he (Nat.ModEq.add_right_cancel' _
      (Nat.ModEq.add_right_cancel' _ (h₃.trans h₆.symm)))
    rw [hv,hv',hb]

end Erdos749.Sound
