import Erdos749.SquareClass

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

/-! A cyclic convolution bound that survives ordinary integer carries.
The incoming carry is allowed separately for each summand. -/

variable {L M n u v x y c : ℕ} {S T : Finset ℕ}

def join (L : ℕ) (x : ℕ × ℕ) := x.1 + L*x.2
def rect (L : ℕ) (S T : Finset ℕ) := (S ×ˢ T).image (join L)

lemma small (hx : x < L) (hu : u < M) : x + L*u < L*M := by
  have he := Nat.mul_le_mul_left L (show u+1 ≤ M by omega)
  rw [mul_add,mul_one] at he
  omega

lemma pieces (hx : x < L) (u : ℕ) : (x+L*u)%L = x ∧ (x+L*u)/L = u := by
  have hp : 0 < L := by omega
  exact ⟨by simp [Nat.mod_eq_of_lt hx],by rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hx,zero_add]⟩

lemma pair_inj (hx : x < L) (hy : y < L) (h : x+L*u = y+L*v) : x = y ∧ u = v := by
  have ha := pieces hx u
  rw [h] at ha
  have hb := pieces hy v
  exact ⟨ha.1.symm.trans hb.1,ha.2.symm.trans hb.2⟩

lemma rect_card (h : S ⊆ range L) (T : Finset ℕ) :
    (rect L S T).card = S.card*T.card := by
  rw [rect,card_image_of_injOn _,card_product]
  intro a ha b hb he
  have hh := pair_inj (mem_range.mp (h (mem_product.mp ha).1))
    (mem_range.mp (h (mem_product.mp hb).1)) he
  exact Prod.ext hh.1 hh.2

lemma rect_lt (h : S ⊆ range L) (ht : T ⊆ range M) : rect L S T ⊆ range (L*M) := by
  intro i hi
  obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (small (mem_range.mp (h (mem_product.mp hx).1))
    (mem_range.mp (ht (mem_product.mp hx).2)))

def Near (L n x y : ℕ) := ∃ c ≤ 1, (x+y+c)%L = n%L

def wide (L : ℕ) (S : Finset ℕ) (n : ℕ) := S.filter fun x => ∃ y ∈ S, Near L n x y

lemma carry (hx : x < L) (hy : y < L) (hc : c ≤ 1) : (x+y+c)/L ≤ 1 := by
  have hp : 0 < L := by omega
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hp]
  omega

lemma split (hx : x < L) (hy : y < L)
    (h : Near (L*M) n (x+L*u) (y+L*v)) :
    Near L n x y ∧ Near M (n/L) u v := by
  obtain ⟨c,hc,he⟩ := h
  have hp : 0 < L := by omega
  rw [show x+L*u+(y+L*v)+c = x+y+c+L*(u+v) by ring] at he
  refine ⟨⟨c,hc,?_⟩,⟨(x+y+c)/L,carry hx hy hc,?_⟩⟩
  · have hh := Nat.ModEq.of_dvd (dvd_mul_right L M)
      (show x+y+c+L*(u+v) ≡ n [MOD L*M] from he)
    simpa [Nat.ModEq] using hh
  have hh := congrArg (· / L) he
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ hp,add_comm _ (u+v)] at hh
  exact hh

lemma split_target (hx : x < L) (u c : ℕ) :
    (2*(x+L*u)+c)/L = 2*u+(x+x+c)/L := by
  have hp : 0 < L := by omega
  rw [show 2*(x+L*u)+c = x+x+c+L*(2*u) by ring,Nat.add_mul_div_left _ _ hp,add_comm]

lemma wide_mod (L n : ℕ) (S : Finset ℕ) : wide L S (n%L) = wide L S n := by
  ext i
  rw [wide,wide,mem_filter,mem_filter]
  simp only [Near,Nat.mod_mod]

lemma split_low (L x u c : ℕ) (S : Finset ℕ) :
    wide L S (2*(x+L*u)+c) = wide L S (2*x+c) := by
  rw [← wide_mod L (2*(x+L*u)+c),← wide_mod L (2*x+c),
    show 2*(x+L*u)+c = 2*x+c + L*(2*u) by ring,Nat.add_mul_mod_self_left]

lemma wide_rect (h : S ⊆ range L) (M n : ℕ) (T : Finset ℕ) :
    (wide (L*M) (rect L S T) n).card ≤ (wide L S n).card*(wide M T (n/L)).card := by
  refine le_trans (card_le_card ?_) (rect_card ((filter_subset _ _).trans h) _).le
  intro i hi
  obtain ⟨hi,j,hj,he⟩ := mem_filter.mp hi
  obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨y,v⟩,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨hx,hu⟩ := mem_product.mp hx
  obtain ⟨hy,hv⟩ := mem_product.mp hy
  obtain ⟨hl,hh⟩ := split (mem_range.mp (h hx)) (mem_range.mp (h hy)) he
  exact mem_image.mpr ⟨(x,u),mem_product.mpr ⟨mem_filter.mpr ⟨hx,y,hy,hl⟩,
    mem_filter.mpr ⟨hu,v,hv,hh⟩⟩,rfl⟩

end Erdos749.Moment.Prism
