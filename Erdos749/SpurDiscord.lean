import Erdos749.SpurCrown
import Erdos749.GlacierGreedy

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

variable {X : ℕ → Finset ℕ}

/-- A loss of alignment excludes all maps on every cut in a relative
window, including all choices of arithmetic step. -/
def Discord (X : ℕ → Finset ℕ) (M d n t : ℕ) :=
  t < n ∧ ∀ r, n-t ≤ r → r ≤ M*(n-t) → r ≤ n → Free (X n) n 2 d r

def clash (X : ℕ → Finset ℕ) (M d n t : ℕ) :=
  n=t ∨ Discord X M d n t ∨ Discord X M d t n

def defeats (X : ℕ → Finset ℕ) (I : Finset ℕ) (M d : ℕ) :=
  (I ×ˢ I).filter fun z => Discord X M d z.1 z.2

lemma clash_count (X : ℕ → Finset ℕ) (I : Finset ℕ) (M d : ℕ) :
    Glacier.mass (clash X M d) I ≤ I.card + 2 * (defeats X I M d).card := by
  let V := (I ×ˢ I).filter fun z => clash X M d z.1 z.2
  have he : Glacier.mass (clash X M d) I = V.card := by
    unfold Glacier.mass Glacier.degree V
    rw [card_filter]
    rw [sum_product]
    exact sum_congr rfl fun _ _ => card_filter ..
  rw [he,two_mul]
  have hs : V ⊆ I.image (fun i => (i,i)) ∪
      (defeats X I M d ∪ (defeats X I M d).image Prod.swap) := by
    rintro ⟨n,t⟩ hz
    obtain ⟨hz,he'⟩ := mem_filter.mp hz
    rcases he' with he'|h₁|h₂
    · change n=t at he';subst n
      exact mem_union_left _ (mem_image_of_mem _ (mem_product.mp hz).1)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h₁⟩))
    · have hp : (t,n) ∈ defeats X I M d :=
        mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hz).2,(mem_product.mp hz).1⟩,h₂⟩
      exact mem_union_right _ (mem_union_right _ (mem_image_of_mem Prod.swap hp))
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le
    ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))))

lemma anchored_of (h : Glacier.FreeOf (clash X M d) J) : Anchored X J M d := by
  intro n hn t ht htn
  by_contra! hh
  apply h _ hn _ ht htn.ne'
  exact .inr (.inl ⟨htn,fun r h₁ h₂ h₃ => by
    by_contra hu;exact hh ⟨r,h₁,h₂,h₃,hu⟩⟩)

/-- The density of failures is at least the reciprocal forest bound,
up to the diagonal and the convention of counting each edge once. -/
theorem incompatible (hM : 0 < M) (hi : Span I (2^m))
    (ha : ∀ n ∈ I, ∃ S, S.card ≤ h ∧ Profile (X n) n b S) (d : ℕ) :
    I.card^2 ≤ budget (2*(b+d+2)) M h m * (I.card + 2*(defeats X I M d).card) := by
  let B := budget (2*(b+d+2)) M h m
  have hs (x y) : clash X M d x y → clash X M d y x := by unfold clash;grind
  have hn (J) (hj : J ⊆ I) (_ : True) (hx : Glacier.FreeOf (clash X M d) J) :
      J.card ≠ B+1 := by
    have hu : J.card ≤ B := counting hM (anchored_of hx) (fun n hn => ha _ (hj hn))
      (hi.mono hj le_rfl)
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le hu))
  have hg : Glacier.Admissible (fun _ => True) B 0 := by simp [Glacier.Admissible]
  have ht := Glacier.turan hg (fun _ => .inl rfl) hs hn
  rw [mul_zero,zero_mul,add_zero] at ht
  exact ht.trans (Nat.mul_le_mul_left _ (clash_count ..))

end Erdos749.Spur
