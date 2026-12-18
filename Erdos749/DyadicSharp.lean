import Erdos749.DyadicLower
import Erdos749.DyadicMenu

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

open Erdos749.Projection
variable {x : ℕ → ℕ} {S T : Finset ℕ} {a b i j m n : ℕ}

/-!
Sharp order in the exponent. The universal upper estimate needs
neither nestedness nor an additive condition. The matching example
is one genuine sequence of prefixes of an additive Sidon set.
-/

lemma menu_of_integer {F G U : Finset ℕ} (h : G ⊆ U*F) {R : ℕ} (hu : U.card ≤ R) :
    menu F G R := by
  refine ⟨U.image (fun i : ℕ => (i:ℝ)),∅,by simpa using
    (card_image_le (s := U) (f := fun i : ℕ => (i:ℝ))).trans hu,?_⟩
  intro a ha
  obtain ⟨i,hi,y,hy,rfl⟩ := Finset.mem_mul.mp (h ha)
  exact Or.inr ⟨_,mem_image_of_mem _ hi,y,hy,by simp⟩

theorem upper_prefix {A : Set ℕ} {R k : ℕ}
    (h : ∀ j < n, menu (levels A 2 (j+1)) (levels A 2 (j+1+1)) R)
    (hk : 1 ≤ k) (hn : 2^(2^k) ≤ n) :
    ((levels A 2 (n+1)).erase 0).card^(2^(k-1)) ≤ 2^(2*k*(n+1)+(2+n*R)) := by
  have he : (levels A 2 1).card ≤ 2 := by
    exact (card_le_card (box_range _ _)).trans_eq (card_range _)
  have ht (a) (ha : a ∈ levels A 2 (n+1)) : a ≤ 2^(n+1) :=
    (mem_box.mp ha).1.le
  exact (dilation_bound (fun j => levels A 2 (j+1)) h ht hk (hn.trans (Nat.le_succ n))).trans
    (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.add_le_add_right he _) _))

/-- The order exp(Θ(n log log n / log n)) for bounded-menu pure
dilations is attained already at ordered cap two, in every dyadic
shell. At no stage are more than three maps needed. -/
theorem sharp_menu :
    ∃ (A : Set ℕ) (x : ℕ → ℕ), (∀ n, sumRep A n ≤ 2) ∧
      (∀ j, levels A 2 (j+1+1) ⊆ ({1,2,x j} : Finset ℕ) * levels A 2 (j+1)) ∧
      (∀ n k : ℕ, 4 ≤ k → 2^(2^k) ≤ n → n ≤ 2^(2^(k+1)) →
        2^((k+11)*(n/2^(k+12))) ≤
          ((levels A 2 (n+1)).filter (fun u => 2^n ≤ u)).card ∧
        (levels A 2 (n+1)).card^(2^(k-1)) ≤ 2^(2*k*(n+1)+(2+n*3))) := by
  obtain ⟨x,hx⟩ := supply
  refine ⟨path x,x,(path_sidon hx).cap,path_step hx,?_⟩
  intro n k hk hl hu
  refine ⟨path_lower hx hk hu,?_⟩
  have hn : 0 ∉ levels (path x) 2 (n+1) := by
    intro hz
    obtain ⟨m,hm,_⟩ := (mem_box.mp hz).2
    exact (show 0 < 2^m by positivity).not_ge hm
  rw [← erase_eq_of_notMem hn]
  refine upper_prefix (fun j _ => menu_of_integer (path_step hx j) ?_) (by omega) hl
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)

end Erdos749.Dyadic
