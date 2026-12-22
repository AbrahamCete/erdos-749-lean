import Erdos749.TorrentHilbert

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Toeplitz–Hankel order.  Apply the Hilbert form and the identity form
to the *same* convolution.  Interchanging the middle variables turns
them into the sum kernel and the difference kernel of a single set.
-/

def pairSum (F S : Finset ℕ) := (F ×ˢ S).image total

def signal (F S : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ p ∈ solutions F S i, f p.2

lemma project (F S : Finset ℕ) (f k : ℕ → ℝ) :
    ∑ i ∈ pairSum F S, signal F S f i * k i =
    ∑ x ∈ S, ∑ a ∈ F, f x * k (x+a) := by
  have hh (p) (hp : p ∈ F ×ˢ S) : total p ∈ pairSum F S := mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hh (fun p => f p.2 * k (p.2+p.1)) |>.trans
    (by rw [sum_product, sum_comm] : _ = ∑ x ∈ S, ∑ a ∈ F, f x * k (x+a))]
  refine sum_congr rfl fun i _ => ?_
  unfold signal solutions
  rw [Finset.sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have he : p.2+p.1=i := (add_comm _ _).trans (mem_filter.mp hp).2
  rw [he]

lemma exchange (F S : Finset ℕ) (f : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    ∑ i ∈ pairSum F S, ∑ j ∈ pairSum F S,
        signal F S f i * signal F S f j * K i j =
      ∑ x ∈ S, ∑ y ∈ S, f x * f y *
        (∑ a ∈ F, ∑ b ∈ F, K (x+a) (y+b)) := by
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [project]
  refine sum_congr rfl fun x _ => ?_
  simp only [project, Finset.mul_sum]
  rw [sum_comm]

def hankel (F : Finset ℕ) (t : ℕ) := ∑ p ∈ pairs F, 1 / den (t+total p)

lemma hankel_eq (F : Finset ℕ) (x y : ℕ) :
    ∑ a ∈ F, ∑ b ∈ F, 1 / den (x+a+(y+b)) = hankel F (x+y) := by
  rw [hankel, pairs, sum_product]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    simp only [total]; ring_nf

lemma toeplitz_eq (F : Finset ℕ) (x y : ℕ) :
    ∑ a ∈ F, ∑ b ∈ F, (if x+a=y+b then (1:ℝ) else 0) = delta F (↑x-↑y) := by
  rw [delta, ← mass_one, mass, sum_filter, pairs, sum_product, sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  exact ite_congr (by dsimp only [gap]; apply propext; omega) (fun _ => rfl) (fun _ => rfl)

def gram (F S : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ S, f x * f y * delta F (↑x-↑y)

lemma gram_eq (F S : Finset ℕ) (f : ℕ → ℝ) :
    gram F S f = ∑ i ∈ pairSum F S, signal F S f i ^ 2 := by
  have h := exchange F S f (fun i j => if i=j then 1 else 0)
  rw [gram]
  simp only [toeplitz_eq, mul_ite, mul_one, mul_zero] at h
  rw [← h]
  refine sum_congr rfl fun i hi => ?_
  simp [hi, sq]

theorem order (F S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, f x * f y * hankel F (x+y) ≤ π * gram F S f := by
  rw [gram_eq]
  refine le_trans ?_ (hilbert _ _)
  have he := exchange F S f (fun i j => 1 / den (i+j))
  simp only [hankel_eq] at he
  rw [← he]
  exact le_of_eq (by simp only [mul_one_div])

end Erdos749.Torrent
