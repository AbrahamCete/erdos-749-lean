import Erdos749.LagoonChoice

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

def row {X Y : Type} (p : X → Y) (F : Finset X) (y : Y) := F.filter fun x => p x = y

lemma mem_row {X Y : Type} {p : X → Y} {F : Finset X} {x : X} {y : Y} :
    x ∈ row p F y ↔ x ∈ F ∧ p x = y := mem_filter

lemma row_subset {X Y : Type} {p : X → Y} {F : Finset X} {y : Y} : row p F y ⊆ F :=
  fun _ h => (mem_row.mp h).1

def Lanes {X Y : Type} (p : X → Y) (F : Finset X) (K : ℕ) :=
  ∀ y, (row p F y).card ≤ K

namespace Lanes

variable {X Y Z : Type} {p : X → Z} {q : Y → Z} {G F : Finset X}

lemma mono (h : Lanes p F K) (hG : G ⊆ F) (hk : K ≤ L) : Lanes p G L :=
  fun y => (card_le_card (filter_subset_filter _ hG)).trans ((h y).trans hk)

lemma injective (h : Set.InjOn p (↑F : Set X)) : Lanes p F 1 := fun _ =>
  card_le_one.mpr fun _ hx _ hy => h (mem_filter.mp hx).1 (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

lemma image {W : Type} {q : Y → W} [DecidableEq Y] (h : Lanes p F K) (f : X → Y) (d : W → Z)
    (hf : ∀ x ∈ F, d (q (f x)) = p x) : Lanes q (F.image f) K := by
  intro z
  apply le_trans _ (h (d z))
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro y hy
  obtain ⟨hy,hz⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by rw [← hf x hx,hz]⟩,rfl⟩

lemma cover [DecidableEq X] (I : Finset Y) (U : Y → Finset X)
    (hf : F ⊆ I.biUnion U) (hu : ∀ i ∈ I, Lanes p (U i) K) :
    Lanes p F (I.card * K) := by
  intro z
  apply le_trans _ (card_biUnion_le_card_mul I (fun i => (U i).filter fun x => p x = z)
    K (fun i hi => hu i hi z))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp (hf hx)
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hu,hz⟩⟩

lemma band [DecidableEq Z] [DecidableEq X] (h : Lanes p F K) (hG : G ⊆ F) :
    G.card ≤ (G.image p).card * K := by
  apply le_trans _ (card_biUnion_le_card_mul (G.image p) (fun z => row p F z)
    K (fun z _ => h z))
  apply card_le_card
  exact fun x hx => mem_biUnion.mpr
    ⟨p x, mem_image_of_mem _ hx, mem_row.mpr ⟨hG hx,rfl⟩⟩

lemma pushed {X Z : Type} [AddCommGroup X] [AddCommGroup Z] {F : Finset X}
    (p : X → Z) (h : Lanes p F K) (T : Finset X) (hd : ∀ x y, p (x+y) = p x+p y) :
    Lanes p (Trident.spreadBy T F) (T.card*K) := by
  refine cover T (fun y => F.image (· + y)) ?_ ?_
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := Trident.spread_mem.mp hx
    exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨_,hy',sub_add_cancel ..⟩⟩
  intro y _
  apply h.image _ (· - p y)
  intro x _
  simp [hd]

end Lanes

variable [NeZero R] (c : Cyclic m R) (h : 2 ∣ R)

def leg (b : Bool) (x : Room R) := if b then x.2 else x.1

theorem crown_lanes (b : Bool) : Lanes (leg b) (c.crown h) 32 := by
  have H : Lanes (leg b) (c.rim h) 4 := by
    have hc : (univ : Finset (Bool × Bool)).card * 1 = 4 := by simp
    rw [← hc]
    refine Lanes.cover univ (fun f : Bool × Bool => c.cut h f.1 f.2) (Subset.refl _) ?_
    intro f _
    apply Lanes.injective
    intro x hx y hy he
    apply c.cut_inj h f.1 f.2 hx hy
    cases b
    · exact congrArg (fun z => c.w (flip f.1 z)) he
    have ht := ((c.mem_cut h).mp hx).1
    change x.2 = y.2 at he
    rw [he] at ht
    exact add_right_cancel (ht.trans ((c.mem_cut h).mp hy).1.symm)
  exact (H.pushed _ (fee R) (fun _ _ => by cases b <;> rfl)).mono (Subset.refl _)
    (Nat.mul_le_mul_right _ (fee_card R))

end Erdos749.Lagoon
