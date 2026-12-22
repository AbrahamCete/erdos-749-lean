import Erdos749.SpurSeams

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

open Fjord Larch

def marksAt (d : ℕ) := marks (fun _ => 0) d

theorem books (h : Budget C K) (d : ℕ) :
    ∃ F, Larch.Book C K d (marksAt d) (fun _ => 10001) F ∧ Seams F (marksAt d) (C^d) := by
  induction d with
  | zero =>
    obtain ⟨F,hF⟩ := Larch.start (V:=fun _ => 10001) h (by decide)
    refine ⟨F,hF,?_⟩
    intro n hn t ht htn
    have : n=0 := hn
    omega
  | succ d ih =>
    obtain ⟨G,hG,hg⟩ := ih
    have hs := Larch.meshes (f:=fun _ => 0) monotone_const
    obtain ⟨o,ho,ht⟩ := hs.split (zero_nest d) (by exact monotone_const) (by decide)
    have hx : Split (marksAt (d+1)) (marksAt d) o _ := ho
    have hv (n) (hn : n ∈ marksAt (d+1)) : Fjord.toll (o n) (mesh (fun _ => 0) (o n)/5000) ≤ 10001 :=
      ht n hn
    obtain ⟨_,⟨Q,rfl⟩,hF⟩ := extend_spec h hx monotone_const hv hG
    exact ⟨_,hF,by rw [pow_succ'];exact hg.up hx hv h.supply.pos (one_le_pow₀ h.supply.pos) Q⟩

def rowAt (F : Calendar) (n : ℕ) := lifted (n-4) (F (n-4))

def forestAt (d m : ℕ) := (stock 0 d (d*(m+1))).image (·+4)

lemma forest_membership : n ∈ forestAt d m ↔
    ∃ i < 2^(d*(m+1)), i ∈ marksAt d ∧ n=i+4 := by
  simp only [forestAt,stock,marksAt,mem_image,mem_filter,mem_range]
  grind

lemma forest_size (d m : ℕ) : m^d ≤ (forestAt d m).card := by
  rw [forestAt,card_image_of_injective _ (fun x y h => Nat.add_right_cancel h)]
  simpa using Larch.digits 0 d m

lemma forest_span (d m : ℕ) : Span (forestAt d m) (2^(d*(m+1))) := by
  intro n hn t ht
  obtain ⟨i,hi,-,rfl⟩ := forest_membership.mp hn
  obtain ⟨j,hj,-,rfl⟩ := forest_membership.mp ht
  omega

lemma raw_full (h : Tile C n F) : Larch.Full (lifted n F : Set ℕ) n := by
  intro t ht
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  rw [pow_add,mul_comm (4^n)] at hl
  rw [add_assoc,pow_add,mul_comm (4^n)] at hu
  obtain ⟨x,hx,y,hy,he⟩ := h.fill (t:=t) (by omega) (by omega)
  exact Set.mem_add.mpr ⟨x,hx,y,hy,he⟩

lemma raw_peak (h : Tile C n F) : Peaks (lifted n F) (n+4) 2 := by
  have hh := (raw_full h).volume (N:=4^(n+3)) le_rfl
  have hb : box (lifted n F : Set ℕ) (4^(n+3)) ⊆ lifted n F := fun _ hx => (mem_box.mp hx).2
  exact (show 2^(n+4)=2^2*2^(n+2) by rw [← pow_add];congr 1;omega).le.trans
    (Nat.mul_le_mul_left _ (hh.trans (card_le_card hb)))

lemma raw_range (h : Tile C n F) : lifted n F ⊆ range (4^(n+4)) := by
  intro x hx
  exact mem_range.mpr ((h.span hx).2.trans_le (by rw [pow_add,mul_comm];omega))

end Erdos749.Spur
