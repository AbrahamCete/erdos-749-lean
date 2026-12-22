import Erdos749.GlacierReserve

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Read the core in a bounded annulus about a target n. All endpoints,
including every witness to chronology and all recycled hits, are in
that annulus; the aperture q is independent of its thickness.
-/

def Around (A : Set ℕ) (n V : ℕ) (F : Finset ℕ) :=
  ∀ x ∈ F, x ∈ A ∧ n ≤ V*x ∧ x ≤ V*n

def Structure (F : Finset ℕ) (C : Families) (s R W a b K q n : ℕ) :=
  Deep F C K ∧ ∀ P ∈ C, P ⊆ F ∧ P.card = s+1 ∧ Separated R W P ∧
    Flanked F a b P ∧ ∀ x ∈ P, ∀ y ∈ P, q * step x y < n

def sites (A : Set ℕ) (V s R W a b K q : ℕ) : Set ℕ :=
  {n | ∃ (F : Finset ℕ) (C : Families), Around A n V F ∧
    Structure F C s R W a b K q n ∧ n ∈ harvests F C}

lemma width {P : Finset ℕ} (h : P ⊆ window F (range H) i)
    (hx : x ∈ P) (hy : y ∈ P) : step x y < H := by
  obtain ⟨a,ha,he⟩ := (mem_filter.mp (h hx)).2
  obtain ⟨b,hb,hf⟩ := (mem_filter.mp (h hy)).2
  have := mem_range.mp ha
  have := mem_range.mp hb
  unfold step
  omega

variable {C₀ : Families}

lemma enter (he : F = box (suffix A (q*H)) N)
    (hc : Core F (range H) (Separated R W) s (fringe F a b) K C₀)
    (hq : 0 < q) (hl : 2*N ≤ V*(q*H)) :
    harvests F C₀ ⊆ box (sites A V s R W a b K q) (2*N) := by
  intro n hn
  have hf (x) (hx : x ∈ F) : x < N ∧ x ∈ A ∧ q*H ≤ x := mem_box.mp (he ▸ hx)
  obtain ⟨hs,_⟩ := mem_filter.mp hn
  obtain ⟨x,hx,y,hy,ht⟩ := mem_support.mp hs
  have h₁ := hf _ hx
  have h₂ := hf _ hy
  have ht' : n < 2*N := by omega
  have hg : q*H ≤ n := by omega
  refine mem_box.mpr ⟨ht',F,C₀,?_,⟨hc.2,?_⟩,hn⟩
  · intro z hz
    obtain ⟨hz',ha,ht''⟩ := hf _ hz
    exact ⟨ha,ht'.le.trans (hl.trans (Nat.mul_le_mul_left _ ht'')),
      (show z ≤ 2*N by omega).trans (hl.trans (Nat.mul_le_mul_left _ hg))⟩
  · intro P hp
    have hh := hc.1 _ hp
    have hsub := hh.subset
    obtain ⟨⟨i,_,hi⟩,hu,hv,hw⟩ := hh
    exact ⟨hsub,hv,hu,flanked hsub hw,fun z hz w hw =>
      (Nat.mul_lt_mul_of_pos_left (width hi hz hw) hq).trans_le hg⟩

def factors (s R W : ℕ) := drag s (loss s R W)

lemma large_probe (hs : 1 ≤ s) (hu : 0 < u) (hq : 0 < q) (hl : 0 < L)
    (hh : (factors s R W)^2 * (u*q*L) ≤ H) :
    L ≤ q*H ∧ range H ⊆ range (u*(q*H)) ∧ (range H).Nonempty ∧
      (drag s (loss s R W))^2 * (u*(q*H)*L) ≤ (range H).card^2 := by
  have hp : 0 < factors s R W := by unfold factors drag; omega
  have ih : L ≤ H := (Nat.le_mul_of_pos_left _ (by positivity : 0 < u*q)).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < (factors s R W)^2)).trans hh)
  have ih' := Nat.le_mul_of_pos_left H hq
  refine ⟨ih.trans ih',range_mono (ih'.trans (Nat.le_mul_of_pos_left _ hu)),
    ⟨0,mem_range.mpr (hl.trans_le ih)⟩,?_⟩
  rw [card_range,sq H]
  exact le_trans (le_of_eq (by unfold factors at *; ring)) (Nat.mul_le_mul_right H hh)

lemma regional (hq : 0 < q)
    (hc : Supply (box (suffix A (q*H)) (u*(q*H)*L)) (range H) (Separated R W) s
      (fringe (box (suffix A (q*H)) (u*(q*H)*L)) a b) K B η) :
    η*K*H ≤ s * B^2 * preCount (sites A (2*u*L) s R W a b K q) (2*u*L*q*H) := by
  obtain ⟨C,hc,_,hb⟩ := hc
  rw [card_range] at hb
  have he : 2*u*L*q*H = 2*(u*(q*H)*L) := by ring
  rw [he]
  refine hb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
  exact enter rfl hc hq (le_of_eq (by ring))

end Erdos749.Glacier
