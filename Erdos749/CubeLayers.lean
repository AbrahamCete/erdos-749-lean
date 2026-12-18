import Erdos749.PrimeSeries

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {x : ℕ → ℕ} {a b n i j : ℕ}

/-!
Choose one prime from each of the first n pairs. The resulting 2^n
points form a layer, and the union of all layers remains Sidon.
-/

def layer (x : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | n+1 => (layer x n).image (x (2*n) * ·) ∪ (layer x n).image (x (2*n+1) * ·)

def cascade (x : ℕ → ℕ) := {a : ℕ | ∃ n, a ∈ layer x n}

lemma in_next : a ∈ layer x (n+1) ↔
    ∃ b ∈ layer x n, x (2*n)*b=a ∨ x (2*n+1)*b=a := by
  rw [layer,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨b,hb,he⟩|⟨b,hb,he⟩)
    · exact ⟨b,hb,Or.inl he⟩
    · exact ⟨b,hb,Or.inr he⟩
  · rintro ⟨b,hb,he|he⟩
    · exact Or.inl ⟨b,hb,he⟩
    · exact Or.inr ⟨b,hb,he⟩

lemma layer_word (ha : a ∈ layer x n) :
    ∃ S ⊆ range (2*n), ∏ i ∈ S, x i = a := by
  induction n generalizing a with
  | zero =>
    simp [layer] at ha
    exact ⟨∅,empty_subset _,by simp [ha]⟩
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := in_next.mp ha
    obtain ⟨S,hs,h⟩ := ih hb
    have hh (i : ℕ) (hl : 2*n ≤ i) (hu : i < 2*(n+1)) (hi : x i*b = a) :
        ∃ T ⊆ range (2*(n+1)), ∏ j ∈ T, x j = a := by
      have hn : i ∉ S := fun hi => (mem_range.mp (hs hi)).not_ge hl
      exact ⟨insert i S,insert_subset (mem_range.mpr hu) (hs.trans (range_mono (by omega))),
        by rw [prod_insert hn,h,hi]⟩
    exact he.elim (hh _ le_rfl (by omega)) (hh _ (by omega) (by omega))

lemma cascade_sidon (hx : Series x) : Sidon (cascade x) := by
  have he (y) (hy : y ∈ cascade x) : y ∈ products x := by
    obtain ⟨n,hn⟩ := hy
    obtain ⟨S,_,hs⟩ := layer_word hn
    exact ⟨S,hs⟩
  exact fun a ha b hb c hc d hd => hx.sidon _ (he a ha) _ (he b hb) _ (he c hc) _ (he d hd)

lemma no_future (hx : Series x) (ha : a ∈ layer x n) (hi : 2*n ≤ i) : ¬ x i ∣ a := by
  obtain ⟨S,hs,rfl⟩ := layer_word ha
  intro hd
  obtain ⟨j,hj,h⟩ := ((Nat.prime_iff.mp (hx.prime i)).dvd_finsetProd_iff _).mp hd
  have he := hx.injective ((Nat.prime_dvd_prime_iff_eq (hx.prime i) (hx.prime j)).mp h)
  exact (mem_range.mp (hs hj)).not_ge (he ▸ hi)

lemma branches_disjoint (hx : Series x) (n : ℕ) :
    Disjoint ((layer x n).image (x (2*n) * ·)) ((layer x n).image (x (2*n+1) * ·)) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨b,_,rfl⟩ := mem_image.mp ha
  obtain ⟨c,hc,he⟩ := mem_image.mp hb
  have hd : x (2*n) ∣ x (2*n+1)*c := he.symm ▸ dvd_mul_right _ b
  rcases (hx.prime (2*n)).dvd_mul.mp hd with h|h
  · have := hx.injective ((Nat.prime_dvd_prime_iff_eq (hx.prime _) (hx.prime _)).mp h)
    omega
  · exact no_future hx hc le_rfl h

theorem layer_size (hx : Series x) (n : ℕ) : (layer x n).card = 2^n := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    have hh (i) : Function.Injective (x i * ·) := fun _ _ he =>
      Nat.eq_of_mul_eq_mul_left (hx.prime i).pos he
    rw [layer,card_union_of_disjoint (branches_disjoint hx _),card_image_of_injective _ (hh _),
      card_image_of_injective _ (hh _),ih,pow_succ,mul_two]

end Erdos749.Cube
