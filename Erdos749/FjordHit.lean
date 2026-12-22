import Erdos749.FjordDeck

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Geometry of a crossing. First solve the low congruence, then check
one of at most 69 ordinary high targets. -/

variable {H : ℕ} {S Y : Finset ℕ} {P E : Finset (Word a)} {σ : Word a → ℕ}

def residues (a : ℕ) (Y : Finset ℕ) : Finset (Word a) := Y.image Nat.cast

def hits (E : Finset (Word a)) (S : Finset ℕ) (σ : Word a → ℕ) (k : ℕ) :=
  E.filter fun p => ∃ x ∈ S, x+σ p=k

lemma hits_size (E : Finset (Word a)) (S : Finset ℕ) (σ : Word a → ℕ) (k : ℕ) :
    (hits E S σ k).card ≤ E.card := card_filter_le ..

lemma eligible {p : Word a} (hp : p ∈ P) (hy : y ∈ Y) (he : attach p x + y = t) :
    p ∈ Trellis.meet P (residues a Y) (t:Word a) := by
  refine mem_meet.mpr ⟨hp,mem_image.mpr ⟨y,hy,?_⟩⟩
  rw [← he,Nat.cast_add,low_attach,add_sub_cancel_left]

lemma crossing (hy : ∀ y ∈ Y, y < 68*4^a)
    (hh : ∀ k ≤ t/4^a, (hits (Trellis.meet P (residues a Y) (t:Word a)) S σ k).card ≤ K) :
    ways (join P S σ) Y t ≤ 69*K := by
  let D (i : ℕ) := (hits (Trellis.meet P (residues a Y) (t:Word a)) S σ (t/4^a-i)).image
    (fun p => (attach p (t/4^a-i), t - attach p (t/4^a-i)))
  rw [← card_range 69]
  refine by_bound _ _ _ D ?_ (fun _ _ => card_image_le.trans (hh _ (Nat.sub_le ..)))
  rintro ⟨x,y⟩ hxy
  obtain ⟨⟨hx,hy'⟩,he⟩ := mem_solutions.mp hxy
  change x ∈ _ at hx
  change y ∈ _ at hy'
  change x+y=t at he
  obtain ⟨p,hp,u,hu,rfl⟩ := mem_join.mp hx
  let i := (p.val+y)/4^a
  have hi : i < 69 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4^a)).mpr
    have := ZMod.val_lt p; have := hy y hy'; omega
  have hdiv : t/4^a-i = u+σ p := by
    rw [← he,attach,add_right_comm,Nat.add_mul_div_left _ _ (by positivity)]
    exact Nat.add_sub_cancel_left ..
  refine ⟨i,mem_range.mpr hi,mem_image.mpr ⟨p,
    mem_filter.mpr ⟨eligible hp hy' he,u,hu,hdiv.symm⟩,?_⟩⟩
  rw [hdiv]
  exact Prod.ext rfl (by dsimp only; omega)

lemma crossing_low (hy : ∀ y ∈ Y, y < 68*4^a)
    (hp : Bound P (residues a Y) K) (S : Finset ℕ) (σ : Word a → ℕ) (t : ℕ) :
    ways (join P S σ) Y t ≤ 69*K :=
  crossing hy (fun _ _ => (hits_size ..).trans (hp _))

lemma crossing_high (hS : Tile H v S) (hv : v ≤ a) (hy : ∀ y ∈ Y, y < 68*4^a)
    (hσ : ∀ p, σ p < 2^v)
    (hp : ∀ z, ∀ k < 72*4^a, (hits (Trellis.meet P (residues a Y) z) S σ k).card ≤ K)
    (t : ℕ) : ways (join P S σ) Y t ≤ 69*K := by
  by_cases ht : t/4^a < 72*4^a
  · exact crossing hy (fun k hk => hp _ _ (hk.trans_lt ht))
  have hz : solutions (join P S σ) Y t = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ h
    obtain ⟨⟨hx,hy'⟩,he⟩ := mem_solutions.mp h
    change x ∈ _ at hx
    change y ∈ _ at hy'
    change x+y=t at he
    obtain ⟨p,_,u,hu,rfl⟩ := mem_join.mp hx
    rw [← he,attach,add_right_comm,Nat.add_mul_div_left _ _ (by positivity)] at ht
    have hh : (p.val+y)/4^a < 69 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4^a)).mpr
      have := ZMod.val_lt p; have := hy y hy'; omega
    have := hS.room u hu
    have := Nat.pow_le_pow_right (by decide : 0 < 4) hv
    have := hσ p
    have : 0 < 2^v := by positivity
    omega
  simp [ways,hz]

/-- A self-cap forces local square-root sparsity of the available shifts. -/
lemma few_shifts (hS : Tile H v S) (hH : 1 ≤ H) (h k : ℕ) :
    (univ.filter fun r : Fin (4^h) => ∃ x ∈ S, x + r.val = k).card ≤ 2*H*2^h := by
  let R := univ.filter fun r : Fin (4^h) => ∃ x ∈ S, x + r.val = k
  let A := R.image Fin.val
  have he : A.card = R.card := card_image_of_injective _ Fin.val_injective
  have hf (r : ℕ) (hr : r ∈ A) : r < 4^h ∧ ∃ x ∈ S, x+r=k := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact ⟨i.isLt,(mem_filter.mp hi).2⟩
  have h₂ : (A ×ˢ A).card ≤ 2*4^h * H := by
    let D (u : ℕ) := (solutions S S (2*k-u)).image (fun z => (k-z.1,k-z.2))
    rw [← card_range (2*4^h)]
    refine by_bound _ _ _ D ?_ (fun u _ => card_image_le.trans (hS.self _))
    rintro ⟨r,s⟩ hrs
    obtain ⟨hr,hs⟩ := mem_product.mp hrs
    obtain ⟨hr,x,hx,hxr⟩ := hf r hr
    obtain ⟨hs,y,hy,hys⟩ := hf s hs
    refine ⟨r+s,mem_range.mpr (by omega),mem_image.mpr ⟨(x,y),
      mem_solutions.mpr ⟨⟨hx,hy⟩,by dsimp only; omega⟩,by dsimp only; congr 1 <;> omega⟩⟩
  rw [card_product,he,← sq] at h₂
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine h₂.trans ?_
  rw [mul_pow,← pow_mul,mul_comm h,pow_mul,show (2:ℕ)^2 = 4 by rfl]
  have hh : H ≤ H^2 := Nat.le_self_pow (by decide) _
  calc
    _ = (2*H)*4^h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

end Erdos749.Fjord
