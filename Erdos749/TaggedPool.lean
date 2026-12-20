import Erdos749.TaggedLabels

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! The auxiliary word is still free in the full pool. The factor 2
in the gap between tags prevents carries out of the raw digit. -/

variable (s : Scheme) {k l : ℕ}

abbrev Word (k : ℕ) := Fin k → Fin s.T
abbrev Point (k : ℕ) := ℕ × s.Word k
abbrev Link (k l : ℕ) := s.Point k × s.Point l

def pool (k : ℕ) : Finset (s.Point k) := s.shell k ×ˢ univ
def links (k l : ℕ) : Finset (s.Link k l) := s.pool k ×ˢ s.pool l

def bit (a : s.Point k) (i : ℕ) := if hi : i < k then (a.2 ⟨i,hi⟩).val else 0
def z (a : s.Point k) (i : ℕ) := s.x i a.1 + 2*s.D*s.bit a i

lemma bit_lt (a : s.Point k) (i : ℕ) : s.bit a i < s.T := by
  unfold bit
  split
  · exact Fin.isLt _
  · exact s.T_pos

lemma z_lt (a : s.Point k) (i : ℕ) : s.z a i < 2*s.D*s.T := by
  have hh := Nat.mul_le_mul_left (2*s.D) (s.bit_lt a i)
  rw [Nat.mul_succ] at hh
  unfold z
  have := s.x_lt i a.1
  omega

lemma z_p (a : s.Point k) (i : ℕ) : s.z a i < s.modulus := by
  have h := s.field_size.2.1
  have := s.z_lt a i
  nlinarith

lemma z2_p (a : s.Point k) (b : s.Point l) (i : ℕ) : s.z a i + s.z b i < s.modulus := by
  have h := s.field_size.2.1
  linarith only [s.z_lt a i,s.z_lt b i,h]

lemma no_carry {a b c d : ℕ} (ha : a < 2*s.D) (hb : b < 2*s.D)
    (h : a + 2*s.D*c = b + 2*s.D*d) : a = b ∧ c = d := by
  have he := congrArg (· % (2*s.D)) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at he
  rw [he] at h
  exact ⟨he,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

lemma z_split {a b : s.Point k} {i : ℕ} (h : s.z a i = s.z b i) :
    s.x i a.1 = s.x i b.1 ∧ s.bit a i = s.bit b i :=
  s.no_carry (by have := s.x_lt i a.1; omega) (by have := s.x_lt i b.1; omega) h

lemma z_inj {a b : s.Point k} (ha : a ∈ s.pool k) (hb : b ∈ s.pool k)
    (he : ∀ i < k, s.z a i = s.z b i) : a = b := by
  apply Prod.ext
  · exact s.shell_inj (mem_product.mp ha).1 (mem_product.mp hb).1
      (fun i hi => (s.z_split (he i hi)).1)
  · funext i
    apply Fin.ext
    simpa [bit] using (s.z_split (he i i.isLt)).2

def Low (u v : s.Link k l) :=
  ∀ i < l, s.z u.1 i + s.z u.2 i = s.z v.1 i + s.z v.2 i

lemma low_split {u v : s.Link k l} (h : s.Low u v) (i : ℕ) (hi : i < l) :
    s.x i u.1.1 + s.x i u.2.1 = s.x i v.1.1 + s.x i v.2.1 ∧
    s.bit u.1 i + s.bit u.2 i = s.bit v.1 i + s.bit v.2 i := by
  apply s.no_carry
  · exact by have := s.x_lt i u.1.1; have := s.x_lt i u.2.1; omega
  · exact by have := s.x_lt i v.1.1; have := s.x_lt i v.2.1; omega
  · have he := h i hi
    unfold z at he
    linarith only [he]

lemma align_low {u v : s.Link k l} (h : s.Low u v) :
    s.aligned l u.1.1 u.2.1 v.1.1 v.2.1 := fun i hi => (s.low_split h i hi).1

lemma mem_pool {a : s.Point k} : a ∈ s.pool k ↔ a.1 ∈ s.shell k := by simp [pool]
lemma mem_links {u : s.Link k l} : u ∈ s.links k l ↔
    u.1.1 ∈ s.shell k ∧ u.2.1 ∈ s.shell l := by simp [links,pool]

lemma word_card (k : ℕ) : Fintype.card (s.Word k) = s.T^k := by simp [Word]

lemma links_bound (k l : ℕ) : (s.links k l).card ≤ 2^(s.e*(k+l))*s.T^(k+l) := by
  simp only [links,pool,card_product,card_univ,s.word_card]
  have he : 2^(s.e*(k+l)) = s.P k*s.P l := by rw [mul_add,pow_add,P,P]
  rw [he,pow_add]
  calc
    _ ≤ (s.P k*s.T^k)*(s.P l*s.T^l) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (s.shell_size k)) (Nat.mul_le_mul_right _ (s.shell_size l))
    _ = _ := by ring

end Erdos749.Tagged.Scheme
