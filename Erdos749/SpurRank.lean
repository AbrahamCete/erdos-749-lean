import Erdos749.SpurOctaves

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

/-! Each predecessor t of n must lie in one of h backward windows
of bounded ratio, except at distances strictly below c. -/

def Ranked (I : Finset ℕ) (c M h : ℕ) :=
  ∀ n ∈ I, ∃ S : Finset ℕ, S.card ≤ h ∧
    ∀ t ∈ I, t < n → c ≤ n-t → ∃ z ∈ S, z ≤ M*(n-t) ∧ n-t ≤ 8*z

lemma Ranked.mono (hI : Ranked I c M h) (hs : J ⊆ I) : Ranked J c M h := by
  intro n hn
  obtain ⟨S,hS,he⟩ := hI n (hs hn)
  exact ⟨S,hS,fun t ht => he t (hs ht)⟩

def Span (I : Finset ℕ) (w : ℕ) := ∀ n ∈ I, ∀ t ∈ I, n-t < w

lemma Span.mono (hi : Span I w) (hs : J ⊆ I) (hw : w ≤ v) : Span J v :=
  fun n hn t ht => (hi n (hs hn) t (hs ht)).trans_le hw

/-- In a short interval far to the right of a single anchor, one of
the radii is already spent. This works separately at every endpoint. -/
lemma Ranked.spend (hI : Ranked I c M (h+1)) (hM : 0 < M) (ha : a ∈ I)
    (hj : J ⊆ I) (hw : Span J w) (hc : 0 < c) (hb : c ≤ 8*M*w)
    (hfar : ∀ n ∈ J, 8*M*w ≤ n-a) : Ranked J c M h := by
  intro n hn
  obtain ⟨S,hS,he⟩ := hI n (hj hn)
  have hh := hfar n hn
  obtain ⟨z,hz,_,hl⟩ := he a ha (by omega) (by omega)
  refine ⟨S.erase z,by rw [card_erase_of_mem hz];omega,?_⟩
  intro t ht ht' hd
  obtain ⟨y,hy,hy',hk⟩ := he t (hj ht) ht' hd
  refine ⟨y,mem_erase.mpr ⟨?_,hy⟩,hy',hk⟩
  have hm := Nat.mul_lt_mul_of_pos_left (hw n hn t ht) hM
  rw [mul_assoc] at hh
  omega

def Link (F : Finset ℕ) (n t M d : ℕ) :=
  ∃ r, n-t ≤ r ∧ r ≤ M*(n-t) ∧ r ≤ n ∧ ¬ Free F n 2 d r

def Anchored (A : ℕ → Finset ℕ) (I : Finset ℕ) (M d : ℕ) :=
  ∀ n ∈ I, ∀ t ∈ I, t < n → Link (A n) n t M d

lemma Profile.link (hp : Profile F n b S) (hl : Link F n t M d) (hd : 2*(b+d+2) ≤ n-t) :
    ∃ z ∈ S, z ≤ M*(n-t) ∧ n-t ≤ 8*z := by
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := hl
  have hh : 2^(r-d)*labels F r ≤ 2^n :=
    (Nat.mul_le_mul_left _ (le_of_not_gt (mt free_iff.mpr h₄))).trans_eq
      (by rw [← pow_add];congr 1;omega)
  obtain ⟨s,hs,hs',hv⟩ := hp _ _ (by omega) hh
  exact ⟨s,hs,by omega,by omega⟩

variable {X : ℕ → Finset ℕ}

theorem Anchored.ranked (hl : Anchored X I M d)
    (ha : ∀ n ∈ I, ∃ S, S.card ≤ h ∧ Profile (X n) n b S) :
    Ranked I (2*(b+d+2)) M h := by
  intro n hn
  obtain ⟨S,hs,hS⟩ := ha n hn
  exact ⟨S,hs,fun t ht ht' => hS.link (hl _ hn _ ht ht')⟩

end Erdos749.Spur
