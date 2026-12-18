import Erdos749.TrapShape

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
Separated translates. At a given target the old-old, old-new, and
new-new bands do not compete. In particular four, not six, suffices.
-/

lemma separated (hc : 4 ≤ c) (hf : ∀ x ∈ F, x < w)
    (hg : ∀ x ∈ G, 3*w ≤ x ∧ x < 4*w) (ha : ∀ n, ways F F n ≤ c)
    (hb : ∀ n, ways G G n ≤ 2) (hm : ∀ n, ways F G n ≤ 2) (n : ℕ) :
    ways (F ∪ G) (F ∪ G) n ≤ c := by
  refine (ways_union_left _ _ _ _).trans ((Nat.add_le_add (ways_union _ _ _ _)
    (ways_union _ _ _ _)).trans ?_)
  rw [ways_comm G F]
  have h₁ : 2*w ≤ n → ways F F n = 0 :=
    fun h => ways_zero (fun _ hx _ hy => by have := hf _ hx; have := hf _ hy; omega)
  have h₂ : n < 3*w ∨ 5*w ≤ n → ways F G n = 0 :=
    fun h => ways_zero (fun _ hx _ hy => by have := hf _ hx; have := hg _ hy; omega)
  have h₃ : n < 6*w → ways G G n = 0 :=
    fun h => ways_zero (fun _ hx _ hy => by have := hg _ hx; have := hg _ hy; omega)
  specialize ha n
  specialize hb n
  specialize hm n
  omega

def room (R : ℕ → Prop) := ∀ M : ℕ, ∃ w ≥ M, ∀ y, 2*w < y → y < 4*w → R y

structure Prepared (R : ℕ → Prop) (c : ℕ) (F : Finset ℕ) : Prop where
  orient : oriented R F
  cap : ∀ n, ways F F n ≤ c

def hosts (D : Set ℕ) (T : Finset ℕ) := ∃ n : ℕ, ∀ x ∈ T, x ≤ n ∧ n-x ∈ D

lemma hosts.mono (h : hosts A T) (hu : A ⊆ B) : hosts B T := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun _ hx => ⟨(hn _ hx).1,hu (hn _ hx).2⟩⟩

lemma bound (F : Finset ℕ) : ∃ w, ∀ x ∈ F, x < w :=
  ⟨F.sup id + 1,fun _ h => Nat.lt_succ_of_le (le_sup (f := id) h)⟩

lemma Prepared.position (hr : room R) (hc : 4 ≤ c) (hf : Prepared R c F)
    (N : ℕ) (ht : pattern R T) :
    ∃ n w : ℕ, N ≤ w ∧ (∀ x ∈ F, x < w) ∧ (∀ x ∈ T, x ≤ n) ∧
      (∀ y ∈ reflected T n, 3*w ≤ y ∧ y < 4*w) ∧ Prepared R c (F ∪ reflected T n) := by
  obtain ⟨L,hl⟩ := bound F
  obtain ⟨M,hm⟩ := bound T
  obtain ⟨w,hw,hh⟩ := hr (L+M+N+1)
  let n := 3*w+M
  let V := reflected T n
  have ht' : ∀ x ∈ T, x ≤ n := fun _ h => by have := hm _ h; dsimp [n]; omega
  have h₁ : ∀ x ∈ F, x < w := fun _ h => by have := hl _ h; omega
  have h₂ : ∀ y ∈ V, 3*w ≤ y ∧ y < 4*w := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := hm _ hx
    dsimp [n]
    omega
  have h₃ : ∀ x ∈ (F : Set ℕ), ∀ y ∈ (V : Set ℕ), x < y ∧ R (y-x) := by
    intro x hx y hy
    have := h₁ _ hx
    have := h₂ _ hy
    exact ⟨by omega,hh _ (by omega) (by omega)⟩
  have hu := reflected_rises ht ht'
  refine ⟨n,w,by omega,h₁,ht',h₂,?_,?_⟩
  · rw [coe_union]
    exact hf.orient.join hu h₃
  · exact separated hc h₁ h₂ hf.cap hu.cap.finite (hf.orient.reflect ht ht').finite

lemma Prepared.more (hr : room R) (hc : 4 ≤ c) (hf : Prepared R c F)
    (N : ℕ) (ht : pattern R T) :
    ∃ G : Finset ℕ, F ⊆ G ∧ (∀ x ∈ G, x < N → x ∈ F) ∧ Prepared R c G ∧ hosts G T := by
  obtain ⟨n,w,hw,_,ht',h₂,hg⟩ := position hr hc hf N ht
  refine ⟨_,subset_union_left,?_,hg,n,?_⟩
  · intro x hx h'
    exact (mem_union.mp hx).resolve_right (fun h => by have := h₂ _ h; omega)
  · exact fun _ hx => ⟨ht' _ hx,mem_union_right _ (mem_image_of_mem _ hx)⟩

lemma Prepared.batch_from (hr : room R) (hc : 4 ≤ c) (hf : Prepared R c F)
    (N : ℕ) (P : Finset (Finset ℕ)) :
    ∃ G : Finset ℕ, F ⊆ G ∧ (∀ x ∈ G, x < N → x ∈ F) ∧ Prepared R c G ∧
      ∀ T ∈ P, pattern R T → hosts G T := by
  induction P using Finset.induction_on with
  | empty => exact ⟨F,Subset.rfl,fun _ h _ => h,hf,by simp⟩
  | @insert T P _ ih =>
    obtain ⟨G,hg,hg',hu,hv⟩ := ih
    by_cases h : pattern R T
    · obtain ⟨Z,hz,hz',hw,ht⟩ := more hr hc hu N h
      refine ⟨Z,hg.trans hz,fun _ hx h' => hg' _ (hz' _ hx h') h',hw,?_⟩
      intro U he hp
      rcases mem_insert.mp he with rfl|hs
      · exact ht
      · exact (hv _ hs hp).mono hz
    · refine ⟨G,hg,hg',hu,?_⟩
      intro U he hp
      rcases mem_insert.mp he with rfl|hs
      · exact (h hp).elim
      · exact hv _ hs hp

lemma Prepared.batch (hr : room R) (hc : 4 ≤ c) (hf : Prepared R c F)
    (P : Finset (Finset ℕ)) :
    ∃ G : Finset ℕ, F ⊆ G ∧ Prepared R c G ∧ ∀ T ∈ P, pattern R T → hosts G T := by
  obtain ⟨G,hg,_,hu,hv⟩ := batch_from hr hc hf 0 P
  exact ⟨G,hg,hu,hv⟩

end Erdos749.Trap
