import Erdos749.PartnerChoose

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {W : Finset (Set ℕ)}
variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

structure valid (W : Finset (Set ℕ)) (F : Finset ℕ) (g k : ℕ) : Prop where
  separate : ∀ D ∈ W, ∀ x ∈ F, x ∉ D
  own : ∀ n, count F n ≤ g
  mixed : ∀ D ∈ W, ∀ n, level D F n ≤ k

structure growing (W : Finset (Set ℕ)) (F : Finset ℕ) (g k y z r L i : ℕ) : Prop
    extends valid W F g k where
  loc : F ⊆ range (2*L^2)
  size : F.card ≤ r+i
  self : (∑ n ∈ band L, power F y n) ≤ 3*L^2 + i*(100*y*r)
  cost : ∀ D ∈ W, ∀ T, (∑ n ∈ T, wealth D F z n) ≤ (r+i)*z^(k+1)

lemma growing.step (h : room p (W.card*c) (W.card*d) g k y z r L) (hd : ∀ D ∈ W, economy D p d)
    (hs : ∀ D ∈ W, sparse D c) (hr : 0 < r) (hz : 0 < z)
    (hf : growing W F g k y z r L i) (hi : i < r) :
    ∃ G : Finset ℕ, F ⊆ G ∧ (∀ x ∈ G, x < L^2 → x ∈ F) ∧ G.card = F.card+1 ∧ growing W G g k y z r L (i+1) := by
  have hw (D) (hD : D ∈ W) (T) : (∑ n ∈ T, wealth D F z n) ≤ 2*z^(k+1)*r :=
    (hf.cost D hD T).trans ((Nat.mul_le_mul_right _ (by omega : r+i ≤ 2*r)).trans_eq (by ring))
  have hu : (∑ n ∈ band L, power F y n) ≤ 4*L^2 := by
    refine hf.self.trans ?_
    have he := Nat.mul_le_mul_right (100*y*r) hi.le
    nlinarith only [he,h.step]
  have ht := hf.size.trans (show r+i ≤ 2*r by omega)
  obtain ⟨x,hl,hh,hd',hx,hb,he⟩ := choose h hd hs hr hz hf.loc ht hw hu
  refine ⟨insert x F,subset_insert _ _,?_,card_insert_of_notMem hx,
    ⟨⟨?_,count_cap hl hh hf.loc hf.own h.self hb,?_⟩,?_,?_,?_,?_⟩⟩
  · intro b hb h
    rcases mem_insert.mp hb with rfl|hb
    · omega
    · exact hb
  · intro D hD a ha
    rcases mem_insert.mp ha with h|h
    · exact h ▸ hd' D hD
    · exact hf.separate D hD _ h
  · intro D hD n
    exact level_cap hx h.cap (hf.mixed D hD n) (by simpa using he D hD {n})
  · exact insert_subset (mem_range.mpr hh) hf.loc
  · rw [card_insert_of_notMem hx]
    have := hf.size
    omega
  · exact (power_sum hb).trans ((Nat.add_le_add_right hf.self _).trans_eq (by ring))
  · intro D hD T
    simp only [wealth_insert hx,sum_add_distrib]
    exact (Nat.add_le_add (hf.cost D hD T) (he D hD T).le).trans_eq (by ring)

lemma growing.more (h : room p (W.card*c) (W.card*d) g k y z r L) (hd : ∀ D ∈ W, economy D p d)
    (hs : ∀ D ∈ W, sparse D c) (hr : 0 < r) (hz : 0 < z)
    (hf : growing W F g k y z r L 0) (hi : i ≤ r) :
    ∃ G : Finset ℕ, F ⊆ G ∧ (∀ x ∈ G, x < L^2 → x ∈ F) ∧ G.card = F.card+i ∧ growing W G g k y z r L i := by
  induction i with
  | zero => exact ⟨F,Subset.rfl,fun _ ha _ => ha,rfl,hf⟩
  | succ i ih =>
    obtain ⟨G,hu,h₀,hh,hG⟩ := ih (by omega)
    obtain ⟨T,ht,h₁,he,hT⟩ := growing.step h hd hs hr hz hG hi
    exact ⟨T,hu.trans ht,fun a ha hl => h₀ a (h₁ a ha hl) hl,by omega,hT⟩

end Erdos749.Trap.Partner
