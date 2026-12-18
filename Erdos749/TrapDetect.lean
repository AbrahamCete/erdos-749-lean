import Erdos749.TrapQuant

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
How many target sums must a finite test inspect? A host that
detects every sufficiently large input cannot itself have a
large cluster: the input could be a translate of that cluster.
-/

def detects (D : Set ℕ) (S : Finset ℕ) (H m k : ℕ) :=
  ∀ T ⊆ range H, m ≤ T.card → ∃ n ∈ S, k ≤ mixed D T n

lemma mixed_slice (ht : T ⊆ range H) (n : ℕ) :
    mixed D T n ≤ (T ∩ conflict D n H).card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    obtain ⟨⟨he,hf⟩,hb⟩ := mem_solutions.mp hp
    have hu : p.2 ∈ T := (mem_box.mp hf).2
    exact mem_inter.mpr ⟨hu,mem_filter.mpr ⟨ht hu,by omega,by
      rw [show n-p.2=p.1 by omega]
      exact (mem_box.mp he).2⟩⟩
  · intro p hp q hq he
    have := (mem_solutions.mp hp).2
    have := (mem_solutions.mp hq).2
    exact Prod.ext (by omega) he

lemma detects.sparse (hd : detects D E H m k)
    (hc : ∀ n, sumRep D n < k) (u : ℕ) : (window D u H).card < m := by
  by_contra! h
  let T := (window D u H).image (fun x => x-u)
  have he : T.card = (window D u H).card := by
    refine card_image_of_injOn ?_
    intro x hx y hy hab
    have := (mem_window.mp hx).1
    have := (mem_window.mp hy).1
    dsimp at hab
    omega
  have ht : T ⊆ range H := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := mem_window.mp ha; omega)
  obtain ⟨n,_,hn⟩ := hd T ht (h.trans_eq he.symm)
  apply (hc (u+n)).not_ge
  rw [← self]
  refine hn.trans ((mixed_slice ht n).trans (mixed_at ?_ ?_))
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨hl,_,hu⟩ := mem_window.mp ha
    rwa [Nat.add_sub_of_le hl]
  · intro x hx
    exact (mem_filter.mp (mem_inter.mp hx).2).2

lemma detects.small (hd : detects D E H m k)
    (hc : ∀ n, sumRep D n < k) (n : ℕ) : (conflict D n H).card ≤ m-1 := by
  have hh : (conflict D n H).card ≤ (window D (n+1-H) H).card := by
    refine card_le_card_of_injOn (fun x => n-x) ?_ ?_
    · intro x hx
      obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
      have := mem_range.mp hx
      exact mem_window.mpr ⟨by dsimp; omega,by dsimp; omega,h₂⟩
    · intro x hx y hy he
      have := (mem_filter.mp hx).2.1
      have := (mem_filter.mp hy).2.1
      dsimp at he
      omega
  have := hd.sparse hc (n+1-H)
  omega

lemma push.detects {L : ℕ} (h : push D L) :
    detects D (Ico (2^L) (reach L)) (width L) (floorSize L + 1) (L+2) := by
  intro T ht hm
  have he : window T 0 (width L) = T := by
    ext x
    simp only [mem_window,zero_le,zero_add,mem_coe,true_and]
    exact and_iff_right_of_imp fun h => mem_range.mp (ht h)
  obtain ⟨n,h₁,h₂,h₃⟩ := h T 0 (by rw [he]; omega)
  exact ⟨n,mem_Ico.mpr ⟨by omega,by omega⟩,h₃⟩

end Erdos749.Trap
