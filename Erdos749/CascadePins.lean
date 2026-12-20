import Erdos749.CascadeGroups

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

open Function (update update_self update_of_ne)

namespace Level
variable (d : Level) {p k l loss toll cap : ℕ} {R : Row p}
    {X : Book} {s : State} {τ σ : Deal} {x : Link}

def charge (s : State) (R : Row p) (X : Book) (k l : ℕ) (τ : Deal) (x : Link) :=
  if d.Ret X τ k l x then mass R X s.g (power s.w k l) k l (d.tails τ k l x) else 0

def up (k : ℕ) (x : Link) := d.key k x.1
def down (l : ℕ) (x : Link) := d.key l x.2

lemma diff (hl : l < k) : d.down l x ≠ d.up k x := by
  intro he
  exact hl.ne (congrArg Prod.fst he)

lemma same_charge (s : State) (R : Row p) (X : Book) (k l : ℕ)
    (hu : τ (d.up k x) = σ (d.up k x)) (hv : τ (d.down l x) = σ (d.down l x)) :
    d.charge s R X k l τ x = d.charge s R X k l σ x := by
  unfold up at hu
  unfold down at hv
  simp only [charge,Ret,Kept,tails,tail,hu,hv]
  congr 1

def replace (k l : ℕ) (τ : Deal) (x : Link) (a : Link) :=
  update (update τ (d.up k x) a.1) (d.down l x) a.2

lemma pins {α : Type} (V : Finset α) (f : α → Deal) (k l) (x : Link)
    (hf : ∀ a ∈ V, ∀ b ∈ V, f a (d.up k x) = f b (d.up k x) →
      f a (d.down l x) = f b (d.down l x) → a = b)
    (s : State) (R : Row p) (X : Book) (T : Finset Link)
    (ht : ∀ a ∈ V, d.Ret X (f a) k l x → d.tails (f a) k l x ∈ T) :
    (∑ a ∈ V, d.charge s R X k l (f a) x) ≤
      ∑ y ∈ T, mass R X s.g (power s.w k l) k l y := by
  classical
  simp only [charge, ← sum_filter]
  apply sum_le_sum_of_injOn (fun a => d.tails (f a) k l x) _ _ (fun _ _ => le_rfl)
    (fun _ _ _ => Nat.zero_le _)
  · intro a ha b hb he
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    obtain ⟨hb,hv⟩ := mem_filter.mp hb
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact hf _ ha _ hb (d.tail_key hu.1 hv.1 h₁) (d.tail_key hu.2 hv.2 h₂)
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact ht _ (mem_filter.mp ha).1 (mem_filter.mp ha).2

lemma both (h : Stock s R X d.r d.b loss toll cap) (hkl : Mixed s k l) (τ : Deal) (x : Link) :
    (∑ a ∈ d.slots (d.up k x) ×ˢ d.slots (d.down l x),
      d.charge s R X k l (d.replace k l τ x a) x) ≤ 2^(d.r*(k+l)+toll*k) := by
  refine le_trans (d.pins _ _ _ _ _ ?_ _ _ _ _ (fun _ _ hr => d.tails_mem hr)) (h.full hkl)
  intro a _ b _ he hf
  simp only [replace,update_self,update_of_ne (Ne.symm (d.diff (x := x) hkl.2.1))] at he hf
  exact Prod.ext he hf

lemma once (h : Stock s R X d.r d.b loss toll cap) (hkl : Mixed s k l) (τ : Deal) (x : Link) :
    (∑ u ∈ d.slots (d.up k x), d.charge s R X k l (update τ (d.up k x) u) x) ≤
      2^(d.r*k+toll*k) := by
  have he (u) : update τ (d.up k x) u (d.key l x.2) = τ (d.key l x.2) :=
    update_of_ne (d.diff (x := x) hkl.2.1) _ _
  have ht (u) : d.tail (update τ (d.up k x) u) l x.2 = d.tail τ l x.2 := by
    rw [tail,he]; rfl
  by_cases hv : d.tail τ l x.2 ∈ X l
  · let T := X k ×ˢ ({d.tail τ l x.2} : Finset Word)
    apply le_trans (d.pins _ (fun u => update τ (d.up k x) u) k l x ?_ s R X T ?_)
    · rw [sum_product,← add_mul]
      simp only [sum_singleton]
      exact h.cost k l hkl _ hv
    · intro a _ b _ hh _
      simpa only [update_self] using hh
    · intro a _ hh
      exact mem_product.mpr ⟨hh.1.1,mem_singleton.mpr (ht _)⟩
  · have hh (u) : ¬d.Ret X (update τ (d.up k x) u) k l x := by
      intro hn
      exact hv ((ht u) ▸ hn.2.1)
    simp [charge,hh]

end Level

end Erdos749.Cascade
