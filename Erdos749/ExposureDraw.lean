import Erdos749.MarkedLaw

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Positive normalized expectations, with explicit support predicates.
All laws constructed below have finite support. Bind permits several
layers of conditioning without quotienting by zero-probability events. -/

variable {α β : Type}

structure Draw (α : Type) where
  E : (α → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ E f
  unit : E (fun _ => 1) = 1

namespace Draw

variable (v : Draw α)

def On (P : α → Prop) : Prop := ∀ f : α → ℝ, (∀ x, P x → 0 ≤ f x) → 0 ≤ v.E f

def point (x : α) : Draw α where
  E := LinearMap.proj x
  pos _ h := h x
  unit := rfl

def weighted (S : Finset α) (w : α → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hs : ∑ x ∈ S, w x = 1) : Draw α where
  E :=
    { toFun := fun f => ∑ x ∈ S, w x * f x
      map_add' := by intros; simp only [Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  pos _ h := sum_nonneg fun x hx => mul_nonneg (hw x hx) (h x)
  unit := by simp [hs]

def coin (b : Coin) (S : Finset ℕ) :=
  weighted S.powerset (b.wt S) (fun _ _ => b.wt_pos _ _) (b.wt_sum S)

def bind (k : α → Draw β) : Draw β where
  E :=
    { toFun := fun f => v.E fun x => (k x).E f
      map_add' := by intro f g; simp only [map_add,← Pi.add_def]
      map_smul' := by
        intro c f
        simp only [map_smul,RingHom.id_apply,← Pi.smul_def] }
  pos _ h := v.pos _ fun x => (k x).pos _ h
  unit := by simp [unit]

def map (f : α → β) : Draw β := v.bind fun x => point (f x)

lemma bind_E (k : α → Draw β) (f : β → ℝ) :
    (v.bind k).E f = v.E fun x => (k x).E f := rfl

lemma map_E (g : α → β) (f : β → ℝ) : (v.map g).E f = v.E fun x => f (g x) := rfl

lemma weighted_E (S : Finset α) (w : α → ℝ) (hw hs) (f : α → ℝ) :
    (weighted S w hw hs).E f = ∑ x ∈ S, w x * f x := rfl

lemma coin_E (b : Coin) (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    (coin b S).E f = b.E S f := rfl

lemma scale (c : ℝ) (f : α → ℝ) : v.E (fun x => c * f x) = c * v.E f :=
  map_smul v.E c f

lemma scale_r (f : α → ℝ) (c : ℝ) : v.E (fun x => f x * c) = v.E f * c := by
  simp only [mul_comm _ c,v.scale]

lemma const (c : ℝ) : v.E (fun _ => c) = c := by
  simpa only [mul_one,v.unit] using v.scale c (fun _ => 1)

lemma sum_E (S : Finset β) (f : β → α → ℝ) :
    v.E (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, v.E (f i) := by
  simpa only [show (∑ i ∈ S, f i) = (fun x => ∑ i ∈ S, f i x) by ext; simp]
    using map_sum v.E f S

variable {v} {P P' : α → Prop} {Q : β → Prop}

lemma on_weighted (S : Finset α) (w : α → ℝ) (hw hs)
    (h : ∀ x ∈ S, P x) : (weighted S w hw hs).On P :=
  fun _ hf => sum_nonneg fun x hx => mul_nonneg (hw x hx) (hf x (h x hx))

lemma on_coin (b : Coin) (S : Finset ℕ) : (coin b S).On (· ⊆ S) :=
  on_weighted _ _ _ _ fun _ hx => mem_powerset.mp hx

lemma On.bind {k : α → Draw β} (hv : v.On P) (h : ∀ x, P x → (k x).On Q) :
    (v.bind k).On Q := fun f hf => hv _ fun _ hx => h _ hx f hf

lemma On.map {g : α → β} (hv : v.On P) (h : ∀ x, P x → Q (g x)) :
    (v.map g).On Q := fun _ hf => hv _ fun _ hx => hf _ (h _ hx)

lemma On.weaken (hv : v.On P) (h : ∀ x, P x → P' x) : v.On P' :=
  fun f hf => hv f fun _ hx => hf _ (h _ hx)

lemma On.mono (hv : v.On P) {f g : α → ℝ} (h : ∀ x, P x → f x ≤ g x) :
    v.E f ≤ v.E g := by
  rw [← sub_nonneg,← map_sub]
  exact hv _ fun x hx => sub_nonneg.mpr (h x hx)

lemma On.congr (hv : v.On P) {f g : α → ℝ} (h : ∀ x, P x → f x = g x) :
    v.E f = v.E g :=
  le_antisymm (hv.mono fun _ hx => (h _ hx).le) (hv.mono fun _ hx => (h _ hx).ge)

lemma On.read (S : Finset α) (hv : v.On (· ∈ S)) (f : α → ℝ) :
    ∑ x ∈ S, v.E (fun y => if y = x then 1 else 0) * f x = v.E f := by
  simp_rw [← v.scale_r]
  rw [← sum_E]
  exact hv.congr fun y hy => by simp [ite_mul,hy]

end Draw

abbrev Bits := Finset ℕ
abbrev Pair := Bits × Bits

def query (A F : Bits) : ℝ := if A ⊆ F then 1 else 0

def matchD (d : ℕ) (b : Coin) (S : Bits) (v : Draw Bits) : Prop :=
  ∀ A ⊆ S, A.card ≤ d → v.E (query A) = ∏ i ∈ A, b.p i

lemma coin_match (d : ℕ) (b : Coin) (S : Bits) : matchD d b S (Draw.coin b S) :=
  fun _ h _ => b.on_prob h

end Erdos749.Moment.Exposure
