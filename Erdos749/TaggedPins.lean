import Erdos749.TaggedMoment

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! The second randomization. Choose one word for every (shell, prime)
independently. Different shells use different coordinates even when
the same numerical prime is available on both sides. -/

lemma pins {I X V : Type} [Fintype I] [Fintype X] [Fintype V] [DecidableEq X]
    (S : Finset (X → V)) {f : I → X} (hf : Function.Injective f)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ i, a (f i) = b (f i)) :
    S.card * (Fintype.card V)^(Fintype.card I) ≤ Fintype.card (X → V) := by
  let F (d : ↥S × (I → V)) := Function.extend f d.2 d.1.val
  have hi : Function.Injective F := by
    rintro ⟨a,u⟩ ⟨b,v⟩ he
    change Function.extend f u a.val = Function.extend f v b.val at he
    refine Prod.ext (Subtype.ext ?_) ?_
    · change a.val = b.val
      funext x
      by_cases hx : ∃ i, f i = x
      · obtain ⟨i,rfl⟩ := hx
        exact h _ a.property _ b.property i
      · simpa only [Function.extend,dite_eq_right hx] using congrFun he x
    · change u = v
      funext i
      simpa only [hf.extend_apply] using congrFun he (f i)
  simpa using Fintype.card_le_of_injective _ hi

variable (s : Scheme) {k l N : ℕ}

abbrev Address := ℕ × ℕ × ℕ
abbrev Assignment := Address → Fin s.T
def slots (N : ℕ) := range (N+1) ×ˢ range (s.P N+1) ×ˢ range N
abbrev Schedule (N : ℕ) := ↥(s.slots N) → Fin s.T
def fill (d : s.Schedule N) : s.Assignment :=
  fun x => if h : x ∈ s.slots N then d ⟨x,h⟩ else ⟨0,s.T_pos⟩

def Chosen (d : s.Assignment) (a : s.Point k) := ∀ i : Fin k, d (k,a.1,i) = a.2 i
def Paired (d : s.Assignment) (u : s.Link k l) := s.Chosen d u.1 ∧ s.Chosen d u.2

abbrev Batch (k l : ℕ) := Fin (s.g+1) → s.Link k l
def Clean (F : s.Batch k l) :=
  Function.Injective (fun i => (F i).1.1) ∧ Function.Injective (fun i => (F i).2.1)

abbrev Pin (k l : ℕ) := (Fin (s.g+1) × Fin k) ⊕ (Fin (s.g+1) × Fin l)
def whereAt (F : s.Batch k l) : s.Pin k l → Address
  | .inl (j,i) => (k,(F j).1.1,i)
  | .inr (j,i) => (l,(F j).2.1,i)

lemma chosen_unique {d : s.Assignment} {a b : s.Point k}
    (ha : s.Chosen d a) (hb : s.Chosen d b) (he : a.1 = b.1) : a = b := by
  apply Prod.ext he
  funext i
  rw [← ha,← hb,he]

lemma whereAt_inj {F : s.Batch k l} (hl : l < k) (hc : s.Clean F) :
    Function.Injective (s.whereAt F) := by
  rintro (⟨a,i⟩|⟨a,i⟩) (⟨b,r⟩|⟨b,r⟩) he <;> simp only [whereAt,Prod.mk.injEq,true_and] at he
  · have := hc.1 he.1
    have := Fin.ext he.2
    congr 2
  · exact (hl.ne' he.1).elim
  · exact (hl.ne he.1).elim
  · have := hc.2 he.1
    have := Fin.ext he.2
    congr 2

lemma slot {a : s.Point k} (ha : a ∈ s.pool k) (hk : k ≤ N) (i : Fin k) :
    (k,a.1,i.val) ∈ s.slots N := by
  have he := (s.selected k).size _ (s.mem_pool.mp ha)
  have hh : s.P k ≤ s.P N := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk)
  simp only [slots,mem_product,mem_range]
  omega

lemma batch_cost {F : s.Batch k l} (hl : l < k) (hN : k ≤ N)
    (hc : s.Clean F) (hm : ∀ j, F j ∈ s.links k l) :
    ((univ : Finset (s.Schedule N)).filter fun d => ∀ j, s.Paired (s.fill d) (F j)).card *
      s.T^((k+l)*(s.g+1)) ≤ Fintype.card (s.Schedule N) := by
  have hs : ∀ i, s.whereAt F i ∈ s.slots N := by
    rintro (⟨a,i⟩|⟨a,i⟩)
    · exact s.slot (mem_product.mp (hm a)).1 hN i
    · exact s.slot (mem_product.mp (hm a)).2 (hl.le.trans hN) i
  let f (i) : ↥(s.slots N) := ⟨s.whereAt F i,hs i⟩
  have hi : Function.Injective f :=
    fun _ _ he => s.whereAt_inj hl hc (congrArg Subtype.val he)
  have he : Fintype.card (s.Pin k l) = (k+l)*(s.g+1) := by
    simp only [Pin,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [← he]
  conv_lhs => rhs; lhs; rw [← Fintype.card_fin s.T]
  apply pins _ hi
  intro a ha b hb i
  have hh : s.fill a (s.whereAt F i) = s.fill b (s.whereAt F i) := by
    have ha := (mem_filter.mp ha).2
    have hb := (mem_filter.mp hb).2
    rcases i with ⟨j,r⟩|⟨j,r⟩
    · exact ((ha j).1 r).trans ((hb j).1 r).symm
    · exact ((ha j).2 r).trans ((hb j).2 r).symm
  simpa only [fill,dite_eq_left (hs i)] using hh

end Erdos749.Tagged.Scheme
