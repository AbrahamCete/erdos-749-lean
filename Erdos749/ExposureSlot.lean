import Erdos749.ExposurePair

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Outside the active mask, allow a left endpoint or a right endpoint,
never both. This keeps the intersection count unchanged. -/

variable {S A B : Bits} {g : ℕ} {a b : ℝ} {i : ℕ} {x : Pair}

structure Slot (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  sum : a+b ≤ 1

def single (A B : Bits) (i : ℕ) (a b : ℝ) :=
  if i ∈ A then if i ∈ B then 0 else a else if i ∈ B then b else 1

def both (A B : Bits) (i : ℕ) (a b : ℝ) :=
  (if i ∈ A then a else 1) * (if i ∈ B then b else 1)

def extend (i : ℕ) (a b : ℝ) (h : Slot a b) (x : Pair) : Draw Pair where
  E :=
    { toFun := fun f => a*f (insert i x.1,x.2) + b*f (x.1,insert i x.2) + (1-a-b)*f x
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  pos := fun f hf => add_nonneg
    (add_nonneg (mul_nonneg h.left (hf _)) (mul_nonneg h.right (hf _)))
    (mul_nonneg (by linarith only [h.sum]) (hf _))
  unit := by simp

lemma extend_inter (hx : valid S g x) (hi : i ∉ S) :
    insert i x.1 ∩ x.2 = x.1 ∩ x.2 ∧ x.1 ∩ insert i x.2 = x.1 ∩ x.2 := by
  have ha : insert i x.1 ∩ x.2 = x.1 ∩ x.2 := by
    ext j
    simp only [mem_inter,mem_insert]
    have hn : i ∉ x.2 := fun h => hi (hx.2.1 h)
    grind
  have hb : x.1 ∩ insert i x.2 = x.1 ∩ x.2 := by
    ext j
    simp only [mem_inter,mem_insert]
    have hn : i ∉ x.1 := fun h => hi (hx.1 h)
    grind
  exact ⟨ha,hb⟩

lemma extend_gone (h : Slot a b) (hx : valid S g x) (hi : i ∉ S) :
    (extend i a b h x).E gone = gone x := by
  obtain ⟨ha,hb⟩ := extend_inter hx hi
  change a * gone (insert i x.1,x.2) + b * gone (x.1,insert i x.2) + (1-a-b)*gone x = _
  simp only [gone,ha,hb]
  ring

lemma extend_on (h : Slot a b) (hx : valid S g x) (hi : i ∉ S) :
    (extend i a b h x).On (valid (insert i S) g) := by
  intro f hf
  obtain ⟨ha,hb⟩ := extend_inter hx hi
  have hl := hx.1.trans (subset_insert i _)
  have hr := hx.2.1.trans (subset_insert i _)
  have h₁ : valid (insert i S) g (insert i x.1,x.2) :=
    ⟨insert_subset (mem_insert_self _ _) hl,hr,by rw [ha]; exact hx.2.2⟩
  have h₂ : valid (insert i S) g (x.1,insert i x.2) :=
    ⟨hl,insert_subset (mem_insert_self _ _) hr,by rw [hb]; exact hx.2.2⟩
  exact add_nonneg (add_nonneg (mul_nonneg h.left (hf _ h₁)) (mul_nonneg h.right (hf _ h₂)))
    (mul_nonneg (by linarith only [h.sum] : 0 ≤ 1-a-b) (hf _ ⟨hl,hr,hx.2.2⟩))

lemma ins (i : ℕ) (A F : Bits) : query A (insert i F) = query (A.erase i) F := by
  have he : A ⊆ insert i F ↔ A.erase i ⊆ F := by
    constructor
    · exact fun h _ hu => (mem_insert.mp (h (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
    · intro h j hj
      by_cases hh : j = i
      · exact mem_insert.mpr (.inl hh)
      · exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨hh,hj⟩)))
  simp only [query,he]

lemma absent {F : Bits} (hi : i ∉ F) (A) :
    query A F = (if i ∈ A then 0 else 1)*query (A.erase i) F := by
  by_cases hh : i ∈ A
  · simp [query,hh,show ¬ A ⊆ F from fun h => hi (h hh)]
  · simp [hh]

lemma extend_E (h : Slot a b) (hx : valid S g x) (hi : i ∉ S) (A B : Bits) :
    (extend i a b h x).E (pairQ A B) =
      single A B i a b * pairQ (A.erase i) (B.erase i) x := by
  change a * (query A (insert i x.1) * query B x.2) + b * (query A x.1 * query B (insert i x.2))
    + (1-a-b)*(query A x.1 * query B x.2) = _
  rw [ins,ins,absent (fun h => hi (hx.2.1 h) : i ∉ x.2) B,
    absent (fun h => hi (hx.1 h) : i ∉ x.1) A]
  unfold single pairQ
  split_ifs <;> ring

end Erdos749.Moment.Exposure
