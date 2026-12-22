import Erdos749.LarchPeaks

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Sparse-scale analogue of a digital expansion, with no restriction
on how quickly adjacent pitches can change. Zero is a separate atom. -/

variable {F : Calendar} {j w V : ℕ → ℕ} {S I T₀ : Set ℕ}

structure Spaced (T₀ : Set ℕ) (w j V : ℕ → ℕ) : Prop where
  pos : ∀ a ∈ T₀, 0 < a
  gap : ∀ a, j a ≤ a/5000
  next : ∀ a ∈ T₀, ∀ b ∈ T₀, b < a → b+w b + j a ≤ a
  toll : ∀ a ∈ T₀, Fjord.toll a (j a) ≤ V a

def layer (T₀ : Set ℕ) (w : ℕ → ℕ) (S : Set ℕ) : Set ℕ :=
  {n | n = 0 ∨ ∃ a ∈ T₀, ∃ v ∈ S, v < w a ∧ n = a+v}

def nest (T₀ : Set ℕ) (w : ℕ → ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | d+1 => layer T₀ w (nest T₀ w d)

@[simp] lemma zero_nest (d : ℕ) : 0 ∈ nest T₀ w d := by
  cases d
  · exact Set.mem_singleton _
  exact Or.inl rfl

lemma nest_step (ha : a ∈ T₀) (hv : v ∈ nest T₀ w d) (hw : v < w a) :
    a+v ∈ nest T₀ w (d+1) :=
  Or.inr ⟨a,ha,v,hv,hw,rfl⟩

lemma Spaced.split (h : Spaced T₀ w j V) (hs : 0 ∈ S) (hv : Monotone V)
    (hu : 2 ≤ V 0) :
    ∃ o, Split (layer T₀ w S) S o j ∧
      ∀ n ∈ layer T₀ w S, Fjord.toll (o n) (j (o n)) ≤ V n := by
  have hh (n : ℕ) : ∃ a, a ≤ n ∧ (n ∈ layer T₀ w S →
      (n = 0 ∧ a = 0) ∨ (a ∈ T₀ ∧ n-a ∈ S ∧ n-a < w a)) := by
    by_cases hn : n ∈ layer T₀ w S
    · rcases hn with rfl|⟨a,ha,v,hi,hw,rfl⟩
      · exact ⟨0,le_rfl,fun _ => Or.inl ⟨rfl,rfl⟩⟩
      exact ⟨a,Nat.le_add_right ..,fun _ => Or.inr ⟨ha,by simpa using hi,by simpa using hw⟩⟩
    exact ⟨0,Nat.zero_le _,fun h' => (hn h').elim⟩
  choose o ho hx using hh
  refine ⟨o,⟨ho,h.gap,?_,?_⟩,?_⟩
  · intro n hn
    rcases hx n hn with ⟨rfl,_⟩|⟨_,hs',_⟩
    · simpa using hs
    exact hs'
  · intro n hn i hi hin
    have := ho n
    have := ho i
    rcases hx n hn with ⟨hz,_⟩|⟨h₁,_,h₂⟩
    · right; congr; omega
    rcases hx i hi with ⟨hz,_⟩|⟨h₃,_,h₄⟩
    · have := h.pos _ h₁; have := h.gap (o n); left; omega
    rcases lt_trichotomy (o i) (o n) with hl|he|hg
    · left; have := h.next _ h₁ _ h₃ hl; omega
    · exact Or.inr he
    have := h.next _ h₃ _ h₁ hg
    omega
  · intro n hn
    rcases hx n hn with ⟨hz,he⟩|⟨h₁,_⟩
    · exact (toll_top ..).trans (by rw [he,hz]; exact hu)
    exact (h.toll _ h₁).trans (hv (ho n))

theorem packages (h : Budget C J) (hs : Spaced T₀ w j V)
    (hv : Monotone V) (hu : 2 ≤ V 0) (d : ℕ) :
    ∃ F, Book C J d (nest T₀ w d) V F := by
  induction d with
  | zero => exact start h (by omega)
  | succ d ih =>
    obtain ⟨G,hg⟩ := ih
    obtain ⟨o,hs',ht⟩ := hs.split (zero_nest d) hv hu
    exact extend h hs' hv ht hg

theorem spaced (h : Budget C J) (hs : Spaced T₀ w j V)
    (hv : Monotone V) (hu : 2 ≤ V 0) (d : ℕ) :
    ∃ A : Set ℕ, (∀ t, sumRep A t ≤ 512*(J^(d+1+1)*V (Nat.log 4 t))) ∧
      ∀ n ∈ nest T₀ w d, Full A n := by
  obtain ⟨F,hF⟩ := packages h hs hv hu d
  exact ⟨_,hF.point hv,fun _ hn => hF.fills hn⟩

end Erdos749.Larch
