import Erdos749.SoundPack

/-! All folded widths use the same Bernoulli experiment, including
the suffix widths and the complete outgoing plate. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}

abbrev Letter (I : Type) := ℕ × I × ℕ
abbrev WordSet (I : Type) := Finset (Letter I)

def stockade (L : Finset I) (h : ℕ) : WordSet I :=
  ((range (h+1) ×ˢ (L ×ˢ range (2^h)))).filter fun z => z.2.2 < 2^z.1

def tape (v m : ℕ) (i : I) := (range m).image fun b => (v,i,b)
def slice (S : WordSet I) (v m : ℕ) (i : I) := (range m).filter fun b => (v,i,b) ∈ S

def pitch (a v : ℕ) : ℝ := a / (2:ℝ)^(v/2)
def freq (a v : ℕ) : ℝ := min 1 (pitch a v)

def toss (L : Finset I) (a h : ℕ) : Draw (Letter I) :=
  ⟨stockade L h,fun z => freq a z.1,fun _ => by unfold freq pitch; positivity,
    fun _ => min_le_left ..⟩

variable {L : Finset I} {S : WordSet I}

@[simp] lemma mem_stockade {x : ℕ} :
    (v,i,x) ∈ stockade L h ↔ v ≤ h ∧ i ∈ L ∧ x < 2^v := by
  simp only [stockade,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
    fun ⟨hv,hi,hx⟩ => ⟨⟨hv,hi,hx.trans_le (Nat.pow_le_pow_right (by decide) hv)⟩,hx⟩⟩

@[simp] lemma mem_slice {x : ℕ} :
    x ∈ slice S v m i ↔ x < m ∧ (v,i,x) ∈ S := by simp [slice]

@[simp] lemma mem_tape {z : Letter I} :
    z ∈ tape v m i ↔ z.1=v ∧ z.2.1=i ∧ z.2.2<m := by
  rcases z with ⟨u,j,b⟩
  simp [tape,and_comm,and_left_comm,and_assoc,eq_comm]

lemma card_tape (v m : ℕ) (i : I) : #(tape v m i) = m := by
  rw [tape,card_image_of_injective,card_range]
  exact fun _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2

lemma tape_inter (S : WordSet I) (v m : ℕ) (i : I) :
    #(S ∩ tape v m i) = #(slice S v m i) := by
  have he : S ∩ tape v m i = (slice S v m i).image fun b => (v,i,b) := by
    ext ⟨u,j,b⟩
    simp only [mem_inter,mem_tape,mem_image,mem_slice,Prod.mk.injEq]
    grind
  rw [he,card_image_of_injective]
  exact fun _ _ hf => (Prod.mk.inj (Prod.mk.inj hf).2).2

lemma on_tape (hv : v ≤ h) (hm : m ≤ 2^v) (hi : i ∈ L) :
    tape v m i ⊆ (toss L a h).pool := by
  rintro ⟨u,j,b⟩ hx
  obtain ⟨rfl,rfl,hb⟩ : u=v ∧ j=i ∧ b<m := mem_tape.mp hx
  exact mem_stockade.mpr ⟨hv,hi,hb.trans_le hm⟩

lemma on_rate {z : Letter I} (hz : z ∈ tape v m i) (a h : ℕ) (L : Finset I) :
    (toss L a h).p z = freq a v := by simp only [toss,(mem_tape.mp hz).1]

lemma pitch_nn (a v : ℕ) : 0 ≤ pitch a v := by unfold pitch; positivity

lemma pitch_le (a : ℕ) (hu : v ≤ u) : pitch a u ≤ pitch a v :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right hu))

lemma prob_le (a v : ℕ) : freq a v ≤ pitch a v := min_le_right ..

lemma low_rate (ha : 2^(v/2) ≤ a) : freq a v = 1 := by
  apply min_eq_left
  rw [pitch,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast ha

lemma full_tape (hv : v ≤ h) (hm : m ≤ 2^v) (hi : i ∈ L) (ha : 2^(v/2) ≤ a) :
    Safe (toss L a h) (fun S => slice S v m i = range m) 0 := by
  have hh : ∀ x ∈ tape v m i, (toss L a h).p x = 1 :=
    fun _ hx => (on_rate hx a h L).trans (low_rate ha)
  apply (Safe.pure (on_tape hv hm hi) hh).weaken
  intro S _ hs
  exact filter_true_of_mem fun b hb => hs (mem_image_of_mem _ hb)

lemma size_slice (hv : v ≤ h) (hm : m ≤ 2^v) (hi : i ∈ L) (a b : ℕ) :
    Safe (toss L a h)
      (fun S => #(slice S v m i) ≤ b + 6*a*2^(v/2)) (exp (-b)) := by
  have hh : ∀ x ∈ tape v m i, (toss L a h).p x ≤ pitch a v :=
    fun _ hx => (on_rate hx a h L).le.trans (prob_le a v)
  apply (Safe.single (on_tape hv hm hi) hh b).weaken
  intro S _ hs
  rw [card_tape,tape_inter S v m i] at hs
  have hm' : (m:ℝ) ≤ 2 * (2:ℝ)^(v/2) * (2:ℝ)^(v/2) := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    exact_mod_cast hm.trans (Nat.pow_le_pow_right (by decide) (by omega : v≤v/2+v/2+1))
  have hs' := mul_le_mul_of_nonneg_right hm' (pitch_nn a v)
  have he : (#(slice S v m i) : ℝ) ≤ b + 6*(a:ℝ)*2^(v/2) := by
    refine hs.trans (add_le_add_right ((mul_le_mul_of_nonneg_left hs'
      (by norm_num : (0:ℝ) ≤ 3)).trans (le_of_eq ?_)) _)
    rw [pitch]
    field_simp
    ring
  exact_mod_cast he

end Erdos749.Sound
