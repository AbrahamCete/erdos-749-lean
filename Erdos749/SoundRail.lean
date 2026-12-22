import Erdos749.SoundAffine

/-! Flatness on all translates of many long progressions. A factor and
a step can vary together; only their menu is fixed in advance. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

variable {p b k m : ℕ}

def run (p k : ℕ) := p / k + 1

def rail (b : ℕ) (a : ZMod p) (w : ℕ) :=
  (range w).image fun t : ℕ => a + (b:ZMod p) * t

def Flat (B : Finset (ZMod p)) (b k : ℕ) :=
  ∀ a, #(B ∩ rail b a (run p k)) * k ≤ 5 * #B

def grating (p : ℕ) (s : ℕ × ℕ) : Finset (Finset (ZMod p)) :=
  (range s.2).image fun i =>
    rail s.1 ((s.1 : ZMod p) * ↑(i * run p s.2)) (2 * run p s.2)

lemma run_cover (p : ℕ) (hk : 0 < k) : p < k * run p k :=
  Nat.lt_mul_div_succ p hk

lemma run_estimate (hk : k ≤ p) : run p k * k ≤ 2*p := by
  rw [run,add_mul,one_mul]
  have := Nat.div_mul_le_self p k
  omega

lemma card_rail (b w : ℕ) (a : ZMod p) : #(rail b a w) ≤ w := by
  unfold rail
  exact card_image_le.trans (card_range _).le

lemma grating_cover [Fact p.Prime] (hb : (b:ZMod p) ≠ 0) (hk : 0 < k)
    (a : ZMod p) : ∃ X ∈ grating p (b,k), rail b a (run p k) ⊆ X := by
  let z := (a / b).val
  let w := run p k
  have hw : 0 < w := Nat.succ_pos _
  have hx : z / w < k := (Nat.div_lt_iff_lt_mul hw).mpr
    ((ZMod.val_lt _).trans (run_cover p hk))
  refine ⟨_,mem_image.mpr ⟨z/w,mem_range.mpr hx,rfl⟩,?_⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have hu : i < w := mem_range.mp hi
  have hj : z%w < w := Nat.mod_lt _ hw
  refine mem_image.mpr ⟨z%w+i,mem_range.mpr (show _ < 2*w by omega),?_⟩
  change (b : ZMod p) * ↑(z / w * w) + ↑b * ↑(z % w + i) = _
  have hz : (b:ZMod p)*z = a := by
    unfold z
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hb]
  rw [← mul_add,← Nat.cast_add,← add_assoc,add_comm (z / w * w),mul_comm (z / w),
    Nat.mod_add_div,Nat.cast_add,mul_add,hz]

lemma grating_bound {X : Finset (ZMod p)} (hk : k ≤ p) (hx : X ∈ grating p (b,k)) :
    #X * k ≤ 4*p := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine (Nat.mul_le_mul_right _ (card_rail ..)).trans ?_
  rw [mul_assoc]
  have := run_estimate hk
  change 2 * (run p k * k) ≤ _
  omega

def menu (p : ℕ) (T : Finset (ℕ × ℕ)) := T.biUnion (grating p)

lemma menu_size {T : Finset (ℕ × ℕ)} (hu : ∀ s ∈ T, s.2 ≤ m) :
    #(menu p T) ≤ #T * m := by
  refine card_biUnion_le.trans ?_
  rw [← Nat.nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun s hs => card_image_le.trans ((card_range _).le.trans (hu s hs))

variable [Fact p.Prime] {T : Finset (ℕ × ℕ)} {B : Finset (ZMod p)}

lemma flat_limit {a : ZMod p × ZMod p} {X : Finset (ZMod p)}
    (hk : k ≤ m) (hm : 0 < m) (hX : #X * k ≤ 4*p)
    (ht : (#(B.image (move a) ∩ X) : ℝ) ≤ #B * mass X + #B / (m : ℝ)) :
    #(B.image (move a) ∩ X) * k ≤ 5 * #B := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : mass X * k ≤ 4 := by
    rw [mass, ZMod.card,div_mul_eq_mul_div,div_le_iff₀ hp]
    exact_mod_cast hX
  have h2 : (#B : ℝ) / m * k ≤ #B := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr
  have hi := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) k)
  rw [add_mul,mul_assoc] at hi
  refine Nat.cast_le (α:=ℝ) |>.mp ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) #B)]

theorem flat_book (hT : ∀ s ∈ T, (s.1 : ZMod p) ≠ 0 ∧ 0 < s.2 ∧ s.2 ≤ m)
    (hm : 0 < m) (hp : m ≤ p) (hB : 2 * #T * m^3 < #B) :
    ∃ a : ZMod p × ZMod p, a.1 ≠ 0 ∧ ∀ s ∈ T, Flat (B.image (move a)) s.1 s.2 := by
  have hu := menu_size (p:=p) (T:=T) (m:=m) fun s hs => (hT s hs).2.2
  obtain ⟨a,ha,hs⟩ := flat_sample B (menu p T) m hm (by
    apply lt_of_le_of_lt _ hB
    calc
      _ ≤ 2 * (#T * m) * m^2 := by gcongr
      _ = _ := by ring)
  refine ⟨a,ha,?_⟩
  rintro ⟨b,k⟩ hk z
  obtain ⟨hb,hk₀,hk₁⟩ : (b:ZMod p) ≠ 0 ∧ 0 < k ∧ k ≤ m := hT (b,k) hk
  obtain ⟨X,hX,hsub⟩ := grating_cover hb hk₀ z
  have hi := flat_limit (a:=a) (B:=B) hk₁ hm (grating_bound (p:=p) (b:=b) (hk₁.trans hp) hX)
    (hs X (mem_biUnion.mpr ⟨(b,k),hk,hX⟩))
  rw [card_image_of_injective B (move_inj ha)]
  exact (Nat.mul_le_mul_right k (card_le_card (inter_subset_inter_left (s:=B.image (move a)) hsub))).trans hi

end Erdos749.Sound
