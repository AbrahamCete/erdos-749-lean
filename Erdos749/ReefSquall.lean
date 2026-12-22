import Erdos749.ReefMonsoon

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {X Y S T : Finset ℕ} {W A Z : ℕ → Finset ℕ}

lemma Blown.le (h : Blown R B X W) (s : ℕ) : X ⊆ W s :=
  h.start ▸ h.nested (Nat.zero_le s)

lemma Blown.constant (h : Complete R X) (hx : Sits R X) (hr : 0 < R) (B : ℕ) :
    Blown R B X (fun _ => X) :=
  ⟨rfl,monotone_const,fun _ => hx,h.dense hr,fun _ => Halo.refl _ (Nat.le_add_right ..)⟩

lemma Blown.stack (h : Blown M B Y W) (hy : 0 < M) (hx : Sits R X)
    (hc : Complete R X) (hr : 0 < R) :
    Blown (R*M) B (Reef.stack R X Y) (fun s => Reef.stack R X (W s)) := by
  let _ : NeZero M := ⟨hy.ne'⟩
  refine ⟨by rw [h.start],?_,fun s => stack_sits hx (h.sits s),
    fun s => (h.dense s).stack hc hr hy,fun s => (h.near s).over _ _⟩
  intro s t hst x hxx
  obtain ⟨a,ha,b,hb,rfl⟩ := stack_mem.mp hxx
  exact stack_mem.mpr ⟨a,ha,b,h.nested hst hb,rfl⟩

def bill (B s t : ℕ) := shifts (B*B) s * (shifts (B*B) t * B)

lemma Calm.swell (h : Calm R X Y B) (hx : Blown R B X W) (hy : Blown R B Y Z)
    (hr : 0 < R) (s t : ℕ) : Calm R (W s) (Z t) (bill B s t) := by
  let _ : NeZero R := ⟨hr.ne'⟩
  exact (hx.near s).contact (hy.near t) (hx.sits s) (hy.sits t) h

lemma Sound.swell (h : Sound R X B) (hx : Blown R B X W) (s : ℕ) :
    Sound R (W s) (bill B s s) := by
  have hp : 0 < shifts (B*B) s := by unfold shifts; omega
  have hh : B ≤ bill B s s := Nat.le_trans
    (Nat.le_mul_of_pos_left B hp)
    (Nat.le_mul_of_pos_left _ hp)
  exact ⟨h.positive,Separate.of_sits (hx.sits s),
    h.rich.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (card_le_card (hx.le s)) _) hh),
    h.calm.swell hx hx h.positive s s⟩

lemma Trip.swell (h : Trip R X Y T B) (hx : Blown R B X W) (hy : Blown R B Y A)
    (ht : Blown R B T Z) (s : ℕ) : Trip R (W s) (A s) (Z s) (bill B s s) :=
  ⟨h.start.swell hx s,h.half.swell hy s,h.stop.swell ht s,hy.sits s,ht.sits s,
    h.first.swell hx hy h.start.positive s s,h.second.swell hy ht h.start.positive s s⟩

end Erdos749.Reef
