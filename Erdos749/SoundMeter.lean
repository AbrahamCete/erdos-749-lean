import Erdos749.SoundFan

/-! One low offset and one lifted target determine a logarithmic
rotation table at every label pair simultaneously. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Key

open Glass

variable {a' b' z' k' : ℕ}

lemma Z_lt (V : Key e R) (a b : ℕ) (i j : Tags e) : V.Z a b i j < V.s :=
  index_lt ..

lemma Z_pair (ha : a ∈ V.low A σ) (hb : b ∈ V.low A σ)
    (ht : a+b ≡ t [MOD V.B.n]) (w : ℕ) :
    V.Z t w (V.indexOf a) (V.indexOf b) =
      index V.d ((V.W.H.read (V.ptr a) * V.W.H.read (V.ptr b)) / V.W.d.read w) := by
  have he := Base.anchor_eq (word_ok ha) (word_ok hb) (V.low_congruent ht)
  rw [← map_mul,ptr,ptr,he,remainder,offset_decode,div_eq_inv_mul]
  rfl

lemma zed_pair (ha : a ∈ V.low A σ) (hb : b ∈ V.low A σ)
    (ht : a+b ≡ t [MOD V.B.n]) :
    V.zed a + V.zed b ≡ V.Z t (a+b) (V.indexOf a) (V.indexOf b) [MOD V.s] := by
  rw [Z_pair ha hb ht]
  apply index_sum
  rw [phase_read ha,phase_read hb,V.W.d.add,div_mul_div_comm]

lemma Slip.join (r : V.Slip A σ S V.h w x a b z k)
    (r' : V.Slip A σ S V.h w' y a' b' z' k') (ht : x+y=t) :
    b+b' ≡ V.Z t t (V.indexOf a) (V.indexOf a') [MOD V.s] := by
  subst t
  have hh : a+a' ≡ x+y [MOD V.B.n] := (r.cash_mod.add r'.cash_mod).symm.of_mul_right _
  rw [Z_pair r.low r'.low hh]
  apply index_sum
  rw [← r.balance,← r'.balance,V.W.d.add,div_mul_div_comm]

def loadPrice (e c : ℕ) := 2^(budget e)*c*linePrice e

lemma meter_mul (l : ℕ) (s : V.Drawn S) (hA : Trellis.Bound A A c) (hu : u ≤ V.h)
    (ht : t < 2^(u+8)) (σ : ℕ → ZMod R) (w r d : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hp : ∀ a ∈ V.low A σ, ∀ b ∈ V.low A σ, a+b=w →
      Costs (P a b) (maximum S (names e) V.h u t (V.Z r d) (V.indexOf a) (V.indexOf b)*l)) :
    Costs (fun x => ∃ a ∈ V.low A σ, ∃ b ∈ V.low A σ, a+b=w ∧ P a b x) (loadPrice e c * l) := by
  let f := maximum S (names e) V.h u t (V.Z r d)
  let F (i j : Tags e) (x : ℕ) := ∃ z ∈ V.fans A σ w i j, P z.1 z.2 x
  have hb (i j : Tags e) : Costs (F i j) (2^(budget e)*c*(f i j*l)) := by
    refine Costs.weaken (Costs.uniform (V.fans A σ w i j) (fun z => P z.1 z.2)
      (fun _ hx => hx) ?_) (Nat.mul_le_mul_right _ (fan_limit hA V σ w i j))
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hw,rfl,rfl⟩ := mem_fans.mp h
    exact hp a ha b hb hw
  rw [loadPrice,mul_assoc]
  apply Costs.weaken _ (Nat.mul_le_mul_left (2^(budget e)*c) (Nat.mul_le_mul_right l (s.collect hu ht r d)))
  rw [sum_mul,mul_sum]
  refine Costs.sum (names e) (fun i x => ∃ j ∈ names e, F i j x) _ ?_ ?_
  · rintro x ⟨a,ha,b,hb,hw,hp⟩
    exact ⟨_,index_ok ha,_,index_ok hb,(a,b),mem_fans.mpr ⟨ha,hb,hw,rfl,rfl⟩,hp⟩
  · intro i _
    rw [sum_mul,mul_sum]
    exact Costs.sum (names e) (F i) _ (fun _ h => h) (fun j _ => hb i j)

lemma meter (s : V.Drawn S) (hA : Trellis.Bound A A c) (hu : u ≤ V.h)
    (ht : t < 2^(u+8)) (σ : ℕ → ZMod R) (w r d : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hp : ∀ a ∈ V.low A σ, ∀ b ∈ V.low A σ, a+b=w →
      Costs (P a b) (maximum S (names e) V.h u t (V.Z r d) (V.indexOf a) (V.indexOf b))) :
    Costs (fun x => ∃ a ∈ V.low A σ, ∃ b ∈ V.low A σ, a+b=w ∧ P a b x) (loadPrice e c) := by
  simpa only [mul_one] using meter_mul 1 s hA hu ht σ w r d P (by simpa only [mul_one])

end Key

end Erdos749.Sound
