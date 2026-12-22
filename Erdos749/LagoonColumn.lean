import Erdos749.LagoonRequest

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Reef
open Trellis (Sized demand Light)
variable {X U : Finset ℕ} {Ω : Type} [Fintype Ω] {b B : ℝ} {f : Ω → Finset (ZMod N)}
    {A : Finset (Finset (ZMod N))} {C : ℕ}

variable {I Q : Type} [Fintype I] [Fintype Q]
def tab (m d j : ℕ) (p : I → Request A) := ∑ i, (p i).bill m d j
def charge (X U : Finset ℕ) (F : I → Finset (ZMod N)) (p : I → Request A) :=
  ∑ i, (p i).test X U (F i)

lemma columns [NeZero N] [Nonempty Ω] (h : Flight m N R v w d j X U)
    (hb : 0 < b) (hB : 0 < B) (hp : Beacon.Meter m f A b B)
    (hl : Beacon.Meter m f (tickets N R X U) b B) (p : I → Request A) :
    Light (fun z : I → Ω => (charge X U (f ∘ z) p : ℝ))
      (64*b) (64*(B * tab m d j p)) := by
  simp only [tab,mul_sum,charge,Function.comp_apply,Nat.cast_sum]
  apply Trellis.Loom.change_fintype
  exact Trellis.independent (fun i z => ((p i).test X U (f z) : ℝ))
    (fun i => 64 * (B * (p i).bill m d j)) (fun i => Request.single h hb hB hp hl (p i))

variable [NeZero N]

structure Cargo (N m P C : ℕ) (F : I → Finset (ZMod N)) : Prop where
  range : ∀ i, (F i).card ≤ 2^m
  floor : ∀ i, 2^m ≤ P*(F i).card
  safe : ∀ i j, Bound (F i) (F j) C

theorem Arsenal.order (a : Arsenal P C b B) (h : Flight m N R v w d j X U)
    (ha : A.card ≤ 2^(m/14-1)) (hs : ∀ s ∈ A, s.card ≤ 2^(m+m/5000))
    (p : Q → I → Request A) (D : Q → ℝ)
    (hd : ∀ q, 0 < D q) (hl : ∀ q, tab m d j (p q) ≤ D q) :
    ∃ F : I → Finset (ZMod N), Cargo N m P C F ∧ ∀ q,
      Beacon.tilt m (D q) * charge X U F (p q) ≤
        64*(b*log (Fintype.card Q) + B*(m+D q)) := by
  obtain ⟨G,H,hg,hi⟩ := h.menu ha hs
  obtain ⟨Ω,inst,ne,f,u,hv,hu,hc,hb,hm⟩ := a.supply m N h.large h.floor h.ceil G H hg
  have hp : Beacon.Meter m f A b B :=
    fun s hs => hm s (mem_union.mp (hi (mem_union_left _ hs)))
  have ht : Beacon.Meter m f (tickets N R X U) b B :=
    fun s hs => hm s (mem_union.mp (hi (mem_union_right _ hs)))
  obtain ⟨z,hz⟩ := Canyon.simultaneous (fun q (z : I → Ω) => (charge X U (f ∘ z) (p q) : ℝ))
    (fun _ => 64*b) (fun q => 64*(B*D q)) (fun q => Beacon.tilt m (D q))
    (fun _ => by have := a.bpos; positivity) (fun q => (Beacon.tilt_pos _ (hd q)).le)
    (fun q => (columns h a.bpos a.Bpos hp ht (p q)).weaken
      (by have := a.bpos;positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl q) a.Bpos.le) (by norm_num)))
  refine ⟨f ∘ z,⟨fun i => (hc _).le.trans hv,fun i => hu.trans_eq (by simp [hc]),
    fun i j => hb _ _⟩,?_⟩
  intro q
  apply (hz q).trans_eq
  have := hd q
  rw [Beacon.tilt,Real.exp_log (by positivity)]
  field_simp
  ring

theorem Arsenal.rate (a : Arsenal P C b B) (h : Flight m N R v w d j X U)
    (ha : A.card ≤ 2^(m/14-1)) (hs : ∀ s ∈ A, s.card ≤ 2^(m+m/5000))
    (p : Q → I → Request A) (hr : 1 ≤ r)
    (hk : log (Fintype.card Q) ≤ k*m) (hl : ∀ q, tab m d j (p q)^r ≤ (m : ℝ)^(r-1)) :
    ∃ F : I → Finset (ZMod N), Cargo N m P C F ∧ ∀ q,
      log m * charge X U F (p q) ≤ 64*(b*k+2*B)*r*m := by
  let D q := max 1 (tab m d j (p q))
  have hd q : 0 < D q := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨F,hF,hg⟩ := a.order h ha hs p D hd (fun _ => le_max_right ..)
  refine ⟨F,hF,?_⟩
  intro q
  have hu : 1 ≤ m := le_trans (by decide : 1 ≤ 100000000) h.large
  have he : D q ^ r ≤ (m : ℝ)^(r-1) := by
    unfold D
    rw [max_def]
    split
    · exact hl q
    · rw [one_pow]; exact one_le_pow₀ (by exact_mod_cast hu)
  obtain ⟨hh,hj⟩ := Beacon.discount hu hr (hd q) he
  calc
    _ ≤ (r*Beacon.tilt m (D q)) * charge X U F (p q) :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    _ ≤ (r:ℝ)*(64*(b*(k*m)+B*(m+m))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hg q).trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hk a.bpos.le)
        (mul_le_mul_of_nonneg_left (add_le_add_right hh _) a.Bpos.le)) (by norm_num))) (by positivity)
    _ = _ := by ring

end Erdos749.Lagoon
