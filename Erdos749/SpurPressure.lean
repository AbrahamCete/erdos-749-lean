import Erdos749.SpurDiscord
import Erdos749.SpurLower

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

def snapshots (A : Set ℕ) (n : ℕ) := box A (4^n)

def License (A : Set ℕ) (b h : ℕ) :=
  ∀ᶠ n in atTop, ∃ S, S.card ≤ h ∧ Spaced S 0 ∧ Profile (snapshots A n) n b S

theorem license (hc : ∀ᶠ t in atTop, sumRep A t ≤ C)
    (hd : (1/(2*(4:ℝ)^b)) < (A+A).lowerDensity) : License A b (Nat.log 2 C) := by
  obtain ⟨a,hs⟩ := Scree.bounded hc
  have hh : (1/(2:ℝ)^b)^2 < 2*(A+A).lowerDensity := by
    rw [div_pow,one_pow,← pow_mul,mul_comm b,pow_mul,show (2:ℝ)^2=4 by norm_num]
    field_simp at hd ⊢
    linarith
  filter_upwards [Scree.tail_size hh a] with n hn
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm] at hn
  have hp : Peaks (box (Scree.tail A a) (4^n)) n b := by unfold Peaks;exact_mod_cast hn
  exact profile (Scree.cardinal hp) (hs _) hp (Scree.tail_sub ..)

theorem mandated (hc : ∀ᶠ t in atTop, sumRep A t ≤ C)
    (hd : 0 < (A+A).lowerDensity) : ∃ b, License A b (Nat.log 2 C) := by
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)
  obtain ⟨b,hb⟩ := (hg.eventually (eventually_gt_atTop (1/(A+A).lowerDensity))).exists
  refine ⟨b,license hc ?_⟩
  rw [div_lt_iff₀ hd] at hb
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem License.debt (ha : License A b h) :
    ∃ T, ∀ I : Finset ℕ, (∀ n ∈ I, T ≤ n) → ∀ m, Span I (2^m) →
      ∀ M > 0, ∀ d,
      I.card^2 ≤ budget (2*(b+d+2)) M h m * (I.card+2*(defeats (snapshots A) I M d).card) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp ha
  refine ⟨T,fun I hi m hm M hM d => incompatible hM hm (fun n hn => ?_) d⟩
  obtain ⟨S,hs,_,hS⟩ := ht n (hi n hn)
  exact ⟨S,hs,hS⟩

theorem License.octaves (ha : License A b h) :
    ∀ᶠ n in atTop, ∃ S, S.card ≤ h ∧ Spaced S 0 ∧
      ∀ k i, Surge (snapshots A n) n b k i → i ∈ halos S k := by
  filter_upwards [ha] with n hn
  obtain ⟨S,hs,hS,hp⟩ := hn
  exact ⟨S,hs,hS,fun k _ => hp.octaves⟩

theorem eight (hc : ∀ᶠ t in atTop, sumRep A t ≤ 8)
    (hd : 1/2 < (A+A).lowerDensity) : License A 0 3 :=
  license (b:=0) hc (by simpa using hd)

theorem eight_debt (hc : ∀ᶠ t in atTop, sumRep A t ≤ 8)
    (hd : 1/2 < (A+A).lowerDensity) :
    ∃ T, ∀ I : Finset ℕ, (∀ n ∈ I, T ≤ n) → ∀ m, Span I (2^m) →
      ∀ M > 0, ∀ d,
      I.card^2 ≤ budget (2*(d+2)) M 3 m * (I.card+2*(defeats (snapshots A) I M d).card) := by
  simpa only [zero_add] using (eight hc hd).debt

theorem eight_ceiling (hc : ∀ᶠ t in atTop, sumRep A t ≤ 8)
    (ht : ∃ᶠ n in atTop, ∃ (k : ℕ) (I : Finset ℕ),
      3*(k+4) < (I.filter (Surge (snapshots A n) n 0 k)).card) :
    (A+A).lowerDensity ≤ 1/2 := by
  by_contra! h
  obtain ⟨n,⟨k,I,hi⟩,S,hs,_,he⟩ := (ht.and_eventually (eight hc h).octaves).exists
  exact hi.not_ge ((card_le_card (fun i hi => he k i (mem_filter.mp hi).2)).trans
    ((halo_count ..).trans (Nat.mul_le_mul_right _ hs)))

end Erdos749.Spur
