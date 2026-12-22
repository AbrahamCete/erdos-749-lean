import Erdos749.SpurBreaks

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

def Surge (F : Finset ℕ) (n b k i : ℕ) :=
  ∃ r u, 2^i ≤ r ∧ r < 2^(i+1) ∧ r ≤ 2^k*u ∧ 2*b+4 ≤ u ∧ Compressed F n u r

def halos (S : Finset ℕ) (k : ℕ) :=
  S.biUnion fun s => (range (k+4)).image fun j => Nat.log 2 s + j

lemma halo_count (S : Finset ℕ) (k : ℕ) :
    (halos S k).card ≤ S.card*(k+4) := by
  apply card_biUnion_le_card_mul
  intro s _
  exact card_image_le.trans (card_range _).le

lemma Profile.octaves (hp : Profile F n b S) (he : Surge F n b k i) :
    i ∈ halos S k := by
  obtain ⟨r,u,h₁,h₂,h₃,h₄,h₅⟩ := he
  obtain ⟨s,hs,hl,hv⟩ := hp _ _ (by omega) h₅
  have hx : 0 < s := by omega
  have hb : Nat.log 2 s ≤ i := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hx.ne' (hl.trans_lt h₂))
  have hg : 2^i < 2^(k+4+Nat.log 2 s) := by
    calc
      _ ≤ 2^k*(8*s) := h₁.trans (h₃.trans (Nat.mul_le_mul_left _ (by omega)))
      _ < 2^k*(8*2^(Nat.log 2 s+1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
          (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s) (by decide)) (by positivity)
      _ = _ := by rw [pow_add _ (k+4),pow_add _ k 4,pow_succ];ring
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hg
  exact mem_biUnion.mpr ⟨s,hs,mem_image.mpr
    ⟨i-Nat.log 2 s,mem_range.mpr (by omega),Nat.add_sub_of_le hb⟩⟩

/-- Beyond a fixed number of exceptional octaves, every radius
simultaneously prohibits substantial compression. The same breakpoints
control arbitrarily small requested compression fractions. -/
theorem octaves (hc : height F ≤ C) (hp : Peaks F n b) :
    ∃ S, S.card ≤ Nat.log 2 C ∧ Spaced S 0 ∧
      ∀ k i, Surge F n b k i → i ∈ halos S k := by
  obtain ⟨S,hs,hS,h⟩ := profile (Scree.cardinal hp) hc hp (Subset.refl _)
  exact ⟨S,hs,hS,fun _ _ => h.octaves⟩

theorem octaves_count (hc : height F ≤ C) (hp : Peaks F n b) (k : ℕ) (I : Finset ℕ) :
    (I.filter (Surge F n b k)).card ≤ Nat.log 2 C * (k+4) := by
  obtain ⟨S,hs,_,h⟩ := octaves hc hp
  exact (card_le_card (fun i hi => h k i (mem_filter.mp hi).2)).trans
    ((halo_count ..).trans (Nat.mul_le_mul_right _ hs))

end Erdos749.Spur
