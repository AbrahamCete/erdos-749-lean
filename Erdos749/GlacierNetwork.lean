import Erdos749.GlacierDebit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Any sufficiently large probe works. In particular S need not be an
interval, nor independent of the set, its history, or any of the vetoes.
-/

variable {good : Finset ℕ → Prop} {veto : ListAt} {τ α : ℝ}

lemma at_offset (hs : S ⊆ range H) (F : Finset ℕ) :
    hankel F (2*H) / π * (S.card:ℝ)^2 ≤ gram F S (fun _ => 1) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos,mul_comm _ π]
  refine le_trans ?_ (order _ _ _)
  have he : hankel F (2*H) * (S.card:ℝ)^2 =
      ∑ _x ∈ S, ∑ _y ∈ S, hankel F (2*H) := by simp; ring
  rw [he]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  rw [one_mul,one_mul]
  have hl : x + y ≤ 2*H := by
    have := mem_range.mp (hs hx)
    have := mem_range.mp (hs hy)
    omega
  exact sum_le_sum fun z _ => one_div_le_one_div_of_le (den_pos _)
    (add_le_add_left (Nat.cast_le.mpr (Nat.add_le_add_right hl _)) _)

def Supply (F S : Finset ℕ) (good : Finset ℕ → Prop) (s : ℕ) (veto : ListAt)
    (K : ℕ) (B u : ℝ) :=
  ∃ C : Families, Core F S good s veto K C ∧
    u * S.card ≤ s * (edges F C).card ∧
    u * K * S.card ≤ s * B^2 * (harvests F C).card

lemma earn (hC : BoundedRep F B) (hS : S ⊆ range H) (h₀ : S.Nonempty)
    (hg : Admissible good s U) (hs : 1 ≤ s) (hv : ∀ d, (veto d).card ≤ T)
    (hw : drag s U * (F.card:ℝ) ≤ η * S.card)
    (hr : 2*η ≤ hankel F (2*H) / π - s * (T+K:ℕ)) :
    Supply F S good s veto K B η := by
  obtain ⟨C,hc,he⟩ := extraction F S hg hs hv K
  have hn := at_offset hS F
  rw [squares] at hn
  replace hn := hn.trans (Nat.cast_le.mpr he)
  push_cast at hn hr
  have hh : η * S.card ≤ s * (edges F C).card := by
    have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr h₀)
    apply le_of_mul_le_mul_right _ hp
    linarith only [hn,mul_le_mul_of_nonneg_right hr (sq_nonneg (S.card:ℝ)),
      mul_le_mul_of_nonneg_right hw hp.le]
  refine ⟨C,hc,hh,?_⟩
  have hm := crossing hC (fun _ h => (hc.1 _ h).subset) hc.2
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) s)]

def Envelope (A : Set ℕ) (B τ : ℝ) :=
  ∀ᶠ K : ℕ in atTop, GlobalCap (suffix A K) B ∧ Price (suffix A K) τ

lemma base_envelope (hc : GlobalCap A B) : Envelope A B 0 :=
  Eventually.of_forall fun _ => ⟨suffix_cap hc _,any _⟩

lemma nine_envelope (hc : ∀ᶠ n in atTop, sumRep A n ≤ 9) :
    Envelope A 9 (25/101) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop m] with K hk
  have hh : GlobalCap (suffix A K) 9 := by
    intro n
    by_cases h : K ≤ n
    · refine le_trans ?_ (show (sumRep A n:ℝ) ≤ 9 by exact_mod_cast hm _ (hk.trans h))
      rw [sumRep_eq,sumRep_eq]
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro p hp
      obtain ⟨he,hx,hy⟩ := mem_fibers.mp hp
      exact mem_fibers.mpr ⟨he,hx.1,hy.1⟩
    · have he : sumRep (suffix A K) n = 0 := by
        by_contra hn
        obtain ⟨x,hx,y,hy,he⟩ :=
          Set.mem_add.mp (sumRep_pos.mp (Nat.pos_of_ne_zero hn))
        have := hx.2
        omega
      rw [he]; norm_num
  exact ⟨hh,nine hh⟩

lemma runway {M : ℝ} (hg : α < slope δ τ / π) (B : ℝ) :
    ∃ η > (0:ℝ), ∀ᶠ L : ℕ in atTop,
      √(2*B) ≤ η * log (L:ℝ) ∧
      2 * η * log (L:ℝ) ≤
        (slope δ τ * log (L:ℝ) - M) / π - α * log (L:ℝ) := by
  let η := (slope δ τ / π - α)/3
  have he : 0 < η := by unfold η; linarith only [hg]
  refine ⟨η,he,?_⟩
  filter_upwards [late.eventually_ge_atTop (√(2*B)/η),
    late.eventually_ge_atTop (M / π / η)] with L h₁ h₂
  rw [div_le_iff₀' he] at h₁ h₂
  refine ⟨h₁,?_⟩
  rw [sub_div, mul_div_right_comm (slope δ τ)]
  unfold η at *
  linarith only [h₂]

end Erdos749.Glacier
