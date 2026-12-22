import Erdos749.TorrentSurge

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Delete everything below a moving cut. A sufficiently large *constant*
multiple of the cut restores every smaller density margin; it need not
depend on the eventual horizon or the chosen angle.
-/

def suffix (A : Set ℕ) (K : ℕ) : Set ℕ := {a | a ∈ A ∧ K ≤ a}

lemma suffix_cap (hc : GlobalCap A B) (K : ℕ) : GlobalCap (suffix A K) B := by
  intro n
  refine le_trans ?_ (hc n)
  rw [sumRep_eq,sumRep_eq]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro p hp
  obtain ⟨he,hx,hy⟩ := mem_fibers.mp hp
  exact mem_fibers.mpr ⟨he,hx.1,hy.1⟩

lemma suffix_cost (A : Set ℕ) (K n : ℕ) :
    preCount (A+A) n ≤ preCount (suffix A K + suffix A K) n +
      preCount A K * preCount A n := by
  let R := suffix A K
  let P := box A K ×ˢ box A n
  have he : box (A+A) n ⊆ box (R+R) n ∪ P.image total := by
    intro x hx
    obtain ⟨hl,hm⟩ := mem_box.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hm
    by_cases h : a < K
    · exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_box.mpr ⟨h,ha⟩,
        mem_box.mpr ⟨by omega,hb⟩⟩,rfl⟩)
    by_cases h' : b < K
    · exact mem_union_right _ (mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_box.mpr ⟨h',hb⟩,
        mem_box.mpr ⟨by omega,ha⟩⟩,add_comm b a⟩)
    exact mem_union_left _ (mem_box.mpr ⟨hl,Set.mem_add.mpr
      ⟨a,⟨ha,by omega⟩,b,⟨hb,by omega⟩,rfl⟩⟩)
  have hc := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  dsimp only [P] at hc
  rw [card_product] at hc
  unfold preCount
  exact_mod_cast hc

lemma cut_price (hc : GlobalCap A B) (he : 0 ≤ η)
    (hu : 4 * B^2 ≤ η^2 * u) (hn : u * K ≤ n) :
    preCount A K * preCount A n ≤ η * n := by
  have hb := hc.nn
  have hh : (u:ℝ) * K ≤ n := by exact_mod_cast hn
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  refine (mul_le_mul (preCount_sq hc _) (preCount_sq hc _) (sq_nonneg _)
    (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (K:ℝ) * n),
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ η^2 * n)]

theorem trim (hc : GlobalCap A B) (hd : δ < (A+A).lowerDensity) :
    ∃ u : ℕ, 0 < u ∧ ∀ᶠ K : ℕ in atTop, ∀ N, Coverage δ (suffix A K) (u*K) N := by
  obtain ⟨ε,he,hε⟩ := exists_between hd
  have hh := sub_pos.mpr he
  obtain ⟨u,hu⟩ := exists_nat_gt (4 * B^2 / (ε-δ)^2)
  have hp : 0 < u := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hu)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (density_margin hε)
  refine ⟨u,hp,?_⟩
  filter_upwards [eventually_ge_atTop m] with K hK N n hn _
  have hx := cut_price hc hh.le ((div_lt_iff₀' (by positivity)).mp hu).le hn
  have hl := hm n (hK.trans ((Nat.le_mul_of_pos_left K hp).trans hn))
  linarith only [suffix_cost A K n,hx,hl]

end Erdos749.Torrent
