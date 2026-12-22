import Erdos749.ScreeCost

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable {I : Finset ℕ}

lemma cardinal (hs : 2^n ≤ 2^b*F.card) : F.Nonempty := by
  apply card_pos.mp
  exact Nat.pos_of_dvd_of_pos (dvd_mul_left ..) (lt_of_lt_of_le (by positivity) hs)

lemma threshold (hc : height F ≤ C) (hs : 2^n ≤ 2^b*F.card) (hn : 3*b+2*d ≤ n)
    (hl : ∀ i ∈ I, b+d ≤ i) (hu : ∀ i ∈ I, i+2*b+d ≤ n)
    (ht : ∀ i ∈ I, ¬ Free F n 2 d i) :
    I.card ≤ 6*(C-2)*4^(b+d)+18 := by
  have hf := cardinal hs
  have hm : (4:ℝ)^(b+d) ≤ (F.card:ℝ) := by
    have hh : 4^(b+d) ≤ F.card := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
      rw [show (4:ℕ)=2^2 from rfl,← pow_mul,← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hs
    exact_mod_cast hh
  have hp : (0:ℝ) < F.card := by positivity
  have he := sum_le_sum (s:=I) fun i hi => floor_cost (t:=fee F i) (by positivity)
    (tests hf hs (show i ≤ n by have := hu i hi;omega) (ht i hi))
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,← mul_sum,
    ← pow_mul,mul_comm (b+d),pow_mul,show (2:ℝ)^2=4 by norm_num] at he
  have hh := he.trans (add_le_add (mul_le_mul_of_nonneg_left (reserve hf hc I) (by positivity))
    (mul_le_mul_of_nonneg_left (bound_fees hs hl hu) (by norm_num)))
  have he' : (4:ℝ)^(b+d) * (1/F.card) ≤ 1 := by rw [mul_one_div];exact (div_le_one hp).mpr hm
  exact_mod_cast (show (I.card:ℝ) ≤ 6*((C-2:ℕ):ℝ)*4^(b+d)+18 by linarith only [hh,he'])

/-- Simultaneous compression failures at all but boundedly many
scales, for any choices of stencils or comparison maps. -/
theorem rare (hc : height F ≤ C) (hs : 2^n ≤ 2^b*F.card) (d : ℕ) :
    ((range (n+1)).filter fun i => ¬ Free F n 2 d i).card ≤
      3*b+2*d+18+6*(C-2)*4^(b+d) := by
  let L := (range (n+1)).filter fun i => ¬ Free F n 2 d i
  have hc' : L.card ≤ n+1 := (card_le_card (filter_subset ..)).trans_eq (card_range _)
  change L.card ≤ _
  by_cases hn : 3*b+2*d ≤ n
  · let U := Ico (b+d) (n-(2*b+d)+1)
    have hh (i) (hi : i ∈ L ∩ U) : b+d ≤ i ∧ i+2*b+d ≤ n := by
      obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_inter.mp hi).2
      exact ⟨hl,by omega⟩
    have ht := threshold hc hs hn (I:=L ∩ U) (fun i hi => (hh i hi).1)
      (fun i hi => (hh i hi).2) (fun i hi => (mem_filter.mp (mem_inter.mp hi).1).2)
    have he := card_union_add_card_inter L U
    have hm : (L ∪ U).card ≤ n+1 := by
      refine (card_le_card (t:=range (n+1)) (union_subset (filter_subset ..) ?_)).trans_eq (card_range _)
      intro i hi; exact mem_range.mpr (by have := (mem_Ico.mp hi).2;omega)
    have hU : U.card = n-(2*b+d)+1-(b+d) := Nat.card_Ico ..
    omega
  · omega

/-- Linear necessary growth at fixed overhead, improving the power
logarithm given by the disjoint-cube test in this regime. -/
theorem linear (hc : height F ≤ C) (hs : 2^n ≤ 2^b*F.card) (h : Cheap F n 2 d) :
    n+1 ≤ 3*b+2*d+18+6*(C-2)*4^(b+d) := by
  have he : ((range (n+1)).filter fun i => ¬ Free F n 2 d i) = range (n+1) := by
    refine filter_true_of_mem fun i hi h' => ?_
    obtain ⟨p,Y,hp,hY,hl⟩ := h i (by have := mem_range.mp hi;omega)
    exact (h' p Y hp hY).not_ge hl
  simpa only [he,card_range] using rare hc hs d

theorem latency (hc : height F ≤ C) (hF : F ⊆ range (4^n))
    (hs : 2^n ≤ 2^b*F.card) (hd : Delay F n d) :
    n+1 ≤ 3*b+2*d+18+6*(C-2)*4^(b+d) := by
  apply linear hc hs
  intro i hi
  by_contra! h
  have ho : Free F n 2 d i := by
    intro p Y hp hy
    exact h p Y hp hy
  exact (ho.residues hF).not_ge (data_size hd (Nat.sub_le ..))

end Erdos749.Scree
