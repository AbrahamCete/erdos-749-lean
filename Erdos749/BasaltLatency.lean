import Erdos749.BasaltTrack

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

lemma data_size (h : Delay F n d) (hj : j ≤ n) :
    (residues F j).card ≤ 2^(j+d) := by
  obtain ⟨f,hf⟩ := h
  let g := fun x => x % 4^j
  have hh (r : ↥(residues F j)) : ∃ x ∈ F, g x = r.val :=
    mem_image.mp r.property
  choose x hx he using hh
  let q := fun r => f (x r) % 2^(d+j)
  have hi : Function.Injective q := by
    intro r s h
    apply Subtype.ext
    rw [← he,← he]
    exact hf _ hj _ (hx _) _ (hx _) h
  have hs := card_le_card_of_injOn (s:=(univ : Finset ↥(residues F j)))
    (t:=range (2^(d+j))) q (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity)))
    hi.injOn
  rw [card_univ,Fintype.card_coe,card_range,add_comm d j] at hs
  exact hs


theorem delay_trade (hc : height F ≤ C) (hF : F ⊆ range (4^n))
    (hs : 2^n ≤ 2^b*F.card) (hd : Delay F n d) :
    n+1 < 3^(Nat.log 2 C)*(b+d+2) := by
  by_contra! h
  obtain ⟨i,hi,hr,ho⟩ := several hc hs (show 2 ≤ 2 from le_rfl) h
  exact (ho.residues hF).not_ge (data_size hd (Nat.sub_le ..))

lemma factor (x : ℕ) (hx : 0 < x) :
    (3 : ℝ)^(Nat.log 2 x) ≤ (x : ℝ) ^ (log 3/log 2) := by
  have he : (3:ℝ) = (2:ℝ)^(log 3/log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ (Real.log_pos (by norm_num :
      (1:ℝ) < 2)).ne',Real.exp_log (by norm_num)]
  calc
    _ = ((2:ℝ)^(Nat.log 2 x))^(log 3/log 2) := by
      conv_lhs => rw [he]
      rw [← Real.rpow_natCast_mul,← Real.rpow_mul_natCast,mul_comm] <;> norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 hx.ne') (by positivity)

/-- At fixed loss and delay the ordered cap grows at least as a
positive power of the logarithm of the horizon. -/
theorem latency (hc : height F ≤ C) (hF : F ⊆ range (4^n))
    (hs : 2^n ≤ 2^b*F.card) (hd : Delay F n d) :
    (((n:ℝ)+1)/(b+d+2))^(log 2/log 3) < C := by
  have hn : 0 < C := by
    have h : F.Nonempty := card_pos.mp (Nat.pos_of_dvd_of_pos (dvd_mul_left ..)
      (lt_of_lt_of_le (by positivity) hs))
    obtain ⟨x,hx⟩ := h
    exact (height_pos hx).trans_le hc
  have ht : (n:ℝ)+1 < 3^(Nat.log 2 C)*((b:ℝ)+d+2) := by exact_mod_cast delay_trade hc hF hs hd
  have hh : ((n:ℝ)+1)/((b:ℝ)+d+2) < (C:ℝ)^(log 3/log 2) :=
    ((div_lt_iff₀ (by positivity)).mpr ht).trans_le (factor C hn)
  have he := Real.rpow_lt_rpow (by positivity) hh (show 0 < log 2/log 3 by positivity)
  rw [← Real.rpow_mul (by positivity),show log 3/log 2*(log 2/log 3)=1 by
    field_simp, Real.rpow_one] at he
  exact he

end Erdos749.Basalt
