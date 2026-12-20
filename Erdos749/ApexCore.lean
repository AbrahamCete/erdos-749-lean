import Erdos749.ApexPlant

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

/-! A logarithmic-price anchor for all constraints appearing before
the private-vertex construction applies. -/

def cost (s : ℕ) := 1060*s+4307

lemma short (hs : 2*n ≤ 2^s) :
    ∃ D ⊆ range n, cap (cost s) D ∧ ∀ i < n, 0 < Mosaic.r D i := by
  obtain ⟨prob,_,h₁,h₂,_⟩ := Joint.joint_marginals 0 0
    (Subset.rfl : range (2*n) ⊆ range (2*n)) (s := s) (by rwa [card_range])
  obtain ⟨F,_,hf⟩ := exists_ne_zero_of_sum_ne_zero (show
    (∑ F ∈ (range (2*n)).powerset,prob F) ≠ 0 by rw [h₁];norm_num)
  have he : Joint.valid 0 s 0 (range (2*n)) F := by_contra fun h => hf (h₂ _ h)
  refine ⟨F ∩ range n,inter_subset_right,?_,?_⟩
  · intro j
    by_cases hj : j < 2*n
    · have hh := (he _ (mem_range.mpr hj)).2
      rw [Joint.cap_formula,zero_add,add_zero] at hh
      exact (Mosaic.rmono inter_subset_left j).trans hh
    by_contra! h
    obtain ⟨a,ha,b,hb,hb'⟩ := mem_image₂.mp (Mosaic.rpos (Nat.zero_lt_of_lt h))
    have := mem_range.mp (mem_inter.mp ha).2
    have := mem_range.mp (mem_inter.mp hb).2
    omega
  intro i hi
  have hh := (he i (mem_range.mpr (by omega))).1
  obtain ⟨a,ha,b,hb,hb'⟩ := mem_image₂.mp (Mosaic.rpos hh)
  rw [← trail_card]
  exact card_pos.mpr ⟨a,mem_trail.mpr ⟨mem_inter.mpr ⟨ha,mem_range.mpr (by omega)⟩,
    b,mem_inter.mpr ⟨hb,mem_range.mpr (by omega)⟩,hb'⟩⟩

lemma core_volume (hd : D ⊆ range n) (hc : cap C D) : D.card^2 ≤ 2*n*C := by
  let f (x : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨x.1+x.2,x.1⟩
  have he : (D ×ˢ D).card ≤ ((range (2*n)).sigma (trail D D)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨i,j⟩ hh
      obtain ⟨hi,hj⟩ := mem_product.mp hh
      have := mem_range.mp (hd hi)
      have := mem_range.mp (hd hj)
      exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp [f];omega),
        mem_trail.mpr ⟨hi,j,hj,rfl⟩⟩
    rintro ⟨i,j⟩ _ ⟨a,b⟩ _ he
    have h₁ : i+j=a+b := congrArg Sigma.fst he
    have h₂ : i=a := congrArg (fun x : Σ _ : ℕ, ℕ => x.snd) he
    exact Prod.ext h₂ (by dsimp;omega)
  rw [card_sigma,card_product,← sq] at he
  refine he.trans ?_
  simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_id] using
    sum_le_sum (s := range (2*n)) (f := fun i => (trail D D i).card) (g := fun _ => C)
      (fun i _ => by rw [trail_card];exact hc _)

def bits (d : ℕ) := Nat.log 2 (d+1)+1
def space (u : ℕ) := 2^(16+2*u)
def stage (u : ℕ) := 321+40*u
def anchor (d : ℕ) := cost (stage (bits d))

lemma spacious (u) : 8 * cost (stage u) ≤ space u ^ 2 := by
  have he : u < 2^u := Nat.lt_two_pow_self
  have hu : 2^32 * 2^u ≤ space u ^ 2 := by
    rw [space,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold cost stage
  norm_num only at hu
  omega

lemma dimension (d) : 16*(d+1)^2 ≤ space (bits d) := by
  have hh : d+1 ≤ 2^(bits d) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d+1)).le
  rw [space,pow_add,Nat.mul_comm 2 (bits d),pow_mul]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hh _)

lemma enough (u : ℕ) : 2*space u^20 ≤ 2^(stage u) := by
  rw [space,← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold stage;omega)

lemma tiny (hd : D ⊆ range (z^20)) (hc : cap C D) (hh : 8*C ≤ z^2) :
    2*D.card ≤ z^11 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = 4*D.card^2 := by ring
    _ ≤ 4*(2*z^20*C) := Nat.mul_le_mul_left _ (core_volume hd hc)
    _ = z^20*(8*C) := by ring
    _ ≤ z^20*z^2 := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

/-- The anchor is independent of the window in which identities are tested. -/
theorem ground (d) : ∃ D, Ground D (anchor d) d 0 (space (bits d)) := by
  obtain ⟨D,hd,hc,he⟩ := short (enough (bits d))
  exact ⟨D,by simpa using dimension d,tiny hd hc (spacious _),hc,he⟩

end Erdos749.Moment.Apex
