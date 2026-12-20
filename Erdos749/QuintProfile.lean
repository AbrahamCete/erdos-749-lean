import Erdos749.QuintMirror

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

open Prism

variable {a ε r u δ : ℝ} {s : Tile a ε} {b : Coin} {L : ℕ}

structure Control (b : Coin) (δ ε : ℝ) : Prop extends Shield.Profile b δ where
  positive : 0 < ε
  margin : 10000000000000000*ε ≤ δ^2
  point : ∀ i, b.p i ≤ ε
  third : ∀ N, ∑ i ∈ range N, b.p i^3 ≤ ε
  light : ∀ i, b.p i ≠ 0 → b.total (2*i) ≤ ε

lemma Control.le (h : Control b δ ε) : ε ≤ 1 := by
  nlinarith [h.margin,h.small,h.pos]

lemma Control.uniform (h : Control b δ ε) (n) : b.total n ≤ 2 := by
  linarith [h.total n,h.pos]

lemma lanes_bound (hL : 0 < L) (N : ℕ) :
    ∑ i ∈ range N, central (i/L)^3 ≤ 2*L := by
  let f (i) := central (i/L)
  calc
    _ ≤ ∑ i ∈ range N, 2*(f i - f (L+i)) := by
      refine sum_le_sum fun i _ => ?_
      dsimp only [f]
      rw [add_comm L i,Nat.add_div_right _ hL]
      exact Octa.cubic _
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_sub_distrib]
      have he := sum_range_add f N L
      have hh := sum_range_add f L N
      rw [add_comm L N] at hh
      have hb : ∑ i ∈ range L, f i ≤ (L:ℝ) := by
        simpa using sum_le_card_nsmul (range L) f 1 (fun _ _ => central_le _)
      linarith only [he,hh,hb,sum_nonneg (s := range L)
        (fun i _ => show 0 ≤ f (N+i) from (central_pos _).le)]

lemma dilute {M : ℕ} (h : Pattern u r s b)
    (hu : 0 < M) (h₂ : u ≤ 2) (hb : M^2 ≤ s.U) (hL : s.L = M^2*L) (N : ℕ) :
    ∑ i ∈ range N, b.p i^3 ≤ 16*L/M := by
  have hM : (0:ℝ) < M := by positivity
  have hU : 0 < (s.U:ℝ) := by exact_mod_cast s.Upos
  have hm : r ≤ 2/M := by
    have hh : r^2 ≤ (2/(M:ℝ))^2 := by
      rw [h.scale,div_pow]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by exact_mod_cast hb)
    exact le_of_sq_le_sq hh (by positivity)
  calc
    _ ≤ ∑ i ∈ range N, (2/(M:ℝ))^3*central (i/s.L)^3 := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (b.pos _) (by
        rw [h.price]
        exact mul_le_mul hm (pulse_size _ _ _).2 (pulse_size _ _ _).1 (by positivity)) _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (lanes_bound s.Lpos N) (by positivity)).trans
      rw [hL,Nat.cast_mul,Nat.cast_pow]
      field_simp
      linarith

lemma special (h : Pattern u r s b) (ha : 0 < a) (h₂ : u ≤ 2) :
    ∀ i, b.p i ≠ 0 → b.total (2*i) ≤ 2*a := by
  have hU : 0 < (s.U:ℝ) := by exact_mod_cast s.Upos
  have h₀ := h.upos
  have hu : 0 < 2*u/s.U := by positivity
  intro i hi
  have hh : i%s.L ∈ s.S := by
    by_contra ht
    rw [h.price,pulse_eq,ite_eq_right ht,mul_zero] at hi
    contradiction
  have ha := s.special _ hh 0 (by decide)
  rw [add_zero,← wide_mod] at ha
  have he : (2*(i%s.L))%s.L = (2*i)%s.L := by simp
  rw [he,wide_mod] at ha
  have ht := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (tracks_le s.size (2*i))).trans ha) hu.le
  rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hU.ne'] at ht
  linarith only [ht,h.amount (2*i),(center_price b (2*i)).1,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ a)]

lemma supply_tile (hδ : 0 < δ) (hd : δ ≤ 1/512) (he : 0 < ε)
    (hs : 10000000000000000*ε ≤ δ^2) (s : Tile (ε/2) (δ^2)) (M : ℕ)
    (hM : 16*(s.L:ℝ)/ε < M) :
    ∃ (b : Coin) (t : Tile (ε/2) (δ^2)) (r : ℝ), Control b δ ε ∧
      Pattern (2-64*δ) r t b ∧ t.L = M^2*s.L ∧ M^2 ≤ t.U ∧ (∀ i, b.p i ≤ 2/M) := by
  let u := 2-64*δ
  have hu : 0 < u := by unfold u; linarith
  have ht : u ≤ 2 := by unfold u; linarith
  have hh : ε ≤ δ^2 := by linarith
  have he' : ε ≤ δ := by nlinarith
  have hm : 0 < M := by
    have : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast this
  obtain ⟨t,hL,hU⟩ := Shield.thicken s (pow_pos hm 2)
  have hp : M^2 ≤ t.U := by rw [hU]; exact Nat.le_mul_of_pos_right _ s.Upos
  let r := √(2*u/t.U)
  have hU' : 0 < (t.U:ℝ) := by exact_mod_cast t.Upos
  have hr : 0 ≤ r := sqrt_nonneg _
  have g : 16*(s.L:ℝ)/M ≤ ε := by
    rw [div_le_iff₀ (by positivity : 0 < (M:ℝ)),mul_comm ε]
    exact ((div_lt_iff₀ he).mp hM).le
  have hb : r ≤ ε := by
    apply (sqrt_le_iff).mpr
    have h₁ : (1:ℝ) ≤ s.L := by exact_mod_cast s.Lpos
    have hg : 2 ≤ ε*M := by
      rw [div_le_iff₀ (by positivity : 0 < (M:ℝ))] at g
      linarith
    refine ⟨he.le,?_⟩
    rw [div_le_iff₀ hU']
    have hd' : (M:ℝ)^2 ≤ t.U := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg ε),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hg 2]
  let b := rayCoin t.L t.S (show r ∈ Set.Icc (0:ℝ) 1 from ⟨hr,hb.trans (by linarith)⟩)
  have H : Pattern u r t b := by
    refine ⟨hu,Real.sq_sqrt (by positivity),fun _ => rfl,?_⟩
    nlinarith
  have hsmall (i) := (H.bounded hr i).trans hb
  have hf : Localize.Fits b δ := ⟨hδ,hd,fun i => (hsmall i).trans hh,H.shield.1⟩
  have h3 (N) := (dilute H hm ht hp hL N).trans g
  have h4 (N) : ∑ i ∈ range N, b.p i^4 ≤ 8*δ := by
    apply le_trans (sum_le_sum fun i _ =>
      pow_le_pow_of_le_one (b.pos i) (b.bound i) (by decide : 3 ≤ 4))
    exact (h3 N).trans (by linarith)
  have hmass : r ≤ 2/(M:ℝ) := by
    have hh : r^2 ≤ (2/(M:ℝ))^2 := by
      rw [H.scale,div_pow]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by exact_mod_cast hp)
    exact le_of_sq_le_sq hh (by positivity)
  refine ⟨b,t,r,⟨⟨hf,Shield.priced hf h4,H.shield.2,Shield.slack_small hf (H.cheap hr ?_)⟩,
    he,hs,hsmall,h3,fun i hi => (special H (by positivity) ht i hi).trans (by linarith)⟩,H,hL,hp,
    fun i => (H.bounded hr i).trans hmass⟩
  nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg δ),sq_pos_of_pos hδ]

theorem supply (hδ : 0 < δ) (hd : δ ≤ 1/512) (he : 0 < ε)
    (hs : 10000000000000000*ε ≤ δ^2) : ∃ b : Coin, Control b δ ε := by
  obtain ⟨s,_⟩ := tiles (by positivity : 0 < ε/2) (by positivity : 0 < δ^2) 1
  obtain ⟨M,hM⟩ := exists_nat_gt (16*s.L/ε)
  obtain ⟨b,_,_,hb,_⟩ := supply_tile hδ hd he hs s M hM
  exact ⟨b,hb⟩

end Erdos749.Moment.Quint
