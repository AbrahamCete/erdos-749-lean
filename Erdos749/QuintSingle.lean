import Erdos749.QuintPacks

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! The two possible midpoint flags and the three possible numbers
of fresh pairs cost at most twelve times the loose-vertex budget. -/

variable {X Y S T : V} {n i : ℕ} {a : Coin} {δ ε M : ℝ} {B : Finset V}

lemma Control.elem_le (h : Control a δ ε) (n i : ℕ) (hi : i ≤ 2) :
    Marked.elem (a.prob n) (slots n) i ≤ 2 := by
  interval_cases i
  · simp [Marked.elem]
  · rw [Octa.first]; exact h.uniform n
  · apply (Octa.second _ _).trans
    have hu : 0 ≤ a.total n := sum_nonneg fun _ _ => a.prob_pos _ _
    nlinarith [h.uniform n]

structure Site (n : ℕ) (X Y : V) : Prop where
  clean : Disjoint X Y
  small : Y.card ≤ 5
  mirror : Sym n (X ∪ Y)

lemma exact_charge (h : Control a δ ε)
    (hb : ∀ F ∈ B, Site n X F) (hp : ∀ F ∈ B, wt a (Loose n F) ≤ M)
    (hm : 0 ≤ M) (b : Bool) (i : ℕ) (hi : i ≤ 2) :
    ∑ F ∈ B.filter (fun F => (has_mid n F,(index n F).card) = (b,i)), wt a F ≤ 2*M := by
  have bound : M * Marked.elem (a.prob n) (slots n) i ≤ 2*M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h.elem_le n i hi) hm
  apply le_trans _ bound
  rw [Marked.elem, Finset.mul_sum]
  refine sum_le_sum_of_injOn (index n) ?_ ?_ ?_ ?_
  · intro F hF G hG he
    obtain ⟨p,q⟩ := mem_filter.mp hF
    obtain ⟨r,s⟩ := mem_filter.mp hG
    exact packed (hb F p).mirror (hb G r).mirror (hb F p).clean (hb G r).clean he
      ((Prod.mk.inj q).1.trans (Prod.mk.inj s).1.symm)
  · apply image_subset_iff.mpr
    intro F hF
    obtain ⟨p,q⟩ := mem_filter.mp hF
    exact mem_powersetCard.mpr ⟨(free_even (hb F p).mirror).describe.1,(Prod.mk.inj q).2⟩
  · intro F hF
    have p := (mem_filter.mp hF).1
    rw [raw_score (hb F p).mirror]
    exact mul_le_mul_of_nonneg_right (hp F p) (prod_nonneg fun _ _ => a.prob_pos _ _)
  · exact fun _ _ _ => mul_nonneg hm (prod_nonneg fun _ _ => a.prob_pos _ _)

lemma local_charge (h : Control a δ ε)
    (hb : ∀ F ∈ B, Site n X F) (hp : ∀ F ∈ B, wt a (Loose n F) ≤ M) (hm : 0 ≤ M) :
    ∑ F ∈ B, wt a F ≤ 12*M := by
  let I := (univ : Finset Bool) ×ˢ range 3
  have hz (F) (hF : F ∈ B) : (has_mid n F,(index n F).card) ∈ I :=
    mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le
      (index_size (hb F hF).mirror (hb F hF).small))⟩
  rw [← sum_fiberwise_of_maps_to hz]
  apply le_trans (sum_le_sum (s := I) fun p hp' =>
    exact_charge h hb hp hm p.1 p.2 (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hp').2)))
  simp [I]
  linarith

def cross (a : Coin) (X : V) (n : ℕ) :=
  ∑ i ∈ X, if i ≤ n then a.p (n-i)^3 else 0

lemma cross_pos (a : Coin) (X : V) (n) : 0 ≤ cross a X n := by
  apply sum_nonneg
  intro i _
  split <;> [exact pow_nonneg (a.pos _) _; exact le_rfl]

lemma cross_all (h : Control a δ ε) (hx : X.card ≤ 5) (I : V) :
    ∑ n ∈ I, cross a X n ≤ 5*ε := by
  unfold cross
  rw [sum_comm]
  have hi (i : ℕ) : ∑ n ∈ I, (if i ≤ n then a.p (n-i)^3 else 0) ≤ ε := by
    rw [← sum_filter]
    refine le_trans ?_ (h.third (I.sup id + 1))
    refine sum_le_sum_of_injOn (fun n => n-i) ?_ ?_ (fun _ _ => le_rfl) ?_
    · intro u hu v hv he
      have := (mem_filter.mp hu).2
      have := (mem_filter.mp hv).2
      change u-i = v-i at he
      omega
    · apply image_subset_iff.mpr
      intro u hu
      have f : u ≤ I.sup id := le_sup (f := id) (mem_filter.mp hu).1
      exact mem_range.mpr (by omega)
    · exact fun _ _ _ => pow_nonneg (a.pos _) _
  apply le_trans (sum_le_sum (s := X) fun i _ => hi i)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) h.positive.le

lemma across (h : Site n X Y) (hx : 3 ≤ X.card) (hu : n ∉ few X) :
    wt a (Loose n Y) ≤ cross a X n := by
  have hh (i : ℕ) (hi : i ∈ X) : i ≤ n ∧ n-i ∈ Loose n Y := by
    obtain ⟨d,f⟩ := h.mirror _ (mem_union_left _ hi)
    have hn : n-i ∉ X := fun e => hu (mem_image.mpr
      ⟨(i,n-i),mem_product.mpr ⟨hi,e⟩,show i+(n-i)=n by omega⟩)
    exact ⟨d,mem_filter.mpr ⟨(mem_union.mp f).resolve_left hn,
      Or.inl (by rw [Nat.sub_sub_self d]; exact disjoint_left.mp h.clean hi)⟩⟩
  have h₀ : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hp⟩ := exists_max_image X (fun x => a.p (n-x)) h₀
  let f (i : ℕ) := n-i
  have hf : Set.InjOn f ↑X := by
    intro j hj k hk he
    have := (hh _ hj).1
    have := (hh _ hk).1
    unfold f at he
    omega
  calc
    _ ≤ wt a (X.image f) := down a (image_subset_iff.mpr fun x h => (hh _ h).2)
    _ = ∏ j ∈ X, a.p (n-j) := prod_image hf
    _ ≤ ∏ _j ∈ X, a.p (n-i) := prod_le_prod₀ (fun _ _ => a.pos _) hp
    _ ≤ a.p (n-i)^3 := by
      rw [prod_const]
      exact pow_le_pow_of_le_one (a.pos _) (a.bound _) hx
    _ ≤ _ := by
      have he := single_le_sum (s := X) (f := fun j => if j ≤ n then a.p (n-j)^3 else 0)
        (fun j _ => by split <;> [exact pow_nonneg (a.pos _) _; exact le_rfl]) hi
      rw [ite_eq_left (hh _ hi).1] at he
      exact he

end Erdos749.Moment.Quint
