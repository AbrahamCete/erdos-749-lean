import Erdos749.GlacierChronicle

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Both pairs of opposite endpoints must belong to the same core.
Crossing two distinct, parallel directed edges gives two different
unordered representations. The cap prices each target only once.
-/

def mates (E : Finset Pair) (p : Pair) :=
  E.filter fun q => gap q = gap p

def frames (E : Finset Pair) :=
  E.sigma fun p => (mates E p).erase p

def harvests (F : Finset ℕ) (C : Families) :=
  (support F).filter fun n =>
    ∃ p ∈ solutions F F n, ∃ q ∈ solutions F F n, p ≠ q ∧ p ≠ q.swap ∧
      together C p.1 q.1 ∧ together C q.2 p.2

variable {C₀ : Families} {p : Pair}

lemma mate_count (h : ∀ P ∈ C₀, P ⊆ F) (hd : Deep F C₀ K) (hp : p ∈ edges F C₀) :
    K < (mates (edges F C₀) p).card := by
  obtain ⟨_,hne,P,hm,hx,hy⟩ := mem_filter.mp hp
  refine lt_of_lt_of_le (hd _ hm _ hx _ hy hne) ?_
  apply card_le_card_of_injOn (fun t => (t+(p.1-p.2),t+(p.2-p.1)))
  · intro t ht
    obtain ⟨_,Q,hq,hl,hr⟩ := mem_filter.mp ht
    unfold step at hr
    have hu : t + (p.1-p.2) ∈ Q ∧ t + (p.2-p.1) ∈ Q := by
      rcases le_total p.1 p.2 with he|he
      · simp only [Nat.sub_eq_zero_of_le he,add_zero,zero_add] at hr ⊢
        exact ⟨hl,hr⟩
      · simp only [Nat.sub_eq_zero_of_le he,add_zero] at hr ⊢
        exact ⟨hr,hl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h _ hq hu.1,h _ hq hu.2⟩,
      by dsimp; omega,Q,hq,hu⟩,by simp only [gap]; omega⟩
  · intro x _ y _ he
    exact Nat.add_right_cancel (congrArg Prod.fst he)

lemma frames_lower (h : ∀ P ∈ C₀, P ⊆ F) (hd : Deep F C₀ K) :
    K * (edges F C₀).card ≤ (frames (edges F C₀)).card := by
  rw [frames,card_sigma,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have he := mate_count h hd hp
  rw [card_erase_of_mem (show p ∈ mates (edges F C₀) p from mem_filter.mpr ⟨hp,rfl⟩)]
  omega

def routes (F : Finset ℕ) (C : Families) :=
  (harvests F C).sigma fun n => solutions F F n ×ˢ solutions F F n

lemma cross_inj (F : Finset ℕ) (C : Families) :
    (frames (edges F C)).card ≤ (routes F C).card := by
  let f : (Σ _ : Pair, Pair) → (Σ _ : ℕ, Pair × Pair) :=
    fun z => ⟨z.1.1 + z.2.2,(z.1.1,z.2.2),(z.1.2,z.2.1)⟩
  apply card_le_card_of_injOn f
  · rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ hz
    obtain ⟨hp,hq⟩ := mem_sigma.mp hz
    obtain ⟨hn,hw⟩ := mem_erase.mp hq
    obtain ⟨hc,he⟩ := mem_filter.mp hw
    obtain ⟨hab,h₁⟩ := mem_filter.mp hp
    obtain ⟨huv,h₂⟩ := mem_filter.mp hc
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    simp only [gap] at he
    have he₁ : (a,v) ∈ solutions F F (a+v) := mem_solutions.mpr ⟨⟨ha,hv⟩,rfl⟩
    have he₂ : (b,u) ∈ solutions F F (a+v) :=
      mem_solutions.mpr ⟨⟨hb,hu⟩,by dsimp; omega⟩
    have hh : a+v ∈ harvests F C := by
      refine mem_filter.mpr ⟨mem_support.mpr ⟨a,ha,v,hv,rfl⟩,
        (a,v),he₁,(b,u),he₂,?_,?_,h₁,h₂⟩
      · exact fun h => h₁.1 (congrArg Prod.fst h)
      · intro h
        have hx : a=u := congrArg Prod.fst h
        have hy : v=b := congrArg Prod.snd h
        exact hn (Prod.ext hx.symm hy)
    exact mem_sigma.mpr ⟨hh,mem_product.mpr ⟨he₁,he₂⟩⟩
  · rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ _ ⟨⟨c,d⟩,⟨x,y⟩⟩ _ he
    have ht := congrArg (fun t : Σ _ : ℕ, Pair × Pair => t.2) he
    simp only [f,Prod.mk.injEq] at ht
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := ht
    rfl

theorem crossing (hc : BoundedRep F B) (h : ∀ P ∈ C₀, P ⊆ F) (hd : Deep F C₀ K) :
    (K:ℝ) * (edges F C₀).card ≤ B^2 * (harvests F C₀).card := by
  refine le_trans (Nat.cast_le.mpr ((frames_lower h hd).trans (cross_inj F C₀)) :
    ((K*(edges F C₀).card:ℕ):ℝ) ≤ _) ?_ |>.trans' (le_of_eq (Nat.cast_mul _ _).symm)
  rw [routes,card_sigma,Nat.cast_sum,mul_comm (B^2),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n _ => ?_
  rw [card_product,Nat.cast_mul]
  change reps F n * reps F n ≤ B^2
  rw [← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hc _) _

end Erdos749.Glacier
