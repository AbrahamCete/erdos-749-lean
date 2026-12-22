import Erdos749.GlacierCost

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
The core theorem. No cap assumption is needed for the finite inequality.
Every surviving ordered pair lies in a whole admissible pattern, and
its displacement has more than K surviving realizations.
-/

def together (C : Families) (x y : ℕ) :=
  x ≠ y ∧ ∃ P ∈ C, x ∈ P ∧ y ∈ P

def edges (F : Finset ℕ) (C : Families) := flagged (together C) F

def Core (F S : Finset ℕ) (good : Finset ℕ → Prop) (s : ℕ)
    (veto : ListAt) (K : ℕ) (C : Families) :=
  (∀ P ∈ C, Pattern F S good s veto P) ∧ Deep F C K

def drag (s U : ℕ) := s + 2*(s+1)*U

variable {good : Finset ℕ → Prop} {veto : ListAt} {C₀ : Families}

lemma Pattern.subset {P : Finset ℕ} (h : Pattern F S good s veto P) : P ⊆ F := by
  obtain ⟨i,_,hi⟩ := h.1
  exact hi.trans (filter_subset _ _)

lemma swapped {z : Pair} (h : z ∈ edges F C₀) : z.swap ∈ edges F C₀ := by
  obtain ⟨hp,hn,P,hp',hx,hy⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,Ne.symm hn,P,hp',hy,hx⟩

lemma cover (F S : Finset ℕ) (good : Finset ℕ → Prop) (s K : ℕ) (veto : ListAt)
    : ∃ C : Families, Core F S good s veto K C ∧
        ∃ tax : ListAt, (∀ d, (tax d).card ≤ K) ∧
          ∀ P, Pattern F S good s veto P →
            FreeOf (banned tax) P → P ∈ C := by
  let base := F.powerset.filter (Pattern F S good s veto)
  have hc : ∀ P ∈ base, P ⊆ F := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  obtain ⟨D,⟨tax,ht,hh⟩,hD⟩ := peel hc K
  refine ⟨keep base D,⟨fun _ h => (mem_filter.mp (mem_filter.mp h).1).2,hD⟩,
    tax,ht,fun P hp hf => ?_⟩
  have hb : P ∈ base := mem_filter.mpr ⟨mem_powerset.mpr hp.subset,hp⟩
  refine mem_filter.mpr ⟨hb,?_⟩
  by_contra hn
  obtain ⟨x,hx,y,hy,he,_,ha⟩ := hh _ hb hn
  exact hf _ hx _ hy he (.inr ha)

theorem extraction (F S : Finset ℕ) (hg : Admissible good s U) (hs : 1 ≤ s)
    (hv : ∀ d, (veto d).card ≤ T) (K : ℕ) :
    ∃ C : Families, Core F S good s veto K C ∧
      ∑ i ∈ pairSum F S, (window F S i).card^2 ≤
        (s*(T+K)*S.card + drag s U*F.card + s*(edges F C).card)*S.card := by
  obtain ⟨C,hc,tax,ht,hh⟩ := cover F S good s K veto
  let debit := fun d => veto d ∪ tax d
  let E := edges F C
  let bad := block debit E
  have hb : ∀ d, (debit d).card ≤ T+K :=
    fun d => (card_union_le _ _).trans (Nat.add_le_add (hv d) (ht d))
  have hd : ∀ x, bad x x := fun _ => .inl (.inl rfl)
  have hsym (x y) (h : bad x y) : bad y x := by
    rcases h with h|h
    · exact .inl (banned_symm _ _ _ h)
    · exact .inr (swapped h)
  have hn (i) (hi : i ∈ pairSum F S) (P) (hp : P ⊆ window F S i) (h : good P)
      (hf : FreeOf bad P) (hsize : P.card=s+1) : False := by
    have hu : FreeOf (banned veto) P ∧ FreeOf (banned tax) P := by
      constructor
      · intro x hx y hy he hz
        exact hf x hx y hy he (.inl (.inr (mem_union.mpr (.inl (hz.resolve_left he)))))
      · intro x hx y hy he hz
        exact hf x hx y hy he (.inl (.inr (mem_union.mpr (.inr (hz.resolve_left he)))))
    have hw : Pattern F S good s veto P := ⟨⟨i,hi,hp⟩,h,hsize,hu.1⟩
    have hm := hh P hw hu.2
    obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp (show 1 < P.card by omega)
    exact hf _ hx _ hy he (.inr (mem_filter.mpr
      ⟨mem_product.mpr ⟨hw.subset hx,hw.subset hy⟩,he,P,hm,hx,hy⟩))
  refine ⟨C,hc,(sum_le_sum fun i hi => turan hg hd hsym (hn i hi)).trans ?_⟩
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,size_total]
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left s (bill F S E hb)) _).trans_eq ?_
  unfold drag E
  ring

theorem finite (hd : 0 ≤ δ) (h : Coverage δ A H N) (hS : S ⊆ range H) (h₀ : S.Nonempty)
    (hg : Admissible good s U) (hs : 1 ≤ s) (hv : ∀ d, (veto d).card ≤ T) (K : ℕ) :
    ∃ C : Families, Core (box A N) S good s veto K C ∧
      (pressure δ A H N / π - s * (T+K : ℕ)) * S.card ≤
        drag s U * preCount A N + s * (edges (box A N) C).card := by
  obtain ⟨C,hc,he⟩ := extraction (box A N) S hg hs hv K
  have hn := pressure_gram hd h hS (f := fun _ => 1) (fun _ _ => zero_le_one)
  rw [squares] at hn
  replace hn := hn.trans (Nat.cast_le.mpr he)
  simp only [totalMass,sum_const,nsmul_eq_mul,mul_one] at hn
  push_cast at hn ⊢
  refine ⟨C,hc,?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < S.card from Nat.cast_pos.mpr (card_pos.mpr h₀))
  change _ ≤ ((drag s U:ℝ) * (box A N).card + _) * _
  linarith only [hn]

end Erdos749.Glacier
