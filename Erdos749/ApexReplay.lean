import Erdos749.ApexAlgebra

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

variable {P L : Form} {f g : Script}

lemma Low.replay (hf : Low n d (2^s) f) (h : Ready d s L)
    (hw : Window C d n U (coins d s).p P) : cut L n (actual n f) = P (clear f) := by
  induction hf with
  | @basic X T hx ht hu hv =>
    rw [actual_basic ht,prefix_vacant L ht hx,h.oracle.eval hv hu,clear_basic]
    split
    · simp [hw.read hx hu]
    simp
  | add h₁ h₂ e₁ e₂ =>
    rw [show actual n (_ + _) = actual n _ + actual n _ from rfl,
      show clear (_ + _) = clear _ + clear _ from rfl,map_add,map_add,e₁,e₂]
  | scale c _ he =>
    rw [show actual n (c • _) = c • actual n _ from rfl,
      show clear (c • _) = c • clear _ from rfl,map_smul,map_smul,he]

/-- Every window has a *genuine* distribution. Substituting zero for
all holes in any bidegree-(d,2^s) expression gives exactly the signed
expectation of that expression on actual vertex/absence patterns. -/
theorem Ready.replay (h : Ready d s L) (n) (ht : T.card ≤ 2^width d s) :
    ∃ P, Window (bill d (width d s)) d n T (coins d s).p P ∧
      ∀ f, Low n d (2^s) f → cut L n (actual n f) = P (clear f) := by
  obtain ⟨P,hh⟩ := h.window n T ht
  exact ⟨P,hh,fun _ hf => hf.replay h hh⟩

lemma Check.raise (h : Check C n T F) (hc : C ≤ k) : Check k n T F :=
  ⟨h.1,fun i hi => ⟨(h.2 i hi).1.trans hc,(h.2 i hi).2⟩⟩

lemma Ready.positive (h : Ready d s L) (hf : Low n d (2^s) f) (ht : T.card ≤ 2^width d s)
    (he : ∀ F, Check (price d s) n T F → 0 ≤ f F ∅) :
    0 ≤ cut L n (actual n f) := by
  obtain ⟨P,hw,hg⟩ := h.replay n ht
  rw [hg f hf]
  exact hw.positive fun F hh => he F (hh.raise (by unfold price;omega))

lemma Ready.square (h : Ready d s L) (hf : Low n a b f) (ha : 2*a ≤ d) (hb : 2*b ≤ 2^s) :
    0 ≤ cut L n (fun F => (f F (Packets.holes F n))^2) := by
  exact h.positive (hf.square.mono ha hb) (T := ∅) (by simp) (fun F _ => sq_nonneg _)

lemma Ready.vanish (h : Ready d s L) (hf : Low n d (2^s) f) (he : ∀ F, f F ∅ = 0) :
    cut L n (actual n f) = 0 := by
  obtain ⟨P,_,hg⟩ := h.replay n (T := ∅) (by simp)
  have hc : clear f = 0 := funext he
  rw [hg _ hf,hc,map_zero]

lemma Ready.all_prefixes (h : Ready d s L) (hm : m ≤ n) :
    cut L n (fun F => ((Packets.holes F m).card:ℝ)) = 0 := by
  have he : (fun F => ((Packets.holes F m).card:ℝ)) =
      ∑ i ∈ range m, vacant {i} ∅ := by
    ext F
    have hg : Packets.holes F m =
        (range m).filter (fun i => Omit {i} F) := by
      ext i
      refine Finset.mem_sdiff.trans (Iff.trans ?_ Finset.mem_filter.symm)
      simp [Packets.mem_support,Omit]
    rw [hg,card_filter,Finset.sum_apply]
    push_cast
    simp [vacant]
  rw [he,map_sum]
  exact sum_eq_zero fun i hi => h.no_misses
    (singleton_subset_iff.mpr ((range_mono hm) hi)) (singleton_nonempty _) (empty_subset _)
    (by simpa using (Nat.one_le_two_pow (n:=s))) (by simp)

end Erdos749.Moment.Apex
