import Erdos749.MosaicCell

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
Each finite patch is a genuine probability law on globally
capped inputs. All the laws reproduce the *same* signed functional
on their respective observable algebras.
-/

open Exposure
variable {a : Coin} {δ σ η : ℝ} {T X D F G B : V} {s R L n : ℕ}

def Allowed (L : ℕ) (F : V) := F ⊆ range L ∧ Safe F

def Reads (L : ℕ) (T B : V) (f : M) :=
  ∀ F G, Allowed L F → Allowed L G → view T B F = view T B G → f F = f G

def Observes (L : ℕ) (T B : V) (f : M) :=
  ∀ F G, Allowed L F → Allowed L G → F ∩ B = G ∩ B →
    (∀ n ∈ T, Quint.reps n F = Quint.reps n G) → f F = f G

def family (L : ℕ) (T B : V) :=
  ((range L).powerset.filter Safe).image (view T B)

lemma splits {z} (hz : z ∈ family L T B) :
    ∃ F, Allowed L F ∧ view T B F = z := by
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hz
  obtain ⟨hf,hg⟩ := mem_filter.mp hF
  exact ⟨F,⟨mem_powerset.mp hf,hg⟩,rfl⟩

lemma Stock.patches (h : Stock a s R δ σ) (ht : T ⊆ range L) (hhT : T.card ≤ s)
    (hb : B ⊆ range L) (hs : B.card + 16*T.card ≤ R) :
    ∃ v : Draw V, v.On (Allowed L) ∧ ∀ f, Reads L T B f → E a R (range L) f = v.E f := by
  let C := family L T B
  choose! g hg using (fun z (hz : z ∈ C) => splits hz)
  let w := fun z => E a R (range L) (cell T B (g z))
  have hw (z) (hz : z ∈ C) : 0 ≤ w z :=
    h.cell_nonneg ht hhT hb hs (hg z hz).1.1 (hg z hz).1.2
  have he (f) (hf : Reads L T B f) :
      E a R (range L) f = ∑ z ∈ C, w z * f (g z) := by
    have hh (F) (hF : F ⊆ range L) (hc : Safe F) :
        f F = (∑ z ∈ C, f (g z) • cell T B (g z)) F := by
      have hv : view T B F ∈ C :=
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr hF,hc⟩)
      rw [Finset.sum_apply,sum_eq_single_of_mem _ hv]
      · have ht' := hg _ hv
        rw [Pi.smul_apply,smul_eq_mul,cell,ite_eq_left ht'.2,mul_one]
        exact (hf _ _ ht'.1 ⟨hF,hc⟩ ht'.2).symm
      · intro z hz hn
        rw [Pi.smul_apply,smul_eq_mul,cell,(hg z hz).2,ite_eq_right hn,mul_zero]
    rw [restrict a hh,map_sum]
    exact sum_congr rfl fun z _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hh : ∑ z ∈ C, w z = 1 := by
    simpa [unit] using (he (fun _ => 1) (fun _ _ _ _ _ => rfl)).symm
  let v := Draw.weighted C w hw hh
  have hv : v.On (· ∈ C) := Draw.on_weighted _ _ _ _ fun _ hz => hz
  exact ⟨v.map g,hv.map (fun z hz => (hg z hz).1),he⟩

lemma reps_iff (i : ℕ) :
    i ∈ Quint.reps n F ↔ i ∈ hits n F ∨ n-i ∈ hits n F ∧ i ≤ n ∨
      2*i = n ∧ i ∈ F := by
  simp only [Quint.reps,hits,mem_filter,mem_range,slot]
  by_cases hi : i ≤ n
  · rw [Nat.sub_sub_self hi]
    by_cases h : 2*i = n
    · rw [show n-i=i by omega];grind
    grind
  grind

lemma lift_reads {f} (h : Observes L T B f) :
    Reads L T (B ∪ T.image (· / 2)) f := by
  intro F G hf hg hv
  obtain ⟨he,hs⟩ := view_eq.mp hv
  have hm (i) (hi : i ∈ B ∪ T.image (· / 2)) : i ∈ F ↔ i ∈ G := by
    have := Finset.ext_iff.mp he i
    simpa only [mem_inter,hi,and_true] using this
  refine h F G hf hg ?_ (fun n hn => ?_)
  · ext i
    by_cases hi : i ∈ B
    · simp [hi,hm i (mem_union_left _ hi)]
    · simp [hi]
  ext i
  rw [reps_iff,reps_iff,hs n hn]
  by_cases he' : 2*i = n
  · rw [hm i (mem_union_right _ (mem_image.mpr ⟨n,hn,by omega⟩))]
  · simp [he']

theorem Stock.joint (h : Stock a s R δ σ) (ht : T ⊆ range L) (hhT : T.card ≤ s)
    (hb : B ⊆ range L) (hs : B.card + 17*T.card ≤ R) :
    ∃ v : Draw V, v.On (Allowed L) ∧ ∀ f, Observes L T B f → E a R (range L) f = v.E f := by
  have hh : T.image (· / 2) ⊆ range L := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.div_le_self n _).trans_lt (mem_range.mp (ht hn)))
  obtain ⟨v,hv,he⟩ := h.patches ht hhT (union_subset hb hh) (by
    have he := (card_union_le B (T.image (· / 2))).trans (Nat.add_le_add_left card_image_le B.card)
    omega)
  exact ⟨v,hv,fun _ hf => he _ (lift_reads hf)⟩

end Erdos749.Moment.Mosaic
