import Erdos749.PrismPad
import Erdos749.ExposureFeasibility

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

open Exposure

/-! A small diagonal intensity buys one fewer strict hit.
Other targets use the full strict-pair budget, without an extra
ordered representation at the diagonal. -/

variable {k g c n N : ℕ} {u Z : ℝ} {a : Coin} {v : Draw Bits}

lemma absent (hn : n < N) (hv : v.On (Budget (2*g+1) n N))
    (hm : matchD (2*k+1) a (range N) v) (hd : a.p (n/2) = 0) :
    v.On (Budget (2*g) n N) := by
  let T := (range N).powerset.filter (Budget (2*g+1) n N)
  have ht : v.On (· ∈ T) := hv.weaken fun _ h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩
  have he : v.E (query {n/2}) = 0 := by
    rw [hm _ (singleton_subset_iff.mpr (mem_range.mpr (by omega))) (by simp),
      prod_singleton,hd]
  intro f hf
  rw [← ht.read T]
  refine sum_nonneg fun F hF => ?_
  have h := (mem_filter.mp hF).2
  have hw : 0 ≤ v.E (fun G => if G = F then 1 else 0) :=
    v.pos _ (by intro; split <;> norm_num)
  by_cases hh : n/2 ∈ F
  · have hl : v.E (fun G => if G = F then 1 else 0) ≤ v.E (query {n/2}) := by
      apply hv.mono
      intro G _
      by_cases hg : G = F
      · simp [query,hg,hh]
      simp only [ite_eq_right hg,query]
      split <;> norm_num
    rw [he] at hl
    have hz := le_antisymm hl hw
    simp only [show ∀ y : Bits, @ite ℝ (y = F) (Classical.propDecidable _) 1 0 =
      (if y = F then 1 else 0) from fun y => by split_ifs <;> rfl,hz,zero_mul,le_refl]
  refine mul_nonneg ?_ (hf F ⟨h.1,?_⟩)
  · exact v.pos _ (by intro; split <;> norm_num)
  have hc := h.2
  simp only [ordered,Moment.diag,hh,and_false,↓reduceIte] at hc ⊢
  omega

lemma vertex (z : Params k g u Z) (hk : 0 < k) (hn : n < N)
    (hp : ∀ i, a.p i ≤ z.p/2) (hu : a.total n ≤ u) :
    ∃ v, Draw.On v (Budget (2*g+1) n N) ∧ v.E (Exposure.miss n) ≤ Z+(u-a.total n) ∧
      matchD (2*k+1) a (range N) v := by
  have hb : Blend a.p (fun i => a.p (n-i)) z.p :=
    ⟨z.p0,z.p1,fun i => ⟨a.pos i,hp i⟩,fun i => ⟨a.pos _,hp _⟩⟩
  obtain ⟨w,hw⟩ := fill z hk (slots n) hb hu
  exact read_vertex hn hw

def Protected (a : Coin) (u : ℝ) :=
  (∀ n, a.total n ≤ u) ∧ (∀ i, a.p i ≠ 0 → a.total (2*i) ≤ 1/2)

def slope (a : Coin) (u Z : ℝ) (n : ℕ) := Z+2*(u-a.total n)

theorem supports (z : Params k g u Z) (s : Params k (g-1) (1/2) 1)
    (hk : 0 < k) (hg : 0 < g) (hu : 1 ≤ u) (hz : 0 ≤ Z)
    (hp : ∀ i, a.p i ≤ min (z.p/2) (s.p/2)) (h : Protected a u) (hn : n < N) :
    ∃ v, Draw.On v (Budget (2*g) n N) ∧ v.E (Exposure.miss n) ≤ slope a u Z n ∧
      matchD (2*k+1) a (range N) v := by
  by_cases hd : n%2=0 ∧ a.p (n/2) ≠ 0
  · have he : a.total n ≤ 1/2 := by
      have hh := h.2 _ hd.2
      have : n%2 = 0 := hd.1
      rwa [show 2*(n/2)=n by omega] at hh
    obtain ⟨v,hv,_,hm⟩ := vertex s hk hn (fun i => (le_min_iff.mp (hp i)).2) he
    refine ⟨v,hv.weaken fun F hF => ⟨hF.1,hF.2.trans (by omega)⟩,?_,hm⟩
    have hh : v.E (Exposure.miss n) ≤ 1 := by
      rw [← v.const 1]
      exact hv.mono fun F _ => by unfold Exposure.miss; split <;> norm_num
    unfold slope
    linarith
  obtain ⟨v,hv,he,hm⟩ := vertex z hk hn (fun i => (le_min_iff.mp (hp i)).1) (h.1 n)
  refine ⟨v,?_,he.trans (by unfold slope; linarith [h.1 n]),hm⟩
  by_cases ht : n%2=0
  · exact absent hn hv hm (by tauto)
  apply hv.weaken
  intro F hF
  have hc := hF.2
  refine ⟨hF.1,?_⟩
  simp only [ordered,Moment.diag,ht,false_and,↓reduceIte] at hc ⊢
  omega

lemma wrap (z : Params k g u Z) (s : Params k (g-1) (1/2) 1)
    (hk : 0 < k) (hg : 0 < g) (hu : 1 ≤ u) (hz : 0 ≤ Z)
    (hp : ∀ i, a.p i ≤ min (z.p/2) (s.p/2)) (h : Protected a u) :
    Enveloped (2*k+1) (2*g) a (slope a u Z) := by
  intro n N
  by_cases hn : n < N
  · obtain ⟨v,hv,he,hm⟩ := supports z s hk hg hu hz hp h hn
    exact ⟨v,hv,hm,fun _ => he⟩
  obtain ⟨v,hv,_,hm⟩ := supports z s hk hg hu hz hp h (Nat.lt_succ_self n)
  have he : trim a 0 = a := by cases a; simp [trim]
  exact ⟨v.map (window 0 N),hv.map (fun F hf => window_cap F (.inr hf.2)),
    he ▸ trimmed (K := 0) hm (by omega),fun h' => (hn h').elim⟩

def Cheap (d c : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Coin, ∃ e : ℕ → ℝ, Tendsto a.p atTop (𝓝 0) ∧
    Enveloped d c a e ∧ ∀ᶠ N in atTop, ∑ n ∈ range N, e n < ε*N

lemma Cheap.relax {d d' c' : ℕ} (h : Cheap d c) (hd : d' ≤ d) (hc : c ≤ c') :
    Cheap d' c' := by
  intro ε hε
  obtain ⟨b,e,hb,hs,hm⟩ := h ε hε
  refine ⟨b,e,hb,?_,hm⟩
  intro n N
  obtain ⟨v,hv,hq,hh⟩ := hs n N
  exact ⟨v,hv.weaken fun _ h => ⟨h.1,h.2.trans hc⟩,
    fun _ hu hj => hq _ hu (hj.trans hd),hh⟩

theorem Cheap.no_density_certificate {d : ℕ} (h : Cheap d c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f : ℕ → Bits → ℝ, (∀ n < 2*N, Minorant d c N n (f n)) →
      ∃ F ⊆ range N, ∑ n ∈ range (2*N), f n F < ε*N := by
  obtain ⟨a,e,_,hb,he⟩ := h ε hε
  filter_upwards [he] with N hn
  intro f hf
  obtain ⟨F,hF,h⟩ := hb.choose hf
  exact ⟨F,hF,h.trans_lt hn⟩

end Erdos749.Moment.Prism
