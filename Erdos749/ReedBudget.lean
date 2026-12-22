import Erdos749.ReedFork

/-! A common schedule of bills for the one-, two- and three-vertex tests. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Draw
open Real

variable {V I : Type*}

def uniform (T : Finset V) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) : Draw V :=
  ⟨T, fun _ => p, fun _ => hp, fun _ => hq⟩

theorem uniform_mass (T : Finset V) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {G : Finset I} {U : I → Finset V} {r : ℕ} (h : ∀ i ∈ G, #(U i) = r) :
    (uniform T hp hq).mass G U = #G * p ^ r := by
  unfold mass
  calc
    _ = ∑ _ ∈ G, p ^ r := sum_congr rfl fun i hi => by
      simp only [chance, uniform, prod_const, h i hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

variable (D : Draw V)

def pay (F : Finset I) (w : I → Finset V → ℝ) (S : Finset V) :=
  ∑ i ∈ F, w i S

lemma pay_nonneg (F : Finset I) (w : I → Finset V → ℝ) (S : Finset V)
    (hn : ∀ i ∈ F, 0 ≤ w i S) : 0 ≤ pay F w S :=
  sum_nonneg hn

lemma pay_one {F : Finset I} {w : I → Finset V → ℝ} {S : Finset V}
    (hn : ∀ i ∈ F, 0 ≤ w i S) {i : I} (hi : i ∈ F) : w i S ≤ pay F w S :=
  single_le_sum hn hi

lemma pay_avg {F : Finset I} {w : I → Finset V → ℝ} {A : ℝ}
    (h : ∀ i ∈ F, D.avg (w i) ≤ A) : D.avg (pay F w) ≤ #F * A := by
  unfold pay
  rw [sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h

variable {p t L : ℝ} {T : Finset V} {d m k n : ℕ}

def alone (X : Finset V) (L : ℝ) := D.fee X (fun x => {x}) 1 L

def bill (G : Net V) (t L : ℝ) (S : Finset V) :=
  D.fee G id 1 L S + D.fee (forks G D.pool) id t L S

lemma alone_pos (X : Finset V) (L : ℝ) (S : Finset V) : 0 ≤ D.alone X L S :=
  D.fee_pos _ _ zero_le_one _ _

lemma bill_pos (G : Net V) (ht : 0 ≤ t) (L : ℝ) (S : Finset V) : 0 ≤ D.bill G t L S :=
  add_nonneg (D.fee_pos _ _ zero_le_one _ _) (D.fee_pos _ _ ht _ _)

lemma alone_avg {X : Finset V} (hx : X ⊆ D.pool) (L : ℝ) :
    D.avg (D.alone X L) ≤ exp (-L) :=
  D.cheap _ _ zero_le_one _ fun _ h => singleton_subset_iff.mpr (hx h)

lemma bill_avg {G : Net V} (hg : ∀ a ∈ G, a ⊆ D.pool) (ht : 0 ≤ t) (L : ℝ) :
    D.avg (D.bill G t L) ≤ 2 * exp (-L) := by
  unfold bill
  rw [add,two_mul]
  exact add_le_add (D.cheap _ _ zero_le_one _ hg)
    (D.cheap _ _ ht _ fun _ h => forks_inside hg h)

lemma alone_cap (hp : 0 ≤ p) (hq : p ≤ 1) {X S : Finset V} (hx : #X ≤ n)
    (hm : L + (exp 1 - 1) * (n * p) ≤ m)
    (hf : (uniform T hp hq).alone X L S < 1) : #(S ∩ X) ≤ m := by
  have hj : S ∩ X ∈ lists X (fun x => {x}) := by
    refine (mem_lists _ _).mpr ⟨inter_subset_right,?_⟩
    exact fun _ _ _ _ he => disjoint_singleton.mpr he
  have hi := (uniform T hp hq).funded X (fun x => {x}) zero_le_one hf hj
    (fun _ h => singleton_subset_iff.mpr (mem_inter.mp h).1)
  rw [one_mul,uniform_mass T hp hq (r:=1) (fun _ _ => card_singleton _),pow_one] at hi
  have hh : (#X : ℝ) * p ≤ n * p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hp
  have ho := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (one_le_exp zero_le_one))
  exact_mod_cast (show (#(S ∩ X) : ℝ) ≤ m by linarith)

lemma edges_bound {G : Net V} (ht : ∀ a ∈ G, a ⊆ T) (hc : ∀ a ∈ G, #a = 2)
    (hd : ∀ x ∈ T, #(atPoint G x) ≤ d) : #G ≤ #T * d := by
  have hu : G ⊆ T.biUnion (atPoint G) := by
    intro a ha
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [hc _ ha]; norm_num : 0 < #a)
    exact mem_biUnion.mpr ⟨x,ht a ha hx,mem_atPoint.mpr ⟨ha,hx⟩⟩
  exact (card_le_card hu).trans (card_biUnion_le_card_mul _ _ _ hd)

lemma payday (hp : 0 ≤ p) (hq : p ≤ 1) (ht : 0 < t)
    {G J : Net V} {S : Finset V} {b r : ℕ} (hc : ∀ a ∈ G, #a = r) (hb : #G ≤ b)
    (hm : L + (exp t - 1) * (b * p ^ r) ≤ t * m)
    (hf : (uniform T hp hq).fee G id t L S < 1)
    (hj : J ∈ lists G id) (hw : ∀ a ∈ J, a ⊆ S) : #J ≤ m := by
  have hi := (uniform T hp hq).funded G id ht.le hf hj hw
  rw [uniform_mass T hp hq (U:=id) hc] at hi
  have hh : (#G : ℝ) * p ^ r ≤ b * p ^ r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (pow_nonneg hp _)
  have he := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (one_le_exp ht.le))
  have hs : t * #J ≤ t * m := by linarith
  exact_mod_cast (le_of_mul_le_mul_left hs ht)

lemma bill_cap (hp : 0 ≤ p) (hq : p ≤ 1) (ht : 0 < t) {G : Net V} {S : Finset V}
    (ha : ∀ a ∈ G, a ⊆ T) (hc : ∀ a ∈ G, #a = 2)
    (hd : ∀ x ∈ T, #(atPoint G x) ≤ d)
    (hm : L + (exp 1 - 1) * (↑(#T * d) * p ^ 2) ≤ m)
    (hk : L + (exp t - 1) * (↑(#T * (d*d)) * p ^ 3) ≤ t * k)
    (hf : (uniform T hp hq).bill G t L S < 1) :
    #(live G S) ≤ m + k * 3 * d := by
  obtain ⟨J,hj,hjs,M,hM,hMs,he⟩ := prune ha hc hd S
  unfold bill at hf
  have he₁ := (uniform T hp hq).fee_pos G id zero_le_one L S
  have he₂ := (uniform T hp hq).fee_pos (forks G T) id ht.le L S
  change (uniform T hp hq).fee G id 1 L S +
    (uniform T hp hq).fee (forks G T) id t L S < 1 at hf
  have h₁ := payday hp hq (T:=T) (S:=S) zero_lt_one hc (edges_bound ha hc hd)
    (m:=m) (by rwa [one_mul]) (by linarith) hM hMs
  have h₂ := payday hp hq (T:=T) (S:=S) ht (fun _ h => (mem_forks.mp h).2)
    (forks_bound hd) hk (by linarith) hj hjs
  exact he.trans (Nat.add_le_add h₁ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)))

end Draw

end Erdos749.Reed
