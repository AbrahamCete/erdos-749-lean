import Erdos749.TorrentObstruction

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Turán's bound with an adaptive exclusion rule. At each step the rule may
discard U more points, depending on the entire current independent set.
The loss is linear in U, not a factor on the off-diagonal edge count.
-/

def Admissible (good : Finset ℕ → Prop) (s U : ℕ) :=
  good ∅ ∧ ∀ P : Finset ℕ, good P → P.card ≤ s →
    ∀ W : Finset ℕ, (W.filter fun x => ¬ good (insert x P)).card ≤ U

def FreeOf (bad : ℕ → ℕ → Prop) (P : Finset ℕ) :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ bad x y

def degree (bad : ℕ → ℕ → Prop) (W : Finset ℕ) (x : ℕ) :=
  (W.filter (bad x)).card

def mass (bad : ℕ → ℕ → Prop) (W : Finset ℕ) := ∑ x ∈ W, degree bad W x

variable {bad : ℕ → ℕ → Prop} {good : Finset ℕ → Prop}

lemma part (hd : ∀ y ∈ F, degree bad F x ≤ degree bad F y) :
    degree bad F x ^ 2 + mass bad (F.filter fun y => ¬ bad x y) ≤ mass bad F := by
  let Q := F.filter fun y => ¬ bad x y
  have hm : degree bad F x ^ 2 ≤ ∑ y ∈ F with bad x y, degree bad F y := by
    refine le_trans ?_ (sum_le_sum (f := fun _ => degree bad F x)
      (fun y hy => hd _ (mem_filter.mp hy).1))
    simp [sq,degree]
  have hr : mass bad Q ≤ ∑ y ∈ F with ¬ bad x y, degree bad F y :=
    sum_le_sum fun y _ => card_le_card (filter_subset_filter _ (filter_subset _ _))
  exact (add_le_add hm hr).trans_eq (sum_filter_add_sum_filter_not F _ _)

lemma combine (h : t^2 ≤ k*a) : (t+d)^2 ≤ (k+1)*(d^2+a) := by
  by_cases hk : k=0
  · subst k
    simp at h
    simp [h]
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hk)
  nlinarith only [Nat.mul_le_mul_left (k+1) h, sq_nonneg ((t:ℤ)-k*d)]

lemma harvest (hg : Admissible good s U) (hd : ∀ x, bad x x)
    (hs : ∀ x y, bad x y → bad y x)
    (hn : ∀ G ⊆ F, good G → FreeOf bad G → G.card ≠ s+1)
    (k : ℕ) (P W : Finset ℕ) (hp : P ⊆ F) (hw : W ⊆ F)
    (hu : good P) (hi : FreeOf bad P)
    (hf : ∀ y ∈ W, ∀ z ∈ P, ¬ bad y z) (hc : P.card + k = s) :
    ∃ t : ℕ, W.card ≤ t + (k+1)*U ∧ t^2 ≤ k*mass bad W := by
  induction k generalizing P W with
  | _ =>
    let V := W.filter fun x => good (insert x P)
    have hv : V.card + U ≥ W.card := by
      have hh := hg.2 P hu (by omega) W
      have hh' : V.card + (W.filter fun x => ¬ good (insert x P)).card = W.card :=
        card_filter_add_card_filter_not _
      omega
    by_cases h : V.Nonempty
    · obtain ⟨x,hx,hmin⟩ := V.exists_min_image (degree bad V) h
      obtain ⟨hx',hg'⟩ := mem_filter.mp hx
      have hxp : x ∉ P := fun h => hf x hx' x h (hd x)
      have hi' : FreeOf bad (insert x P) := by
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl|ha₁ <;> rcases mem_insert.mp hb with rfl|hb₁
        · exact (hab rfl).elim
        · exact hf _ hx' _ hb₁
        · exact fun h => hf _ hx' _ ha₁ (hs _ _ h)
        · exact hi _ ha₁ _ hb₁ hab
      have hp' := insert_subset (hw hx') hp
      have hc' := card_insert_of_notMem hxp
      first
      | exact (hn _ hp' hg' hi' (by omega)).elim
      | rename_i k ih
        let Q := V.filter fun y => ¬ bad x y
        have hqw : Q ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
        have hq : ∀ y ∈ Q, ∀ z ∈ insert x P, ¬ bad y z := by
          intro y hy z hz
          rcases mem_insert.mp hz with rfl|hz
          · exact fun h => (mem_filter.mp hy).2 (hs _ _ h)
          · exact hf _ (hqw hy) _ hz
        obtain ⟨t,ht,he⟩ := ih _ _ hp' (hqw.trans hw) hg' hi' hq (by omega)
        have hq' : degree bad V x + Q.card = V.card := card_filter_add_card_filter_not _
        refine ⟨t + degree bad V x, by rw [Nat.succ_mul (k+1) U]; omega, ?_⟩
        refine (combine he).trans (Nat.mul_le_mul_left _ ((part hmin).trans ?_))
        have hv' : V ⊆ W := filter_subset _ _
        exact (sum_le_sum (g := degree bad W)
          (fun y _ => card_le_card (filter_subset_filter _ hv'))).trans
          (sum_le_sum_of_subset_of_nonneg hv' (fun _ _ _ => Nat.zero_le _))
    · have h0 := not_nonempty_iff_eq_empty.mp h
      rw [h0, card_empty, zero_add] at hv
      exact ⟨0, by rw [zero_add,Nat.succ_mul]; omega, by simp⟩

theorem turan (hg : Admissible good s U) (hd : ∀ x, bad x x)
    (hs : ∀ x y, bad x y → bad y x)
    (hn : ∀ G ⊆ F, good G → FreeOf bad G → G.card ≠ s+1) :
    F.card^2 ≤ s * mass bad F + 2*(s+1)*U*F.card := by
  obtain ⟨t,ht,h⟩ := harvest hg hd hs hn s ∅ F (empty_subset _) Subset.rfl hg.1
    (by simp [FreeOf]) (by simp) (by simp)
  have he : F.card^2 ≤ (t+(s+1)*U)*F.card := by rw [sq]; exact Nat.mul_le_mul_right _ ht
  nlinarith only [sq_nonneg ((F.card:ℤ)-t),he,h]

end Erdos749.Glacier
