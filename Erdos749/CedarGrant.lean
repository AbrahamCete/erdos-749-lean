import Erdos749.CedarTrials

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Each physical length has one slope and all shells share one
finite table. The choice is uniform over all pairs up to the cutoff. -/

def Spaced (S : Shell c) := c.H*S.b ∣ S.n

lemma separate (hT : Spaced T) (hS : Spaced S) (h : Near T S) : T = S := by
  apply Shell.inj
  rcases h.1.eq_or_lt with he|he
  · exact he
  · unfold Spaced at hT hS
    rw [h.base] at hT
    have := Orchard.gap hT hS he
    have := Nat.mul_le_mul_right S.b c.high
    have := h.2
    omega

namespace Plan

variable (P : Plan c)

structure Large (p : ℕ) : Prop where
  hp : 2 < p
  levels : 16^c.M ≤ p
  toll : (tax c P.trials)^P.trials ≤ p

theorem rare (h : Far T S s) (hc : P.Valid g) (hp : P.Large p)
    (hT : P.Loaded B T) (hS : P.Loaded B S) (hn : c.M ≤ S.n) :
    (P.clash T S s g B P.trials).card * 16^S.n ≤ (stock B).card := by
  have hp' := (Fact.out : p.Prime).pos
  have hs : 2 ≤ s := by
    have hh := S.many
    by_contra! h'
    have h1 : S.b ≤ 1 := by have := h.base;omega
    have h2 := Nat.mul_le_mul_left c.M h1
    omega
  have hm : 16^S.n ≤ p^s :=
    (Nat.pow_le_pow_right (by decide : 0 < 16) (S.many.le.trans
      (Nat.mul_le_mul_left _ h.base))).trans (by rw [pow_mul];exact Nat.pow_le_pow_left hp.levels _)
  let A := (P.clash T S s g B P.trials).card
  let L := (stock B).card
  let w := 48*P.stride*P.stride*s
  have hb : A * (p^(s/2))^P.trials ≤ p^w * (L * (tax c P.trials)^P.trials) :=
    P.clash_bound h hc hT hS _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p^(s/2))^P.trials by positivity)
  calc
    A * 16^S.n * (p^(s/2))^P.trials = A * (p^(s/2))^P.trials * 16^S.n := by ac_rfl
    _ ≤ p^w * (L * (tax c P.trials)^P.trials) * p^s := Nat.mul_le_mul hb hm
    _ = L * (p^w * ((tax c P.trials)^P.trials * p^s)) := by ac_rfl
    _ ≤ L * (p^w * (p^1 * p^s)) := by
      rw [pow_one]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp.toll))
    _ ≤ L * (p^(s/2))^P.trials := by
      rw [← pow_add,← pow_add,← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp' (P.enough hs))

def alarm (G : Finset (Shell c)) (g : ℕ → ZMod p) (B : Finset (Address p)) (S : Shell c) :=
  (Canopy.older G S).biUnion fun T => P.clash T S (watch T S) g B P.trials

lemma low (hc : P.Valid g) (hp : P.Large p)
    (hb : ∀ S ∈ G, P.Loaded B S) (hu : S ∈ G) (hn : c.M ≤ S.n) :
    (P.alarm G g B S).card * 2^(S.n+2) ≤ (stock B).card := by
  have hh : (P.alarm G g B S).card * 16^S.n ≤ (Canopy.older G S).card * (stock B).card := by
    apply union_bound
    intro T ht
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    exact P.rare (watched ht') hc hp (hb _ ht) (hb _ hu) hn
  have hpow : 2^(S.n+2)*(Canopy.older G S).card ≤ 16^S.n := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ ((Canopy.older_size G S).trans Nat.lt_two_pow_self.le)
      _ = 2^(S.n+2+S.n) := (pow_add _ _ _).symm
      _ ≤ 2^(4*S.n) := Nat.pow_le_pow_right (by decide) (by have := S.np;omega)
      _ = _ := pow_mul 2 4 S.n
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < 16 by decide) S.n)
  calc
    _ = (P.alarm G g B S).card * 16^S.n * 2^(S.n+2) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hh
    _ = (stock B).card * (2^(S.n+2)*(Canopy.older G S).card) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

def Safe (G : Finset (Shell c)) (g : ℕ → ZMod p) (f : Table p) :=
  ∀ T ∈ G, ∀ S ∈ G, T.n ≤ S.n → ∀ t : Tape p, ∀ W ⊆ words p T.n,
    Fixed W (P.demand T S g f t) → W.card ≤ P.cap

lemma safety (hc : P.Valid g) (hp : P.Large p) (hw : ∀ S ∈ G, Spaced S)
    (hf : f ∈ stock B) (ha : f ∉ G.biUnion (P.alarm G g B)) : P.Safe G g f := by
  intro T ht S hs hn t W hW he
  rcases Canopy.path hn with hh|hh
  · obtain rfl := separate (hw T ht) (hw S hs) hh
    exact (hc.diagonal hp.hp hW he).trans (Nat.le_mul_of_pos_right _ P.trials_pos)
  · have h := watched hh
    have hu : f ∉ P.clash T S (watch T S) g B P.trials :=
      fun h' => ha (mem_biUnion.mpr ⟨S,hs,mem_biUnion.mpr
        ⟨T,mem_filter.mpr ⟨ht,hh⟩,h'⟩⟩)
    apply count_bind (hc.head h he)
    intro V hv hf'
    exact P.clear h hf hu ⟨hv.trans hW,hf'⟩ (he.subset hv)

theorem grant (hc : P.Valid g) (hp : P.Large p) (hw : ∀ S ∈ G, Spaced S)
    (hn : ∀ S ∈ G, c.M ≤ S.n) : ∃ f, P.Safe G g f := by
  let B := world G p
  have he := Orchard.geometric (k:=0) (f:=Shell.n)
    (show Function.Injective (Shell.n (c:=c)) from fun _ _ h => Shell.inj h)
    (B:=P.alarm G g B) (U:=G) (fun _ _ => Nat.zero_le _)
    (fun S hs => P.low hc hp (fun _ hu => P.full hu) hs (hn S hs))
  have hr : 0 < (stock B).card := tables_pos _ univ_nonempty
  have ht : ¬ stock B ⊆ G.biUnion (P.alarm G g B) :=
    fun h => by have := card_le_card h;omega
  obtain ⟨f,hf,hh⟩ := not_subset.mp ht
  exact ⟨f,P.safety hc hp hw hf hh⟩

end Plan

end Erdos749.Cedar
