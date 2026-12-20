import Erdos749.CanopyContexts

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}
variable {U : Finset (Tape p)} {B : Finset (Address p)} {V : Finset (Table p)}
variable {r₀ : Pattern p}

def Config.trials (c : Config) := 128*c.H
def Config.cap (c : Config) := c.prefixBound * c.trials

lemma Config.price (c : Config) (hs : 2 ≤ s) :
    42*(c.H*s) + (1+s) ≤ s/2 * c.trials := by
  have hh : s ≤ 3*(s/2) := by omega
  have ht := Nat.mul_le_mul_left c.H hh
  have hl := Nat.mul_le_mul_right s c.high
  rw [show c.H * (3*(s/2)) = 3*(s/2*c.H) by ring] at ht
  rw [trials, show s/2 * (128*c.H) = 128*(s/2*c.H) by ring]
  omega

structure ReadyPrime (c : Config) (p : ℕ) : Prop where
  hp : 2 < p
  levels : 16^c.M ≤ p
  tax : (c.tax c.trials)^c.trials ≤ p

theorem rare (h : Far T S s) (hc : Curve c.limit g) (hp : ReadyPrime c p)
    (hT : Loaded B T) (hS : Loaded B S) (hn : c.M ≤ S.n) :
    (conflict T S s g B c.trials).card * 16^S.n ≤ (stock B).card := by
  have hp' : 0 < p := by have := hp.hp; omega
  have hs : 2 ≤ s := by
    have hh := S.many
    by_contra! h'
    have h1 : S.b ≤ 1 := by have := h.base; omega
    have h2 := Nat.mul_le_mul_left c.M h1
    omega
  have hm : 16^S.n ≤ p^s :=
    (Nat.pow_le_pow_right (by decide : 0 < 16) (S.many.le.trans
      (Nat.mul_le_mul_left _ h.base))).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hp.levels _)
  let A := (conflict T S s g B c.trials).card
  let L := (stock B).card
  have hb : A * (p^(s/2))^c.trials ≤ p^(42*(c.H*s)) * (L * (c.tax c.trials)^c.trials) :=
    conflict_bound h hc hp.hp hT hS _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p^(s/2))^c.trials by positivity)
  calc
    A * 16^S.n * (p^(s/2))^c.trials = A * (p^(s/2))^c.trials * 16^S.n := by ac_rfl
    _ ≤ p^(42*(c.H*s)) * (L * (c.tax c.trials)^c.trials) * p^s := Nat.mul_le_mul hb hm
    _ = L * (p^(42*(c.H*s)) * ((c.tax c.trials)^c.trials * p^s)) := by ac_rfl
    _ ≤ L * (p^(42*(c.H*s)) * (p^1 * p^s)) := by
      rw [pow_one]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp.tax))
    _ ≤ L * (p^(s/2))^c.trials := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp' (c.price hs))

def watch (T S : Shell c) := if h : ∃ s, Far T S s then h.choose else 0
def older (U : Finset (Shell c)) (S : Shell c) := U.filter fun T => ∃ s, Far T S s

lemma watched (h : ∃ s, Far T S s) : Far T S (watch T S) := by
  rw [watch, dite_eq_left h]
  exact h.choose_spec

lemma older_size (U : Finset (Shell c)) (S : Shell c) : (older U S).card ≤ S.n := by
  refine le_trans ?_ (card_range S.n).le
  apply card_le_card_of_injOn Shell.n
  · intro T ht
    exact mem_range.mpr (watched (mem_filter.mp ht).2).lt
  · exact fun _ _ _ _ h => Shell.inj h

def alarm (U : Finset (Shell c)) (g : ℕ → ZMod p) (B : Finset (Address p)) (S : Shell c) :=
  (older U S).biUnion fun T => conflict T S (watch T S) g B c.trials

lemma alarm_size {G : Finset (Shell c)} (hc : Curve c.limit g) (hp : ReadyPrime c p)
    (hb : ∀ S ∈ G, Loaded B S) (hu : S ∈ G) (hn : c.M ≤ S.n) :
    (alarm G g B S).card * 2^(S.n + 2) ≤ (stock B).card := by
  have hh : (alarm G g B S).card * 16^S.n ≤ (older G S).card * (stock B).card := by
    apply union_bound
    intro T ht
    obtain ⟨ht, ht'⟩ := mem_filter.mp ht
    exact rare (watched ht') hc hp (hb _ ht) (hb _ hu) hn
  have hpow : 2^(S.n + 2) * (older G S).card ≤ 16^S.n := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ ((older_size G S).trans Nat.lt_two_pow_self.le)
      _ = 2^(S.n + 2 + S.n) := (pow_add _ _ _).symm
      _ ≤ 2^(4*S.n) := Nat.pow_le_pow_right (by decide) (by have := S.np; omega)
      _ = _ := pow_mul 2 4 S.n
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < 16 by decide) S.n)
  calc
    _ = (alarm G g B S).card * 16^S.n * 2^(S.n + 2) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hh
    _ = (stock B).card * (2^(S.n + 2) * (older G S).card) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

end Erdos749.Canopy
