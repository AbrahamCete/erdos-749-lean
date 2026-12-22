import Erdos749.CedarGrant

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Encode with the same carry-free radix and length tags as
Canopy. Here the homogeneous graph and the shift table are new. -/

structure Batch (P : Plan c) (p e : ℕ) [Fact p.Prime] where
  hp : P.Large p
  lo : 2^e ≤ p
  hi : p ≤ 2^(e+2)
  g : ℕ → ZMod p
  valid : P.Valid g

def Plan.threshold (P : Plan c) :=
  4 + 16^c.M + (Plan.tax c P.trials)^P.trials + (P.allowance+1)

theorem batch (he : P.threshold ≤ e) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, Nonempty (Batch P p e) := by
  let p := Cascade.ambient e
  have hh := Cascade.ambient_bounds e
  have hp : P.threshold ≤ p := he.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans hh.2.1.le))
  have hb : p ≤ 2^(e+2) := by
    have hu : 4*p ≤ 2^(e+4) := hh.2.2
    rw [show e+4 = e+2+2 by omega,pow_add _ (e+2)] at hu
    omega
  have hf : Fact p.Prime := ⟨hh.1⟩
  have hp' : 2^e ≤ p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans hh.2.1.le
  unfold Plan.threshold at hp
  have hc := P.valid (p:=p) ((Nat.le_add_left _ _).trans hp)
  have ht := (Nat.le_add_right _ _).trans hp
  have hl := (Nat.le_add_right _ _).trans ht
  have h4 : 4 ≤ p := (Nat.le_add_right _ _).trans hl
  exact ⟨p,hf,⟨⟨⟨lt_of_lt_of_le (by decide : 2 < 4) h4,(Nat.le_add_left _ _).trans hl,
    (Nat.le_add_left _ _).trans ht⟩,hp',hb,_,hc⟩⟩⟩

namespace Batch

variable (q : Batch P p e)

def emit (f : Table p) (S : Shell c) (x : Tape p) :=
  publish e S.n x (P.check S q.g f x)

def sequence (f : Table p) (G : Finset (Shell c)) : Set ℕ :=
  {N | ∃ S ∈ G, ∃ x ∈ words p S.n, N = q.emit f S x}

lemma emission {u v : Tape p} (hx : x ∈ words p S.n) (hy : y ∈ words p T.n)
    (hu : u ∈ words p S.n) (hv : v ∈ words p T.n)
    (he : q.emit f S x + q.emit f T y = q.emit f S u + q.emit f T v) :
    x + y = u + v ∧
      P.check S q.g f x + P.check T q.g f y = P.check S q.g f u + P.check T q.g f v :=
  read_sums q.hi hx (P.check_mem S _ _ _) hy (P.check_mem T _ _ _)
    hu (P.check_mem S _ _ _) hv (P.check_mem T _ _ _) he

lemma emit_inj (f : Table p) (S : Shell c) :
    Set.InjOn (q.emit f S) (words p S.n) := by
  intro x hx y hy he
  exact add_right_cancel (q.emission hx hx hy hx (congrArg (· + q.emit f S x) he)).1

lemma count (f : Table p) (hs : S ∈ G) (hl : 2^(Orchard.bits e * S.n) ≤ N) :
    p^S.n ≤ (Erdos749.box (q.sequence f G) N).card := by
  rw [← words_card]
  apply card_le_card_of_injOn _ _ (q.emit_inj f S)
  intro x hx
  exact Erdos749.mem_box.mpr ⟨(publish_lt _ _ _ _).trans_le hl, S, hs, x, hx, rfl⟩

lemma represented {z : ℕ × ℕ} (hz : z ∈ fibers (q.sequence f G) N) :
    ∃ T ∈ G, ∃ S ∈ G, T.n ≤ S.n ∧ ∃ x ∈ words p T.n, ∃ y ∈ words p S.n,
      q.emit f T x + q.emit f S y = N ∧
      (z = (q.emit f T x, q.emit f S y) ∨ z = (q.emit f S y, q.emit f T x)) := by
  obtain ⟨he, ⟨T, ht, x, hx, ha⟩, S, hs, y, hy, hb⟩ := mem_fibers.mp hz
  rw [ha, hb] at he
  rcases le_total T.n S.n with hn | hn
  · exact ⟨T, ht, S, hs, hn, x, hx, y, hy, he, .inl (Prod.ext ha hb)⟩
  exact ⟨S, hs, T, ht, hn, y, hy, x, hx, (add_comm _ _).trans he, .inr (Prod.ext ha hb)⟩

def row (f : Table p) (T S : Shell c) (t : Tape p) (N : ℕ) :=
  (words p T.n).filter fun x => t - x ∈ words p S.n ∧ q.emit f T x + q.emit f S (t - x) = N

def value (f : Table p) (T S : Shell c) (t x : Tape p) :=
  (q.emit f T x, q.emit f S (t - x))

lemma row_bound (hf : P.Safe G q.g f) (ht : T ∈ G) (hs : S ∈ G)
    (hn : T.n ≤ S.n) (t : Tape p) (N : ℕ) : (q.row f T S t N).card ≤ P.cap := by
  apply hf T ht S hs hn t _ (filter_subset _ _)
  intro x hx y hy
  obtain ⟨hx, hx', he⟩ := mem_filter.mp hx
  obtain ⟨hy, hy', he'⟩ := mem_filter.mp hy
  exact (q.emission hx hx' hy hy' (he.trans he'.symm)).2

theorem cap (hf : P.Safe G q.g f) (N : ℕ) : sumRep (q.sequence f G) N ≤ 2*P.cap := by
  rw [sumRep_eq]
  rcases (fibers (q.sequence f G) N).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  obtain ⟨T, ht, S, hs, hn, x, hx, y, hy, he, -⟩ := q.represented hz
  let V := (q.row f T S (x + y) N).image (q.value f T S (x + y))
  have hc : V.card ≤ (q.row f T S (x + y) N).card := card_image_le
  have put {a b} (ha : a ∈ words p T.n) (hb : b ∈ words p S.n)
      (e : q.emit f T a + q.emit f S b = N) :
      (q.emit f T a, q.emit f S b) ∈ V := by
    have hh := (q.emission hx hy ha hb (he.trans e.symm)).1
    have hs' : x + y - a = b := by rw [hh, add_sub_cancel_left]
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, by rw [hs']; exact ⟨hb, e⟩⟩,
      by rw [value, hs']⟩
  have all {w} (hw : w ∈ fibers (q.sequence f G) N) :
      ∃ a ∈ words p T.n, ∃ b ∈ words p S.n, q.emit f T a + q.emit f S b = N ∧
        (w = (q.emit f T a, q.emit f S b) ∨ w = (q.emit f S b, q.emit f T a)) := by
    obtain ⟨R, -, L, -, hrl, a, ha, b, hb, e, ee⟩ := q.represented hw
    have hh := Cascade.lengths hn hrl (((add_comm _ _).trans he).trans
      ((add_comm _ _).trans e).symm)
    have h1 := Shell.inj hh.1
    have h2 := Shell.inj hh.2
    subst L R
    exact ⟨a, ha, b, hb, e, ee⟩
  have hv : fibers (q.sequence f G) N ⊆ V ∪ V.image Prod.swap := by
    intro w hw
    obtain ⟨a, ha, b, hb, e, rfl | rfl⟩ := all hw
    · exact mem_union_left _ (put ha hb e)
    · exact mem_union_right _ (mem_image_of_mem Prod.swap (put ha hb e))
  have hh := hc.trans (q.row_bound hf ht hs hn _ _)
  rw [two_mul]
  exact (card_le_card hv).trans
    ((card_union_le _ _).trans (Nat.add_le_add hh (card_image_le.trans hh)))

end Batch

end Erdos749.Cedar
