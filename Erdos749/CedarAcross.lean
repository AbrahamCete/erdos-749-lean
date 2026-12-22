import Erdos749.CedarTower

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! Coordinate tests on a contiguous interval. No choice of a
particular indexing of the functionals will be needed. -/

variable {I : Type} {A : I → Tape p} {V' : Submodule (Sky p) (I → Sky p)}

def Across (b : Rod) (l : Leaf) (A : I → Tape p)
    (V : Submodule (Sky p) (I → Sky p)) := ∀ a, l.a ≤ a → b.size ∣ a-l.a → a+b.size ≤ l.stop →
      (fun i => scan b (clip a b.size (A i))) ∈ V

def Meets (l u v : Leaf) := l.a = v.a ∧ l.stop = u.a ∧ u.stop = v.stop

lemma Meets.size (h : Meets l u v) : v.b = l.b+u.b := by
  unfold Meets Leaf.stop at h; omega

lemma Meets.left (h : Meets l u v) : l.Inside v := by
  unfold Meets Leaf.stop at h; unfold Leaf.Inside Leaf.stop;omega

lemma Meets.right (h : Meets l u v) : u.Inside v := by
  unfold Meets Leaf.stop at h; unfold Leaf.Inside Leaf.stop;omega

lemma Across.paste (h : Meets l u v) (hd : q.size ∣ l.b) :
    Across q v A V' ↔ Across q l A V' ∧ Across q u A V' := by
  obtain ⟨hl,hu,hv⟩ := h
  have he : u.a = v.a+l.b := by rw [← hu,Leaf.stop,hl]
  constructor
  · intro H
    constructor
    · intro a ha hm hh
      exact H _ (by omega) (by rwa [← hl]) (by unfold Leaf.stop at *;omega)
    · intro a ha hm hh
      exact H _ (by omega) (by rw [show a-v.a=a-u.a+l.b by omega];exact dvd_add hm hd) (by omega)
  · rintro ⟨H,G⟩ a ha hm hh
    rcases lt_or_ge a u.a with hw|hw
    · have hlt : a-v.a < l.b := by omega
      have := Orchard.gap hm hd hlt
      exact H _ (by omega) (by rwa [hl]) (by omega)
    · have hh' : q.size ∣ a-u.a := by
        rw [show a-u.a=(a-v.a)-l.b by omega]
        exact Nat.dvd_sub hm hd
      exact G _ hw hh' (by omega)

lemma Across.joined (q b : Rod) (a : ℕ) (A : I → Tape p)
    (V : Submodule (Sky p) (I → Sky p)) :
    Across b ⟨a,(q.join b).size⟩ A V ↔
      ∀ j : Fin q.size, (fun i => conjugate q b j.val (clip a (q.join b).size (A i))) ∈ V := by
  apply Iff.trans _ (transfer q b (fun i => clip a (q.join b).size (A i)) V)
  have he : (q.join b).size = b.size*q.size := by rw [Rod.join_size,mul_comm]
  have hw (j : Fin q.size) (x : Tape p) : piece b j.val (clip a (q.join b).size x) =
      scan b (clip (a+b.size*j.val) b.size x) := by
    rw [piece,clip_clip _ ((multiple j.isLt).trans_eq he.symm)]
  simp only [hw,Across,Leaf.stop]
  constructor
  · intro h j
    have := (multiple j.isLt).trans_eq he.symm
    exact h _ (by omega) (by rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _) (by omega)
  · intro h r hr hd ht
    obtain ⟨j,hj⟩ := hd
    have hl : j < q.size := by
      apply Nat.lt_of_mul_lt_mul_left (a:=b.size)
      have := b.pos;omega
    simpa [show a+b.size*j=r by omega] using h ⟨j,hl⟩

lemma Across.vanish (h : Across q l A ⊥) (hd : q.size ∣ l.b) (i : I) (j : ℕ)
    (hj : l.Hit j) : A i j = 0 := by
  let d := (j-l.a)/q.size
  let k := (j-l.a)%q.size
  have hp := q.pos
  have hk : k < q.size := Nat.mod_lt _ hp
  have he : q.size*d+k=j-l.a := Nat.div_add_mod _ _
  have hx := hj.1
  have ht := hj.2
  unfold Leaf.stop at ht
  have hw := Orchard.gap (dvd_mul_right q.size d) hd (by omega)
  have hh := h (l.a+q.size*d) (by omega)
    (by rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _) (by unfold Leaf.stop; omega)
  rw [Submodule.mem_bot] at hh
  have hz : scan q (clip (l.a+q.size*d) q.size (A i)) = scan q (0 : Tape p) := by
    rw [scan_zero]; exact congrFun hh i
  have ha := scan_iff.mp hz k hk
  rwa [clip_at _ _ hk,show l.a+q.size*d+k=j by omega,Pi.zero_apply] at ha

end Erdos749.Cedar
