import Erdos749.CanopyTable

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}

lemma sub_initial (h : clip 0 a x = clip 0 a y) (t : Tape p) :
    clip 0 a (t-x) = clip 0 a (t-y) := by
  rw [clip_sub, h, ← clip_sub]

lemma guarded {P : Shell c} (hu : u ∈ S.leaves) (hi : u.Hit i)
    (hj : j ∈ P.active) (hh : i ∈ P.band j) (hb : S.b ≤ j) (hn : S.n < P.n + 4*j) :
    P.key j ≤ u.a := by
  have ht := (Shell.active_info hj).1
  have hc : Cut S (P.key j) :=
    cut_at ht hb (P.key_div j) (by have := P.key_low ht.pos; omega)
  exact hc.after hu hi (by have := (Shell.band_iff.mp hh).1; omega)

theorem Frame.prefix_count (h : Frame T S d a) (hc : Curve c.limit g) (hp : 2 < p)
    (ht : Fixed W (target T S g f t))
    (hT : ∀ i < a, ∀ j ∈ T.active, i ∈ T.band j → d ≤ j)
    (hS : ∀ i < a, ∀ j ∈ S.active, i ∈ S.band j → d ≤ j) :
    (W.image (clip 0 a)).card ≤ c.prefixBound := by
  apply h.charge hc hp (t := t)
  intro u hu V hv hf l _ hl x hx y hy
  obtain ⟨hu, ha⟩ := before_iff.mp hu
  apply Leaf.take_ext.mpr
  intro i hi
  have hu' := hl.hit hi
  have ha' := hu'.2.trans_le (h.cut _ hu ha)
  have he := hf _ hx _ hy
  have e1 : T.shift T.active f x i = T.shift T.active f y i := by
    apply Shell.shift_same
    intro j hj hh
    have hj' := hT _ ha' j hj hh
    rw [Shell.row_prefix he (guarded hu hu' hj hh (h.base.trans hj')
      (by have := h.close; omega))]
  have e2 : S.shift S.active f (t-x) i = S.shift S.active f (t-y) i := by
    apply Shell.shift_same
    intro j hj hh
    have hj' := hS _ ha' j hj hh
    rw [Shell.row_prefix (sub_initial he t) (guarded hu hu' hj hh (h.base.trans hj')
      (by have := (Shell.active_info hj).1.pos; omega))]
  have hh := ht x (hv hx) y (hv hy)
  rw [target_sum, target_sum] at hh
  have ee := congrFun hh i
  simp only [Pi.add_apply, e1, e2, add_left_inj] at ee
  exact ee

theorem Near.count (h : Near T S) (hc : Curve c.limit g) (hp : 2 < p)
    (hw : W ⊆ words p T.n) (ht : Fixed W (target T S g f t)) :
    W.card ≤ c.prefixBound := by
  have he : W.image (clip 0 T.n) = W :=
    (image_congr (g := id) (fun _ hx => clip_self (hw hx))).trans image_id
  rw [← he]
  exact h.frame.prefix_count hc hp ht
    (fun _ _ _ hj _ => h.base.ge.trans (Shell.active_info hj).2.1)
    (fun _ _ _ hj _ => (Shell.active_info hj).2.1)

theorem Far.prefix_count (h : Far T S s) (hc : Curve c.limit g) (hp : 2 < p)
    (ht : Fixed W (target T S g f t)) :
    (W.image (clip 0 (anchor T S s))).card ≤ c.prefixBound :=
  h.frame.prefix_count hc hp ht (fun _ hi _ hj hh => h.lower hj hh hi)
    (fun _ hi _ hj hh => h.wins hj hh (hi.trans_le h.frame.stop))

end Erdos749.Canopy
