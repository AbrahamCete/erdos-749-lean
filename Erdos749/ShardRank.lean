import Erdos749.ShardSignal

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

namespace Lens

variable {p k l j : ℕ} (s : Lens p) {S : Finset Link} {R : Row p} {x y z : Link}

abbrev Fits (k l : ℕ) (S : Finset Link) := Bounded (s.b*s.b) k l S
abbrev Free (l : ℕ) (x : Link) (f : Fin j → Link) (y : Link) :=
  Fresh p (2*l) (s.spread x) (s.spread ∘ f) (s.spread y)

lemma separate {u v : Word} (hu : Short k (s.b*s.b) u) (hv : Short k (s.b*s.b) v)
    (h : ∀ i < 2*l, (s.split u i : ZMod p) = s.split v i) :
    ∀ i < l, u i = v i := by
  intro i hi
  by_cases hk : i < k
  · have hb : s.b ≤ p := (Nat.le_mul_of_pos_left _ s.pos).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans s.room)
    have he (j) (hj : j < 2*l) (ht : j < 2*k) : s.split u j = s.split v j :=
      cast_inj (((s.half hu).1 _ ht).trans_le hb) (((s.half hv).1 _ ht).trans_le hb) (h _ hj)
    exact (s.recover u i).symm.trans (by
      rw [he (2*i) (by omega) (by omega),he (2*i+1) (by omega) (by omega),s.recover])
  · rw [hu.2 _ (by omega),hv.2 _ (by omega)]

lemma from_tests (hs : s.Fits k l S) (hy : y ∈ S) (hz : z ∈ S)
    (he : s.Match R k l y z)
    (hh : ∀ a : Probe p (2*l), test (s.spread x) (s.spread y) a =
        test (s.spread x) (s.spread z) a) : y = z := by
  obtain ⟨hu,hv⟩ := hs _ hy
  obtain ⟨ha,hb⟩ := hs _ hz
  apply s.match_inj hu ha hv hb he
  apply s.separate hu ha
  intro i hi
  have hn := hh (fun j => if (j:ℕ) = i then 1 else 0)
  rw [test_single i hi,test_single i hi] at hn
  exact sub_left_inj.mp hn

lemma dependent_count [Fact p.Prime] (hs : s.Fits k l S) (R : Row p) (x : Link) (f : Fin j → Link) :
    ((s.cluster R k l S x).filter fun y => ¬s.Free l x f y).card ≤ p^(p^j) := by
  let U := (s.cluster R k l S x).filter fun y => ¬s.Free l x f y
  have he : U.card ≤ (univ : Finset (Rule p j)).card := by
    let r := fun y => if h : ¬s.Free l x f y then (predict h).choose else fun _ => 0
    have hr (y) (hy : y ∈ U) : Predicts (2*l) (s.spread x) (s.spread ∘ f) (s.spread y) (r y) := by
      have hh := (mem_filter.mp hy).2
      simpa only [r,dite_eq_left hh] using (predict hh).choose_spec
    apply card_le_card_of_injOn r (fun _ _ => mem_univ _)
    intro y hy z hz hh
    obtain ⟨hay,hby⟩ := mem_filter.mp (mem_filter.mp hy).1
    obtain ⟨haz,hbz⟩ := mem_filter.mp (mem_filter.mp hz).1
    exact s.from_tests (x := x) hs hay haz (hby.symm.trans hbz)
      (fun a => ((hr y hy a).symm.trans (congrFun hh _)).trans (hr z hz a))
  simpa [U,Rule,ZMod.card] using he

end Lens

end Erdos749.Shard
