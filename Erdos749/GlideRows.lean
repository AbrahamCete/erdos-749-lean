import Erdos749.GlidePool

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

namespace Plan
variable (a : Plan) {k l N : ℕ}

abbrev fieldSize := ambient (a.D+1)
abbrev Matrix := Row (fieldSize a)

lemma roomP : 4*2^a.D ≤ fieldSize a := by
  have hh := (ambient_bounds (a.D+1)).2.1
  rw [pow_succ] at hh
  unfold fieldSize
  omega

lemma wide : 2^a.D ≤ fieldSize a :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (roomP a)

lemma range_bound : fieldSize a ≤ 2^(a.D+3) := by
  have hh := (ambient_bounds (a.D+1)).2.2
  rw [radixFor,show a.D+1+4 = a.D+3+2 by omega,pow_add _ _ 2] at hh
  unfold fieldSize
  omega

def lens : Shard.Lens (fieldSize a) where
  b := 2^(a.e+1)
  pos := by positivity
  room := by
    rw [← pow_add,show a.e+1+(a.e+1) = a.D by unfold D; omega]
    exact roomP a

lemma square : (lens a).b * (lens a).b = 2^a.D := by
  change 2^(a.e+1)*2^(a.e+1) = _
  rw [← pow_add]
  congr 1
  unfold D
  omega

lemma raw {u : Word} (hu : u ∈ a.full k) :
    Short k ((lens a).b*(lens a).b) u := by
  rw [square]
  exact a.small hu

lemma full_fits (k l) : (lens a).Fits k l (a.whole k l) := by
  intro x hx
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  exact ⟨raw a hu,raw a hv⟩

lemma no_triple {p : ℕ} (s : Shard.Lens p) {R : Row p} {x : Link} (ht : l < k)
    {Y : Finset Link} (hY : Y ⊆ a.whole k l) (hu : s.Fits k l Y)
    (he : ∀ y ∈ Y, s.circle l x.2 = s.circle l y.2) (hx : x ∈ Y)
    (h : a.replace k l x ∉ s.triples R k l (a.pool k l)) :
    (s.group R k l Y x).card ≤ 2 := by
  have hi (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (h : s.Match R k l y z)
      (e : y.2 = z.2) : y = z :=
    s.match_inj (hu y hy).1 (hu z hz).1 (hu y hy).2 (hu z hz).2 h
      (fun i hi => Nat.add_right_cancel (by simpa only [e] using h.1 i hi))
  let B := s.group R k l Y x
  have hb : (B.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hxy,hy⟩ := mem_erase.mp hy
    obtain ⟨hxz,hz⟩ := mem_erase.mp hz
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    by_contra hne
    have hf := s.free (hu _ hx).2 (hu _ hy).2 (hu _ hz).2 (he _ hy) (he _ hz)
      (fun hh => hxy.symm (hi _ hx _ hy hy'.1 hh))
      (fun hh => hxz.symm (hi _ hx _ hz hz'.1 hh))
      (fun hh => hne (hi _ hy _ hz (hy'.1.symm.trans hz'.1) hh)) hy' hz'
    have hm : s.Match R k l (a.replace k l x) (a.replace k l y) :=
      ⟨a.replace_low ht (hY hx) (hY hy) hy'.1.1,hy'.1.2⟩
    have hn : s.Match R k l (a.replace k l x) (a.replace k l z) :=
      ⟨a.replace_low ht (hY hx) (hY hz) hz'.1.1,hz'.1.2⟩
    have hh : a.replace k l x ≠ a.replace k l y :=
      fun e => hxy.symm (a.vertical (hY hx) (hY hy) hy'.1.1 (by have he := congrArg Prod.fst e; exact he))
    exact h (mem_filter.mpr ⟨a.canonical (hY hx),(a.replace k l y,a.replace k l z),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨a.canonical (hY hy),hm.1⟩,
      mem_filter.mpr ⟨a.canonical (hY hz),hn.1⟩⟩,hh,hf⟩,hm,hn⟩)
  have hh : x ∈ B := mem_filter.mpr ⟨hx,Shard.Lens.Match.refl s _ _ _ _,fun _ _ => rfl⟩
  change B.card ≤ 2
  rw [← card_erase_add_one hh]
  omega

def Ready (R : a.Matrix) (k l : ℕ) :=
  (a.lens.triples R k l (a.pool k l)).card * 2^(4*k) ≤ (a.full k).card

lemma frozen (hl : a.J ≤ l) (ht : l < k) (h : ∀ i, ¬ a.Live i k l) (R : a.Matrix) :
    a.Ready R k l := by
  have he : a.lens.triples R k l (a.pool k l) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,yz,hy,_⟩ := mem_filter.mp hx
    obtain ⟨hy,hne,_⟩ := mem_filter.mp hy
    have d := a.mates hl ht x hx
    simp [debt,toll,h] at d
    exact hne (card_le_one.mp d x (mem_filter.mpr ⟨hx,fun _ _ => rfl⟩) yz.1 (mem_product.mp hy).1)
  simp [Ready,he]

end Plan

namespace Plan
variable (a : Plan) {k l N : ℕ}

lemma risk (hN : 2*k ≤ N) (hl : a.J ≤ l) (ht : l < k) :
    Risk (space a.fieldSize N) (2^(2*k)) (fun w => a.Ready (extend w) k l) := by
  rcases a.price hl ht.le with h|h
  case inr =>
    have he : failure (space a.fieldSize N) (fun w => a.Ready (extend w) k l) = ∅ :=
      eq_empty_of_forall_notMem fun w hw => (mem_failure.mp hw).2 (a.frozen hl ht h _)
    simp [Risk,he]
  let p := a.fieldSize
  let f := fun w : Draw p N => (a.lens.triples (extend w) k l (a.pool k l)).card
  apply Risk.markov (T := (a.full k).card)
    (f := fun w => f w * 2^(4*k))
    (by rw [a.supply (hl.trans ht.le)]; positivity) _ (fun _ _ z => z)
  have he := a.lens.triple_total hN
    (fun x hx => a.full_fits k l x (a.sub hl k hx)) (a.mates hl ht)
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos (Fact.out (p := p.Prime)).pos (k-l)) 2)
  rw [← Finset.sum_mul]
  calc
    _ = ((∑ w ∈ space p N, f w) * (p^(k-l))^2)*2^(6*k) := by
      rw [show 6*k = 4*k+2*k by omega,pow_add _ _ (2*k)]
      change _ * _ * (p^(k-l))^2 = _
      ring
    _ ≤ (a.pool k l).card*(2^a.debt k l)^2*(space p N).card*2^(6*k) :=
      Nat.mul_le_mul_right _ he
    _ ≤ (a.full k).card*2^a.past k l*(2^a.debt k l)^2*(space p N).card*2^(6*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (a.pool_count hl k)))
    _ = (a.full k).card*(space p N).card*2^(a.past k l+2*a.debt k l+6*k) := by
      rw [pow_add _ (_+_),pow_add _ (a.past k l),mul_comm 2 (a.debt k l),pow_mul]
      ring
    _ ≤ (a.full k).card*(space p N).card*2^(2*(a.D*(k-l))) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (a.full k).card*(space p N).card*((2^a.D)^(k-l))^2 := by
      rw [mul_comm 2 (a.D*(k-l)),pow_mul,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left a.wide _) _)

theorem rows (N : ℕ) :
    ∃ R : a.Matrix, ∀ k ≥ a.J, k ≤ N → ∀ l ∈ Ico a.J k, a.Ready R k l := by
  let F := fun k l (w : Draw a.fieldSize (2*N)) => a.Ready (extend w) k l
  have hh : ∀ k ≥ a.J, k ≤ N → ∀ l ∈ Ico a.J k,
      Risk (space a.fieldSize (2*N)) (2^(2*k)) (F k l) := by
    intro k _ h l hl
    exact a.risk (Nat.mul_le_mul_left 2 h) (mem_Ico.mp hl).1 (mem_Ico.mp hl).2
  obtain ⟨w,_,hw⟩ := lottery (F := F)
    (show (space a.fieldSize (2*N)).Nonempty from univ_nonempty) (by unfold J; omega) hh
  exact ⟨extend w,hw⟩

end Plan

end Erdos749.Glide
