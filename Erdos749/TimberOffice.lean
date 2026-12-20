import Erdos749.TimberSwarm

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def trim (n b : ℕ) := panel white (lane n).b b

def shape (n b : ℕ) : Finset (Finset (Word (lane n).width)) :=
  {pinpoint (lane n) b (trim n b), broad (lane n) b (trim n b),
    probe (lane n) b (panel white b n)}

def spots (n : ℕ) := (Icc (lane n).b n).filter Edge

def office (n : ℕ) := insert (peak (lane n)) ((spots n).biUnion (shape n))

lemma station (hb : (lane n).b ≤ b) (hu : b ≤ n) (he : Edge b) :
    b ∈ spots n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,hu⟩,he⟩

lemma trim_size (hb : (lane n).b ≤ b) (he : Edge b) :
    (trim n b).card ≤ 2^(b-(lane n).b) := white_size (high_edge n) he hb

lemma probe_bound (h : Mature n) (hb : (lane n).b ≤ b) (hu : b ≤ n) (he : Edge b) :
    (probe (lane n) b (panel white b n)).card ≤ 2^((lane n).width-(lane n).a/2) := by
  apply probe_size hb hu
  exact (white_partial he hu).trans
    (Nat.pow_le_pow_right (by decide) (by rw [h.low];omega))

lemma local_number (n : ℕ) : (office n).card ≤ 4*(n+1) := by
  have he : (spots n).card ≤ n+1 := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  have hs (b : ℕ) : (shape n b).card ≤ 3 := by
    apply (card_insert_le ..).trans
    exact Nat.succ_le_succ card_le_two
  have ht := (card_biUnion_le ..).trans
    (sum_le_sum (s := spots n) (fun b _ => hs b))
  simp only [sum_const,smul_eq_mul] at ht
  exact (card_insert_le ..).trans (by omega)

lemma local_sizes {B : ℝ} (h : Mature n) (hd : Scale (lane n) k B)
    {W : Finset (Word (lane n).width)} (hw : W ∈ office n) :
    W.card ≤ 2^((lane n).width+(lane n).bump) := by
  rcases mem_insert.mp hw with rfl|hs
  · exact (peak_size hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨b,hb,he⟩ := mem_biUnion.mp hs
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hb).1
  have hE := (mem_filter.mp hb).2
  have ht := trim_size hl hE
  rcases mem_insert.mp he with rfl|he
  · exact (point_size hl hu ht).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rcases mem_insert.mp he with rfl|he
  · exact broad_size hl hu ht
  obtain rfl := mem_singleton.mp he
  exact (probe_bound h hl hu hE).trans (Nat.pow_le_pow_right (by decide) (by omega))


lemma peak_in (n : ℕ) : peak (lane n) ∈ office n := mem_insert_self ..

lemma pin_in (h : b ∈ spots n) : pinpoint (lane n) b (trim n b) ∈ office n :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨_,h,mem_insert_self ..⟩)

lemma broad_in (h : b ∈ spots n) : broad (lane n) b (trim n b) ∈ office n :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨_,h,mem_insert_of_mem (mem_insert_self ..)⟩)

lemma probe_in (h : b ∈ spots n) : probe (lane n) b (panel white b n) ∈ office n :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨_,h,mem_insert_of_mem
    (mem_insert_of_mem (mem_singleton_self _))⟩)

abbrev Shell (n k : ℕ) := Packet (lane n) k

def quiet (n k : ℕ) : Shell n k := ⟨fun _ => ∅,fun _ => 0⟩

@[simp] lemma quiet_tickets (n k : ℕ) : (quiet n k).tickets = ∅ := by
  ext
  simp [Packet.tickets,quiet]

@[simp] lemma quiet_store (n k : ℕ) : (quiet n k).store (fabric n) = ∅ := by
  ext
  simp [Packet.store_mem,Packet.layer_mem,Packet.raw,quiet]

instance (n k : ℕ) : Nonempty (Shell n k) := ⟨quiet n k⟩

structure Licensed (P : Shell n k) (L : ℕ) : Prop where
  ready : Mature n
  many : 0 < k
  few : k ≤ purse n^3
  regular : Regular P (office n) L

def Sealed (P : Shell n k) (L : ℕ) := P = quiet n k ∨ Licensed P L

lemma Sealed.opened {P : Shell n k} {L : ℕ} (h : Sealed P L)
    {x : Word n} (hx : x ∈ P.store (fabric n)) : Licensed P L := by
  rcases h with he|hl
  · rw [he,quiet_store] at hx
    exact (notMem_empty _ hx).elim
  exact hl

end Erdos749.Timber
