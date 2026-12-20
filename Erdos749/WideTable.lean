import Erdos749.WideAt4
import Erdos749.WideAt6
import Erdos749.WideAt8
import Erdos749.WideAt12
import Erdos749.WideAt16
import Erdos749.WideAt18
import Erdos749.WideAt20

open Finset Real Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Packed
open scoped Classical Topology
noncomputable section
namespace Erdos749.Wide

/-- A row covers all smaller horizons and larger caps. The value 0 in
the third column means every precision, with no gaps at all. -/
def Row (C N k : ℕ) :=
  ∀ {M D l : ℕ}, M ≤ N → C ≤ D → (k = 0 ∨ l ≤ k) → FiniteTest.test l D M

lemma row_of_rate {a b k C N : ℕ} (h : Rate C N a b)
    (hk : k ≠ 0 ∧ 0 < a ∧ k*b ≤ a) : Row C N k := by
  intro M D l hm hd hl
  exact h.test hk.2.1 ((Nat.mul_le_mul_right _ (hl.resolve_left hk.1)).trans hk.2.2) hm hd

lemma row_of_full {C N : ℕ} (h : CompletePrefix C N) : Row C N 0 := by
  intro M D l hm hd _
  exact h.test _ hm hd

theorem table :
    Row 4 256 4 ∧
    Row 4 1024 3 ∧
    Row 4 4096 2 ∧
    Row 4 16384 1 ∧
    Row 4 65536 1 ∧
    Row 4 262144 1 ∧
    Row 6 256 19 ∧
    Row 6 1024 7 ∧
    Row 6 4096 4 ∧
    Row 6 16384 3 ∧
    Row 6 65536 2 ∧
    Row 6 262144 2 ∧
    Row 8 256 0 ∧
    Row 8 1024 26 ∧
    Row 8 4096 11 ∧
    Row 8 16384 7 ∧
    Row 8 65536 5 ∧
    Row 8 262144 4 ∧
    Row 12 4096 0 ∧
    Row 12 16384 40 ∧
    Row 12 65536 21 ∧
    Row 12 262144 14 ∧
    Row 16 16384 0 ∧
    Row 16 65536 257 ∧
    Row 16 262144 62 ∧
    Row 18 65536 0 ∧
    Row 18 262144 194 ∧
    Row 20 262144 0 := by
  exact ⟨row_of_rate rate_4_256 (by decide),
    row_of_rate rate_4_1024 (by decide),
    row_of_rate rate_4_4096 (by decide),
    row_of_rate rate_4_16384 (by decide),
    row_of_rate rate_4_65536 (by decide),
    row_of_rate rate_4_262144 (by decide),
    row_of_rate rate_6_256 (by decide),
    row_of_rate rate_6_1024 (by decide),
    row_of_rate rate_6_4096 (by decide),
    row_of_rate rate_6_16384 (by decide),
    row_of_rate rate_6_65536 (by decide),
    row_of_rate rate_6_262144 (by decide),
    row_of_full full_8_256,
    row_of_rate rate_8_1024 (by decide),
    row_of_rate rate_8_4096 (by decide),
    row_of_rate rate_8_16384 (by decide),
    row_of_rate rate_8_65536 (by decide),
    row_of_rate rate_8_262144 (by decide),
    row_of_full full_12_4096,
    row_of_rate rate_12_16384 (by decide),
    row_of_rate rate_12_65536 (by decide),
    row_of_rate rate_12_262144 (by decide),
    row_of_full full_16_16384,
    row_of_rate rate_16_65536 (by decide),
    row_of_rate rate_16_262144 (by decide),
    row_of_full full_18_65536,
    row_of_rate rate_18_262144 (by decide),
    row_of_full full_20_262144⟩

end Erdos749.Wide
