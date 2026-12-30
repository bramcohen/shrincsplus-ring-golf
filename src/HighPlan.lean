import HighRange
import RootCountIndex
import RootFitsLayout
namespace Short2755.Primary.RootGame.HighTail.Bands
open Windows Distinct CountCert Finset
open _root_.Short2755.Primary.Grid.Join.Measure
open Second
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def endpoints : List ℕ := [30,32,34,36,38,40,44,48,56,64,80,98]
def stop (n : ℕ) := (endpoints.find? (fun b => n ≤ b)).getD 98

theorem covers (n : ℕ) (lo : 29 ≤ n) (hi : n ≤ 98) : stop n ∈ endpoints ∧ n ≤ stop n := by
  exact (show ∀ m : Fin 99, 29 ≤ m.val → stop m.val ∈ endpoints ∧ m.val ≤ stop m.val
    by decide +kernel) ⟨n,by omega⟩ lo

def point (k n : ℕ) :=
  if n ≤ 40 then units k n / 4 else if n ≤ 64 then units k n else 2^142

def tile (k n : ℕ) := if 29 ≤ n ∧ n ≤ 98 then point k (stop n) else 0

def grid [Data] (k : ℕ) : ℕ := sm 129 (fun j => wy 1 k j * tile k j)
def endTail [Data] (y : Nat) : ℚ := (Second.LD*36 : Nat)^99 / ((Nat.factorial 99 * Y y^99 : Nat) : ℚ)
def price [Data] := s3 (fun k => sh 1 k * ((grid k : ℚ)/2^320)) + endTail 1
def total (w : Row) := @price (Cap.rowData w)

theorem budget (w : Row) (hw : w ∈ tightTable) : total w ≤ (323/1000)*Cap.U w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms budget
end Short2755.Primary.RootGame.HighTail.Bands
