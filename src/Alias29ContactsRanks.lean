import Std.Tactic

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def weights12 : List Nat := [4, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 3, 3, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 3, 3]
abbrev Key := Fin 165
theorem length12 : weights12.length = 165 := by decide +kernel
def weight (i : Key) := weights12[i.val]'(by rw [length12]; exact i.isLt)
abbrev Rank := (i : Key) × Fin (weight i)
abbrev Column := Bool × Bool × Rank

/-- Lexicographic fixed-total words omit (10,13), (11,12), (11,13). -/
def serial (i : Key) := if i.val < 153 then i.val else i.val+1
def first (i : Key) := serial i / 14
def second (i : Key) := serial i % 14
def third (i : Key) := 22-first i-second i
theorem valid (i : Key) : first i ≤ 11 ∧ second i ≤ 13 ∧ first i+second i+third i=22 := by
  unfold third second first serial
  split <;> omega

theorem unique {i j : Key} (a : first i=first j) (b : second i=second j) : i=j := by
  unfold first second at *
  have e : serial i = serial j := by omega
  unfold serial at e
  apply Fin.ext; split at e <;> split at e <;> omega

def special : Key := 139
theorem special_iff (i : Key) : first i=9 ∧ second i=13 ∧ third i=0 ↔ i=special := by
  constructor
  · rintro ⟨a,b,_⟩
    exact unique (j:=special) a b
  · rintro rfl; decide +kernel

def hits (i : Key) := weight i * (if i=special then 2 else 1)
def total (f : Key → Nat) : Nat := ((List.finRange 165).map f).sum
theorem size : total weight = 255 := by decide +kernel
theorem singles : 4 * total (fun i => weight i * hits i) = 2320 := by decide +kernel
theorem doubles : 4 * total (fun i => weight i * (hits i)^2) = 5640 := by decide +kernel

#print axioms singles
#print axioms doubles
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
