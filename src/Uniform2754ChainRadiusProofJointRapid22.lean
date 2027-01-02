import Uniform2754ChainRadiusProofJointMixedBatch22
namespace RadiusMini.Mixed
open RadiusMini.Trial RadiusMini.Extended
set_option maxRecDepth 44000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1500000

-- Only for proposing prices. The independent checker uses the original recurrence.
def suggest (B live u : Nat) :=
  let n := live-u
  if u≥6 then den * 2048^live
  else 2048^u * add (22-live) fun j =>
    (add n fun k => (mulDown n k / mulDown k k)*2048^(n-k)*8^k*fee u (j+k)) * B^j

def fastStrip (C : Array Nat) (live p y : Nat) (m : Fin 16) :=
  let v := WarmCore.Cube16B8.data live p y
  add live fun u => WarmCore.amount v (m.val*(live+1)+u) * C[u]!

def rapidQuotes (s p D : Nat) :=
  let unit := 2^500*(2^42)^44*den*2048^88
  let b := base
  let C := (List.finRange 16).map (nucleus b s p D)
  let coeffs := ((List.range (s+p+1)).map (suggest b (s+p))).toArray
  ((List.range (p+1)).flatMap fun y =>
    let w := (C.zipWith (· * ·) ((List.finRange 16).map (fastStrip coeffs (s+p) p y))).sum
    (List.range (8-p-D+1)).map fun γ =>
      let z := w * (2048*b+8)^γ * (2048*b+1)^(8-p-D-γ)
      let t := (z/b^(22-(s+p))%b) * (2048^(3*22)*mulDown D D)
      (t*2^320+unit-1)/unit)



def speedSample := eval% rapidQuotes 14 6 2
theorem speedCheck : ∀ y : Fin 7, fusedValid 14 6 2 y.val 0 speedSample[y.val]! := by
  unfold fusedValid
  decide +kernel
#print axioms speedCheck

def rapidPanelData (s : Nat) : List (List (List Nat)) :=
  (List.range 7).map fun p =>
    (List.range 7).map fun i =>
      let D := i + 2
      if D ≤ 8 - p then rapidQuotes s p D else []

def panelLookup (tab : List (List (List Nat))) (p D : Nat) : List Nat :=
  if p ≤ 6 && 2 ≤ D && D ≤ 8 - p then
    (tab.getD p []).getD (D - 2) []
  else []

def fusedValidB (s p D y γ w : Nat) : Bool :=
  decide (combine 1 s p D y γ < base) &&
  decide (fusedAt s p D y γ * 2^320 ≤ w * (2^500 * (2^42)^44 * den * 2048^88))

theorem fusedValid_of_bool {s p D y γ w : Nat} (h : fusedValidB s p D y γ w = true) :
    fusedValid s p D y γ w := by
  simpa only [fusedValidB, fusedValid, Bool.and_eq_true, decide_eq_true_eq] using h

def panelCheckB (s : Nat) (tab : List (List (List Nat))) : Bool :=
  (List.range 7).all fun p =>
    (List.range (7 - p)).all fun i =>
      let D := i + 2
      let row := panelLookup tab p D
      (List.range (p + 1)).all fun y =>
        (List.range (8 - p - D + 1)).all fun γ =>
          fusedValidB s p D y γ row[y * (9 - p - D) + γ]!

theorem panel_ok_of_check (s : Nat) (tab : List (List (List Nat)))
    (h : panelCheckB s tab = true) :
    ∀ p : Nat, p ≤ 6 → ∀ D : Nat, 2 ≤ D → D ≤ 8 - p →
      ∀ y : Nat, y ≤ p → ∀ γ : Nat, γ ≤ 8 - p - D →
      fusedValid s p D y γ (panelLookup tab p D)[y * (9 - p - D) + γ]! := by
  intro p hp D hlo hd y hy γ hγ
  have hp1 : p ∈ List.range 7 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp h p hp1
  have hi1 : D - 2 ∈ List.range (7 - p) := List.mem_range.mpr (by omega)
  have h2 := List.all_eq_true.mp h1 (D - 2) hi1
  have hD : (D - 2) + 2 = D := by omega
  dsimp only at h2
  rw [hD] at h2
  have hy1 : y ∈ List.range (p + 1) := List.mem_range.mpr (by omega)
  have h3 := List.all_eq_true.mp h2 y hy1
  have hg1 : γ ∈ List.range (8 - p - D + 1) := List.mem_range.mpr (by omega)
  have h4 := List.all_eq_true.mp h3 γ hg1
  exact fusedValid_of_bool h4

#print axioms panel_ok_of_check
end RadiusMini.Mixed
