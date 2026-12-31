import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointMaster22
namespace RadiusMini.Extended
open WarmMini WarmMini.Tail RadiusMini.Trial RadiusMini.Card
set_option maxRecDepth 44000
set_option maxHeartbeats 350000000
set_option exponentiation.threshold 1500000
theorem high0 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 0) n.val =
    full0[n.val]?.getD 0 := by decide +kernel
theorem high1 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 1) n.val =
    full1[n.val]?.getD 0 := by decide +kernel
theorem high2 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 2) n.val =
    full2[n.val]?.getD 0 := by decide +kernel
theorem high3 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 3) n.val =
    full3[n.val]?.getD 0 := by decide +kernel
theorem high5 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 5) n.val =
    full5[n.val]?.getD 0 := by decide +kernel
theorem high6 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 6) n.val =
    full6[n.val]?.getD 0 := by decide +kernel
theorem high7 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 7) n.val =
    full7[n.val]?.getD 0 := by decide +kernel
theorem high9 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 9) n.val =
    full9[n.val]?.getD 0 := by decide +kernel
theorem high10 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 10) n.val =
    full10[n.val]?.getD 0 := by decide +kernel
theorem high11 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 11) n.val =
    full11[n.val]?.getD 0 := by decide +kernel
theorem high12 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 12) n.val =
    full12[n.val]?.getD 0 := by decide +kernel
theorem high13 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 13) n.val =
    full13[n.val]?.getD 0 := by decide +kernel
theorem high14 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 14) n.val =
    full14[n.val]?.getD 0 := by decide +kernel
theorem high15 : ∀ n : Fin 13, fold22 22 (2^1440) true (slots22 15) n.val =
    full15[n.val]?.getD 0 := by decide +kernel
theorem highNormal : ∀ m : Fin 16,m ≠ 4 → m ≠ 8 → ∀ i : Fin 13,
    fold22 22 (2^1440) true (slots22 m) (i.val) = (normal m)[i.val]?.getD 0
  | 0, _, _ => high0
  | 1, _, _ => high1
  | 2, _, _ => high2
  | 3, _, _ => high3
  | 4, h4, _ => (h4 rfl).elim
  | 5, _, _ => high5
  | 6, _, _ => high6
  | 7, _, _ => high7
  | 8, _, h8 => (h8 rfl).elim
  | 9, _, _ => high9
  | 10, _, _ => high10
  | 11, _, _ => high11
  | 12, _, _ => high12
  | 13, _, _ => high13
  | 14, _, _ => high14
  | 15, _, _ => high15
  | ⟨i+16,h⟩, _, _ => by omega


def highSingle (slot t B n : Nat) :=
  if slot=2 then Card22x2.dx508 22 B true false n (order slot t)
  else Card22x3.dx508 22 B true false n (order slot t)
def highMatch (slot t : Nat) (xs : List Nat) :=
  ∀ n : Fin 13,highSingle slot t 1 n.val < 2^1440 ∧
    highSingle slot t (2^1440) n.val = xs[n.val]?.getD 0

def high2x0 := eval% (let hi := isolated 2 0 true; (List.range 13).map fun i => hi[i]!)
theorem good2x0 : highMatch 2 0 high2x0 := by unfold highMatch;decide +kernel
def high2x1 := eval% (let hi := isolated 2 1 true; (List.range 13).map fun i => hi[i]!)
theorem good2x1 : highMatch 2 1 high2x1 := by unfold highMatch;decide +kernel
def high2x2 := eval% (let hi := isolated 2 2 true; (List.range 13).map fun i => hi[i]!)
theorem good2x2 : highMatch 2 2 high2x2 := by unfold highMatch;decide +kernel
def high2x3 := eval% (let hi := isolated 2 3 true; (List.range 13).map fun i => hi[i]!)
theorem good2x3 : highMatch 2 3 high2x3 := by unfold highMatch;decide +kernel
def high2x4 := eval% (let hi := isolated 2 4 true; (List.range 13).map fun i => hi[i]!)
theorem good2x4 : highMatch 2 4 high2x4 := by unfold highMatch;decide +kernel
def high2x5 := eval% (let hi := isolated 2 5 true; (List.range 13).map fun i => hi[i]!)
theorem good2x5 : highMatch 2 5 high2x5 := by unfold highMatch;decide +kernel
def high2x10 := eval% (let hi := isolated 2 10 true; (List.range 13).map fun i => hi[i]!)
theorem good2x10 : highMatch 2 10 high2x10 := by unfold highMatch;decide +kernel
def high2x11 := eval% (let hi := isolated 2 11 true; (List.range 13).map fun i => hi[i]!)
theorem good2x11 : highMatch 2 11 high2x11 := by unfold highMatch;decide +kernel
def highSide2 : Nat → List Nat
  | 0 => high2x0
  | 1 => high2x1
  | 2 => high2x2
  | 3 => high2x3
  | 4 => high2x4
  | 5 => high2x5
  | 10 => high2x10
  | 11 => high2x11
  | _ => []
theorem highOK2 : ∀ t : Nat, t ≤ 5 ∨ t=10 ∨ t=11 → highMatch 2 t (highSide2 t)
  | 0, _ => good2x0
  | 1, _ => good2x1
  | 2, _ => good2x2
  | 3, _ => good2x3
  | 4, _ => good2x4
  | 5, _ => good2x5
  | 6, _ => by omega
  | 7, _ => by omega
  | 8, _ => by omega
  | 9, _ => by omega
  | 10, _ => good2x10
  | 11, _ => good2x11
  | t+12, _ => by omega
def high3x0 := eval% (let hi := isolated 3 0 true; (List.range 13).map fun i => hi[i]!)
theorem good3x0 : highMatch 3 0 high3x0 := by unfold highMatch;decide +kernel
def high3x1 := eval% (let hi := isolated 3 1 true; (List.range 13).map fun i => hi[i]!)
theorem good3x1 : highMatch 3 1 high3x1 := by unfold highMatch;decide +kernel
def high3x2 := eval% (let hi := isolated 3 2 true; (List.range 13).map fun i => hi[i]!)
theorem good3x2 : highMatch 3 2 high3x2 := by unfold highMatch;decide +kernel
def high3x3 := eval% (let hi := isolated 3 3 true; (List.range 13).map fun i => hi[i]!)
theorem good3x3 : highMatch 3 3 high3x3 := by unfold highMatch;decide +kernel
def high3x4 := eval% (let hi := isolated 3 4 true; (List.range 13).map fun i => hi[i]!)
theorem good3x4 : highMatch 3 4 high3x4 := by unfold highMatch;decide +kernel
def high3x5 := eval% (let hi := isolated 3 5 true; (List.range 13).map fun i => hi[i]!)
theorem good3x5 : highMatch 3 5 high3x5 := by unfold highMatch;decide +kernel
def high3x10 := eval% (let hi := isolated 3 10 true; (List.range 13).map fun i => hi[i]!)
theorem good3x10 : highMatch 3 10 high3x10 := by unfold highMatch;decide +kernel
def high3x11 := eval% (let hi := isolated 3 11 true; (List.range 13).map fun i => hi[i]!)
theorem good3x11 : highMatch 3 11 high3x11 := by unfold highMatch;decide +kernel
def highSide3 : Nat → List Nat
  | 0 => high3x0
  | 1 => high3x1
  | 2 => high3x2
  | 3 => high3x3
  | 4 => high3x4
  | 5 => high3x5
  | 10 => high3x10
  | 11 => high3x11
  | _ => []
theorem highOK3 : ∀ t : Nat, t ≤ 5 ∨ t=10 ∨ t=11 → highMatch 3 t (highSide3 t)
  | 0, _ => good3x0
  | 1, _ => good3x1
  | 2, _ => good3x2
  | 3, _ => good3x3
  | 4, _ => good3x4
  | 5, _ => good3x5
  | 6, _ => by omega
  | 7, _ => by omega
  | 8, _ => by omega
  | 9, _ => by omega
  | 10, _ => good3x10
  | 11, _ => good3x11
  | t+12, _ => by omega
def additional (m : Fin 16) (live e a j : Nat) :=
  if m=4 then limb (2^1440) ((highSide2 (branch live))[e]?.getD 0) (a*23+j)
  else if m=8 then limb (2^1440) ((highSide3 (branch live))[e]?.getD 0) (a*23+j)
  else limb (2^1440) ((normal m)[e]?.getD 0) (a*23+j)
#print axioms highNormal
#print axioms highOK2
#print axioms highOK3
end RadiusMini.Extended
