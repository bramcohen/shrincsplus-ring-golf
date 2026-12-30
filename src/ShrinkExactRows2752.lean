import Uniform2754PairedLowCompactEq

/-! Shrink2752.md, Profile adapter and replacement files. -/
namespace Alias29.PairLite.Tape.P1.Compact
open FastRows Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option autoImplicit false

def exactRows (b : Nat) (flag : Bool) : Table := fun k d i =>
  (capital registered 16 b k d flag i, slab registered 16 b k d flag i)

def exactData (b : Nat) (H : Table) : Data :=
  ⟨exactRows b false, H, exactRows b true⟩

theorem exactData_iff (b Q D : Nat) (H : Table) :
    Verified b Q D (exactData b H) ↔
      ∀ (k : Fin 6) (d : Fin (Q+1)) (i : Bool), 8 ≤ d.val → k.val+d.val ≤ Q →
        coversMatrix 16 b k.val d.val i (H k.val d.val i).1 (H k.val d.val i).2 = true :=
  ⟨fun v => v.2.1, fun h => ⟨fun _ _ _ => rfl, h, fun _ _ _ _ => rfl⟩⟩

theorem exactData_stage {T : Data} {q D b Q DD : Nat} {B : Rates}
    (v : Verified b Q DD T) (hq : q ≤ Q) (hd : D ≤ DD) (h : b≠10 → Bounded B q) :
    Below (step registered 16 b q D B) (stage (exactData b T.high) q D b B) :=
  stageLe ((exactData_iff b Q DD T.high).mpr v.2.1) hq hd h

theorem exactData_extend {b : Nat} {T : Data} (H : Table)
    (v : Verified b 17 8 T)
    (late : ∀ (k : Fin 6) (d : Fin 29) (i : Bool), 17 < k.val+d.val → k.val+d.val ≤ 28 →
      coversMatrix 16 b k.val d.val i (H k.val d.val i).1 (H k.val d.val i).2 = true) :
    Verified b 28 9 (exactData b (fun k d i =>
      if k+d ≤ 17 then T.high k d i else H k d i)) := by
  apply (exactData_iff _ _ _ _).mpr
  intro k d i hd hn
  by_cases hh : k.val+d.val ≤ 17
  · simp only [if_pos hh]
    exact v.2.1 k ⟨d.val, by omega⟩ i hd hh
  · simp only [if_neg hh]
    exact late k d i (by omega) hn

#print axioms exactData_iff
#print axioms exactData_stage
#print axioms exactData_extend
end Alias29.PairLite.Tape.P1.Compact
