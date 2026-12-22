import Uniform2754OrderedGapMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
set_option maxHeartbeats 45000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 4096
set_option Elab.async false

/-- The two entries cover dates 0 and 1, then dates 2 through 25.
Each area proposal is checked against every residual window in its group. -/
def lower58 : ℕ → ℕ × ℕ
  | 29 => (813,813)
  | 30 => (807,807)
  | 31 => (802,802)
  | 32 => (796,796)
  | 33 => (790,790)
  | 34 => (784,785)
  | 35 => (778,778)
  | 36 => (772,772)
  | 37 => (765,766)
  | 38 => (759,759)
  | 39 => (752,753)
  | 40 => (745,746)
  | 41 => (738,739)
  | 42 => (730,731)
  | 43 => (723,724)
  | 44 => (715,716)
  | 45 => (708,709)
  | 46 => (699,700)
  | 47 => (691,693)
  | 48 => (682,684)
  | 49 => (673,675)
  | 50 => (664,666)
  | 51 => (655,657)
  | 52 => (646,649)
  | 53 => (636,640)
  | 54 => (627,631)
  | 55 => (617,621)
  | 56 => (607,612)
  | 57 => (597,602)
  | 58 => (586,591)
  | 59 => (575,581)
  | 60 => (563,570)
  | 61 => (552,559)
  | 62 => (539,547)
  | 63 => (527,536)
  | 64 => (514,524)
  | 65 => (500,511)
  | 66 => (487,498)
  | 67 => (472,485)
  | 68 => (457,471)
  | 69 => (442,457)
  | 70 => (426,443)
  | 71 => (409,427)
  | 72 => (392,412)
  | 73 => (373,395)
  | _ => (0,0)

def quote58 : ℕ → ℕ → ℕ × ℕ
  | 1, 65 => (2,1)
  | 1, 66 => (3,1)
  | 1, 67 => (11,2)
  | 1, 68 => (36,4)
  | 1, 69 => (127,11)
  | 1, 70 => (517,31)
  | 1, 71 => (2461,126)
  | 1, 72 => (11565,423)
  | 2, 68 => (2,1)
  | 2, 69 => (7,1)
  | 2, 70 => (28,2)
  | 2, 71 => (134,7)
  | 2, 72 => (633,24)
  | 2, 73 => (4123,109)
  | _, _ => (1,1)

def check58 (k : Fin 3) (n a v : ℕ) : Prop :=
  commonPrice k n * (Load.unitCap k * (2049 * (((433:ℚ)/250)^n / tilt58^a))) ≤
    (v:ℚ)/2^20

theorem areas58 : ∀ q : Fin 45, ∀ j : Fin 26,
    (if j.val < 2 then (lower58 (q.val+29)).1 else (lower58 (q.val+29)).2) ≤
      minArea58 (q.val+29) (j.val+12) := by decide +kernel

theorem prices58 : ∀ q : Fin 45, ∀ k : Fin 3, Active k (q.val+29) →
    check58 k (q.val+29) (lower58 (q.val+29)).1 (quote58 k.val (q.val+29)).1 ∧
    check58 k (q.val+29) (lower58 (q.val+29)).2 (quote58 k.val (q.val+29)).2 := by
  unfold Active check58
  decide +kernel

#print axioms prices58
#print axioms areas58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
