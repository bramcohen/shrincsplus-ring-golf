import Uniform2754OrdinaryGapLimits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Stem.D1

private def travel (m q L : ℕ) :=
  ((q:ℤ)+2)*((L:ℤ)-1+2^(11-m)) + ((q:ℤ)+2)*(L+2^(11-m))

def emptyRow (i : Fin 28) (j : Fin 44) (k : Fin 3) : Prop :=
  gapLimit (i.val+1) (j.val+1+11) ≤ 8 ∧
    ∀ s : Fin 8, s.val < gapLimit (i.val+1) (j.val+1+11) →
      travel (min 5 (11-(4+k.val)-(j.val+1))) (i.val+1) (s.val+1) < 2048-(s.val+1:ℕ)

instance (i : Fin 28) (j : Fin 44) (k : Fin 3) : Decidable (emptyRow i j k) := by
  unfold emptyRow
  infer_instance

def emptyCases : List (Fin 28 × Fin 44 × Fin 3) :=
  [(3,1,0),(3,2,0),(4,1,0),(4,2,0),(5,1,0),(6,1,0),(7,1,0),(3,1,1),(4,1,1)]

theorem casesChecked : ∀ x ∈ emptyCases, emptyRow x.1 x.2.1 x.2.2 := by decide +kernel

#print axioms casesChecked
end Stem.D1
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
