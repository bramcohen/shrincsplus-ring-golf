import PulseFinish
namespace Short2755.Primary.RootGame.Reserve
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

-- An optional intermediate target. The stricter comparison remains available.
def targetRate : ℚ := 99930/10^5
def pool : ℚ := 16500/10^6
def restCap : ℚ := 3/1000
def factor (w : Row) : ℚ := match w.cap with
  | 12148001999 => 1144/1000
  | 23265933138 => 1291/1000
  | 39128479546 => 1527/1000
  | 55336026449 => 1806/1000
  | 1024 => 0
  | 611382492 => 1007/1000
  | 2056437386 => 1024/1000
  | 5333738689 => 1062/1000
  | _ => 2131/1000
def core (w : Row) (r : ℚ) := if factor w = 0 then r else factor w
def sideCap : ℚ := 8/1000
def trio : Finset (Fin 31) := univ.filter (fun i => 6 ≤ i.val ∧ i.val ≤ 8)
def center (w : Row) (r : ℚ) : ℚ := match w.cap with
  | 611382492 => 1005/1000
  | 2056437386 => 1016/1000
  | 5333738689 => 1041/1000
  | 12148001999 => 1095/1000
  | 23265933138 => 1187/1000
  | 39128479546 => 1328/1000
  | 55336026449 => 1484/1000
  | 71761947897 => 1655/1000
  | _ => r
def budget (w : Row) : ℚ := match w.cap with
  | 1024 => pool
  | 611382492 => 1669/100000
  | 2056437386 => 171/10000
  | 5333738689 => 1804/100000
  | _ => Flex.budget w

theorem bits : targetRate^1000 ≤ 1/2 := by decide +kernel
theorem valid (w : Row) (hw : w ∈ tightTable) :
    budget w ≤ Flex.budget w ∧ 0 ≤ hazard w (budget w) ∧ hazard w (budget w) ≤ 1/2 ∧
    arg w (budget w) ≤ 1 ∧ 3*Alt131.c ≤ 5*rate w (budget w) ∧
    Primary.allowance*bill w (rate w (budget w)) ≤ targetRate/2^127 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem spread (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    0 ≤ center w r ∧ center w r ≤ core w r ∧ core w r ≤ r ∧
    center w r * pool + (core w r-center w r)*sideCap + (r-core w r)*restCap ≤ budget w := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

#print axioms valid
#print axioms spread
#print axioms bits
end
end Short2755.Primary.RootGame.Reserve
