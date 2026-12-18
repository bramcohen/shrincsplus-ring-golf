import PulseFinish
namespace Short2755.Primary.RootGame.Focus
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

-- An optional intermediate target. The stricter comparison remains available.
def targetRate : ℚ := 99654/10^5
def pool : ℚ := 13890/10^6
def restCap : ℚ := 3/1000
def factor (w : Row) : ℚ := match w.cap with
  | 39128479546 => 1527/1000
  | 55336026449 => 1806/1000
  | 1024 | 611382492 | 2056437386 | 5333738689 | 12148001999 | 23265933138 => 0
  | _ => 2131/1000
def core (w : Row) (r : ℚ) := if factor w = 0 then r else factor w
def budget (w : Row) : ℚ := match w.cap with
  | 1024 => pool
  | 611382492 => 141/10000
  | 2056437386 => 145/10000
  | 5333738689 => 153/10000
  | _ => Flex.budget w

theorem bits : targetRate^200 ≤ 1/2 := by decide +kernel
theorem valid (w : Row) (hw : w ∈ tightTable) :
    budget w ≤ Flex.budget w ∧ 0 ≤ hazard w (budget w) ∧ hazard w (budget w) ≤ 1/2 ∧
    arg w (budget w) ≤ 1 ∧ 3*Alt131.c ≤ 5*rate w (budget w) ∧
    Primary.allowance*bill w (rate w (budget w)) ≤ targetRate/2^127 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem spread (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    0 ≤ core w r ∧ core w r ≤ r ∧
    core w r * pool + (r-core w r)*restCap ≤ budget w := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

#print axioms valid
#print axioms spread
#print axioms bits
end
end Short2755.Primary.RootGame.Focus
