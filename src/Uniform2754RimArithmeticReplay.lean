import Uniform2754RimArithmeticCenterProof
import Uniform2754RimArithmeticScaleBanks
import Uniform2754RimArithmeticEndWiden
import Uniform2754RimArithmeticDefFast
import Uniform2754RimArithmeticGroup
import Uniform2754RimArithmeticScaleCenter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 1200000
section
/-- The four-slot domain uses the uniform mass bound. Outside this domain
we can instead size the radix from the actual coefficient sums. -/
def dot (p : Pattern) (c f : ℕ) (q : ℕ → ℤ) : ℤ :=
  if p.length = 4 ∧ c+f ≤ 78 then
    reusedDot (c+f) (readRanks (fastRanks p) c f (2^1536)) q
  else
    let s := columnShift q (c+f)
    let mass := packedRanks p c f 1 * reverseDigits s 1 q (c+f)
    packedKernelDot p c f s (2^(mass.log2+1)) q

theorem dot_eq (p : Pattern) (c f : ℕ) (q : ℕ → ℤ) :
    dot p c f q = ((List.range (c+f+1)).map fun i => (kernel p c f i:ℤ) * q i).sum := by
  unfold dot
  split
  · next h => rw [readRanks_eq,reusedDot_eq p c f q h.1 h.2]
  · apply packedKernelDot_eq
    · intro i hi
      have h := (abs_le.mp (columnShift_bound q (c+f) i hi)).1
      omega
    · exact Nat.lt_log2_self

def packedApplyKernel (p : Pattern) (q : ℕ → ℕ → ℤ) (c h : ℕ) :=
  ((List.range (h+1)).map fun f =>
    (h.choose f : ℤ) * dot p c f (fun i => q i (h-f))).sum

theorem packedApplyKernel_eq (p : Pattern) (q : ℕ → ℕ → ℤ) (c h : ℕ) :
    packedApplyKernel p q c h = applyKernel p q c h := by
  simp only [packedApplyKernel,dot_eq,applyKernel]

def packedPool (hs : List ℕ) (A : ℕ) (T : Moments) : Moments := fun u c h =>
  ((grouped (rows hs u)).map fun t => packedApplyKernel t.1 (merge A T t.2) c h).sum

theorem packedPool_eq (hs : List ℕ) (A : ℕ) (T : Moments) :
    packedPool hs A T = pooled hs A T := by
  funext u c h
  simp only [packedPool,packedApplyKernel_eq,pooled]

theorem numerator_packed (c h : ℕ) :
    numerator c h = packedPool [9,8,7,6] 179 (packedPool [5,4,3,2] 56 guards) (0,0) c h := by
  rw [packedPool_eq,packedPool_eq,numerator_eq]

#print axioms numerator_packed
end

/-- Evaluate exact two-slot banks with the packed rank and signed dot operations.
The bank proof permits subcomputations to be checked separately. -/
def replayBlock {H : ℕ} (B : Bank H) (K : Bank (H-2)) (A : ℕ) (T : Moments) :
    Moments := fun u c h =>
  ((grouped (B.val u)).map fun z => ((grouped z.2).map fun w =>
    ((grouped (K.val w.1)).map fun k =>
      packedApplyKernel (z.1++k.1) (combined A T w.2 k.2) c h).sum).sum).sum

theorem replayBlock_eq {H : ℕ} (B : Bank H) (K : Bank (H-2)) (A : ℕ) (T : Moments) :
    replayBlock B K A T = joinedPool B K A T := by
  funext u c h
  simp only [replayBlock,packedApplyKernel_eq,joinedPool,continueAt]

def guardTable : Moments := fun u c h =>
  if h = 0 ∧ c ≤ 78 then centerValues[c]?.getD 0 else guards u c h

theorem guardTable_eq : guardTable = guards := by
  funext u c h
  unfold guardTable
  split
  · next hp =>
    rw [hp.1,guards_center,centerGuard_eq _ hp.2]
  · rfl

def replay (c h : ℕ) : ℤ :=
  replayBlock bank9 bank7 179 (replayBlock bank5 bank3 56 guardTable) (0,0) c h

theorem replay_eq (c h : ℕ) : replay c h = numerator c h := by
  simp only [replay,guardTable_eq,replayBlock_eq,numerator_joined]

#print axioms replay_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
