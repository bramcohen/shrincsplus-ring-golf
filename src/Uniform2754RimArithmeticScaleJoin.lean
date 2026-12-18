import Uniform2754RimArithmeticScalePair
import Uniform2754RimArithmeticGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 1500000

def offset (d : ℕ) (L : Hist (Cut × ℕ)) : Hist (Cut × ℕ) :=
  L.map fun z => ((z.1.1,d + z.1.2),z.2)

theorem eval_offset (d : ℕ) (L : Hist (Cut × ℕ)) (g : Cut × ℕ → ℤ) :
    eval (offset d L) g = eval L (fun z => g (z.1,d+z.2)) := by
  simp [eval,offset,Function.comp_def]

/-- Evaluate the scarce prefix costs against the suffix messages before
applying the rank kernel once for the pair of patterns. -/
def combined (A : ℕ) (T : Moments) (D : Hist ℕ) (L : Hist (Cut × ℕ)) (i b : ℕ) :=
  eval D fun d => merge A T (offset d L) i b

theorem combined_apply (A : ℕ) (T : Moments) (D : Hist ℕ) (L : Hist (Cut × ℕ))
    (p : Pattern) (c h : ℕ) :
    applyKernel p (combined A T D L) c h =
    eval D (fun d => eval L (fun z => contract A T p z.1 (d+z.2) c h)) := by
  have e (d : ℕ) : eval L (fun z => contract A T p z.1 (d+z.2) c h) =
      applyKernel p (merge A T (offset d L)) c h := by
    rw [applyKernel_eq,eval_offset]
  simp only [e,combined,applyKernel,eval_map_sum,eval_left]

def continueAt (A : ℕ) (T : Moments) (D : Hist ℕ) (L : Hist Row)
    (p : Pattern) (c h : ℕ) :=
  ((grouped L).map fun k => applyKernel (p++k.1) (combined A T D k.2) c h).sum

theorem continueAt_eq (A : ℕ) (T : Moments) (D : Hist ℕ) (L : Hist Row)
    (p : Pattern) (c h : ℕ) :
    continueAt A T D L p c h =
    eval D (fun d => eval L (fun z => contract A T (p++z.1) z.2.1 (d+z.2.2) c h)) := by
  have e (d : ℕ) := grouped_sum (α:=Pattern) (β:=Cut × ℕ) L
    (fun q z => contract A T (p++q) z.1 (d+z.2) c h)
  simp only [continueAt,combined_apply,← e,eval_map_sum]

def joinedPool {H : ℕ} (B : Bank H) (K : Bank (H-2)) (A : ℕ) (T : Moments) :
    Moments := fun u c h =>
  ((grouped (B.val u)).map fun z => ((grouped z.2).map fun w =>
    continueAt A T w.2 (K.val w.1) z.1 c h).sum).sum

theorem joinedPool_eq {H : ℕ} (B : Bank H) (K : Bank (H-2)) (A : ℕ) (T : Moments) :
    joinedPool B K A T = block [H,H-1,H-2,H-2-1] A T := by
  funext u c h
  rw [bank_block H B K]
  let g := fun p v d => eval (K.val v) (fun z => contract A T (p++z.1) z.2.1 (d+z.2.2) c h)
  have e (p : Pattern) (L : Hist (Cut × ℕ)) :=
    grouped_sum (α:=Cut) (β:=ℕ) L (g p)
  have f := grouped_sum (α:=Pattern) (β:=Cut × ℕ) (B.val u)
    (fun p v => g p v.1 v.2)
  unfold g at e f
  simp only [joinedPool,continueAt_eq,e,f,halves]

#print axioms joinedPool_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
