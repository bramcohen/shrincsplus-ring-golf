import Uniform2754RimArithmeticScaleAdaptiveSplit
import Uniform2754RimArithmeticScaleReducedGrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Pool
set_option maxHeartbeats 1200000

abbrev Support := List (Pattern × Hist (Cut × ℕ))

def ascending (u : Cut) := if u.1 ≤ u.2 then u else u.swap

def ordered (L : Hist Row) : Hist Row :=
  compress Pool.code (L.map fun z => ((z.1.1,ascending z.1.2.1,z.1.2.2),z.2))

theorem ordered_eq (L : Hist Row) (g : Row → ℤ) :
    eval (ordered L) g =
    eval L (fun z => g (z.1,ascending z.2.1,z.2.2)) := by
  rw [ordered,eval_compress]
  simp [Pool.eval,Function.comp_def]

def Covers (hs : List ℕ) (u : Cut) (R : Support) : Prop :=
  ∀ g : Pattern → Cut → ℕ → ℤ,
   (R.map fun p => eval p.2 (fun t => g p.1 t.1 t.2)).sum =
   runSlots hs u (fun p v d => g p (ascending v) d)

theorem covers_grouped (hs : List ℕ) (u : Cut) :
    Covers hs u (grouped (ordered (rows hs u))) := by
  intro g
  rw [grouped_sum (α:=Pattern) (β:=Cut × ℕ) _ (fun p t => g p t.1 t.2),ordered_eq]
  exact eval_rows hs u (fun p v d => g p (ascending v) d)

/-- Kernels evaluated on literal grouped lists may be supplied by
independent per-pattern checks. Only the projected triangle is used. -/
theorem plain_eq (n : ℕ) (hs : List ℕ) (A : ℕ) (T : Moments) (u : Cut)
    (R : Support) (cover : Covers hs u R)
    (sym : ∀ v i j, i+j ≤ n → T v.swap i j = T v i j)
    (c h : ℕ) (hc : c+h ≤ n) :
    (R.map fun z => piece (full n) z.1 c (message z.2 A T) h).sum =
    Cap.block n hs A T u c h := by
  have e (p : Pattern) (v : Cut) (d : ℕ) :
      Cap.contract n A T p (ascending v) d c h = Cap.contract n A T p v d c h := by
    unfold ascending
    split
    · rfl
    · let U : Moments := fun w => T w.swap
      exact Cap.contract_congr n A U T p v d c h hc
        (fun i j hij => sym v i j (hij.trans hc))
  have g := cover (fun p v d => Cap.contract n A T p v d c h)
  simp only [e] at g
  simp only [piece_message,row_eq,Cap.block]
  exact g

theorem plain_certificate (n : ℕ) (hs : List ℕ) (A : ℕ) (T : Moments) (u : Cut)
    (R : Support) (cover : Covers hs u R)
    (sym : ∀ v i j, i+j ≤ n → T v.swap i j = T v i j)
    (c h : ℕ) (hc : c+h ≤ n) (val : Pattern × Hist (Cut × ℕ) → ℤ)
    (check : ∀ z ∈ R, val z = piece (full n) z.1 c (message z.2 A T) h) :
    (R.map val).sum = Cap.block n hs A T u c h := by
  rw [←plain_eq _ _ _ _ _ _ cover sym c h hc]
  exact congrArg List.sum (List.map_congr_left check)

#print axioms plain_certificate
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
