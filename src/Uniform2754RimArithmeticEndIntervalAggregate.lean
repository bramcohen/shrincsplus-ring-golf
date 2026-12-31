import Uniform2754RimArithmeticEndIntervalGrid28
import Uniform2754RimArithmeticEndIntervalGrid34
import Uniform2754RimArithmeticEndIntervalOutput
import Uniform2754RimArithmeticFusionChain

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {n wL wE : ℕ} {L : Cap.Grid} {out : Values}
  {R : Cut → Adaptive.Support} {E : Adaptive.Support}

theorem Chain.weaken {w A : ℕ} {T : Moments} {need req : Need}
    (a : Chain n w A T need E out) (imp : ∀ c h, req c h → need c h) :
    Chain n w A T req E out :=
  ⟨a.safe, fun c h hc hr => a.result c h hc (imp c h hr)⟩

/-- Enumerate only the eight sorted active cuts, shared by both degrees. -/
structure Eight (P : Cut → Prop) : Prop where
  cut00 : P (0,0)
  cut01 : P (0,1)
  cut02 : P (0,2)
  cut03 : P (0,3)
  cut11 : P (1,1)
  cut12 : P (1,2)
  cut13 : P (1,3)
  cut23 : P (2,3)

theorem Eight.get {P : Cut → Prop} (h : Eight P) (a b : ℕ)
    (hab : a ≤ b) (ha : Cap.Active (a,b)) : P (a,b) := by
  simp only [Cap.Active, Cap.Small] at ha
  have e : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨
      (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨
      (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.cut00
  · exact h.cut01
  · exact h.cut02
  · exact h.cut03
  · exact h.cut11
  · exact h.cut12
  · exact h.cut13
  · exact h.cut23

structure AllCovers (R : Cut → Adaptive.Support) (E : Adaptive.Support) : Prop where
  late : Eight (fun v => Adaptive.Covers [5,4,3,2] v (R v))
  early : Adaptive.Covers [9,8,7,6] (0,0) E

structure NineChains (n wL wE : ℕ) (L : Cap.Grid) (out : Values)
    (R : Cut → Adaptive.Support) (E : Adaptive.Support) : Prop where
  late : Eight (fun v => Chain n wL 56 (trim n) (fun _ _ => True)
    (R v) (Cap.lookup 3 n L v))
  early : Chain n wE 179 (Cap.lookup 3 n L) (fun c _ => c < 6) E out

theorem NineChains.deploy (covers : AllCovers R E) (chains : NineChains n wL wE L out R E) :
    Deployment n wL wE (fun c h => (c,h) ∈ leftToCheck n) L out := by
  constructor
  · intro a b hab ha
    exact (chains.late.get a b hab ha).finish (covers.late.get a b hab ha)
  · refine (chains.early.weaken ?_).finish covers.early
    intro c h mem
    exact Finset.mem_range.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1).1

theorem aggregate34 (covers : AllCovers R E)
    (chains : NineChains 34 1024 1568 Early34.grid out34 R E) :
    MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  final34 (chains.deploy covers)

theorem aggregate28 (covers : AllCovers R E)
    (chains : NineChains 28 864 1280 Early28.grid out28 R E)
    (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  final28 (chains.deploy covers) c h hc hh

#print axioms aggregate34
#print axioms aggregate28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
