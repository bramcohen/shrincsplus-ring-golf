import Uniform2754RimArithmeticEndIntervalOnly34
import Uniform2754RimArithmeticEndIntervalResult
import Uniform2754RimArithmeticFusionChain
import Uniform2754RimArithmeticScaleAdaptiveEarly
import Uniform2754RimArithmeticScaleAdaptiveAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
section
section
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

#print axioms aggregate34
end

variable {n wL wE : ℕ} {L : Cap.Grid} {out : Values}
  {R : Cut → Adaptive.Support} {E : Adaptive.Support}

/-- Keep the common radix and tables, but shorten the late output triangle at each cut. -/
structure RadiusChains (n wL wE : ℕ) (L : Cap.Grid) (out : Values)
    (R : Cut → Adaptive.Support) (E : Adaptive.Support) : Prop where
  late : Eight (fun v => Chain n wL 56 (trim n) (fun c h => c+h+Adaptive.loss v ≤ n)
    (R v) (Cap.lookup 3 n L v))
  early : Chain n wE 179 (Cap.lookup 3 n L) (fun c _ => c < 6) E out

private theorem guardSym (n : ℕ) (hn : n ≤ 78) (v : Cut) (i j : ℕ) (h : i+j ≤ n) :
    trim n v.swap i j = trim n v i j := by
  rw [trim_eq _ hn h,trim_eq _ hn h,Cap.guards_swap n hn v i j h]

private theorem gridSym (L : Cap.Grid) (n : ℕ) (v : Cut) (i j : ℕ) (_ : i+j ≤ n) :
    Cap.lookup 3 n L v.swap i j = Cap.lookup 3 n L v i j := by
  simp only [Cap.lookup,Prod.fst_swap,Prod.snd_swap,min_comm v.2 v.1,max_comm v.2 v.1]

theorem RadiusChains.inputs (chains : RadiusChains n wL wE L out R E)
    (covers : AllCovers R E) (hn : n ≤ 78) :
    Adaptive.needs n (Cap.later n) (Cap.lookup 3 n L) := by
  intro a b hab ha i j hij
  have h : i+j ≤ n := by omega
  have t := (chains.late.get a b hab ha).finish (covers.late.get a b hab ha)
  refine Eq.trans ?_ (table_ok t (guardSym n hn) i j h hij)
  exact Cap.block_congr n [5,4,3,2] 56 (Cap.guards n) (trim n) (a,b) i j h
    (fun v r s hrs => (trim_eq v hn (hrs.trans h)).symm)

/-- The fixed earlier support proves the substitution even if the early chain
uses a different ordering or grouping with its own proof of coverage. -/
theorem RadiusChains.scaled (chains : RadiusChains n wL wE L out R E)
    (covers : AllCovers R E) (hn : n ≤ 78) (c h : ℕ) (hc : c < 6) (hh : c+h ≤ n) :
    numerator c h = (1020 * 32400^2)^(78-n) * out c h := by
  rw [Cap.numerator_eq n c h hh hn]
  apply congrArg (fun z : ℤ => (1020 * 32400^2)^(78-n) * z)
  have a := Adaptive.run_radius n Adaptive.earlyRoutes _ _ Adaptive.early_charged
    (chains.inputs covers hn) c h hh
  unfold Adaptive.run at a
  rw [Adaptive.plain_eq n _ _ _ _ _ Adaptive.earlyRoutes_ok (Cap.later_swap n hn) c h hh,
    Adaptive.plain_eq n _ _ _ _ _ Adaptive.earlyRoutes_ok (gridSym L n) c h hh] at a
  exact a.trans (table_ok (chains.early.finish covers.early) (gridSym L n) c h hh hc)

private theorem radiusExact (chains : RadiusChains n wL wE L out R E)
    (covers : AllCovers R E) (hn : n ≤ 78) (agree : agreesAt n out)
    (c h : ℕ) (mem : (c,h) ∈ leftToCheck n) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  have m := Finset.mem_filter.mp (Finset.mem_filter.mp mem).1
  exact (chains.scaled covers hn c h (Finset.mem_range.mp (Finset.mem_product.mp m.1).1)
    m.2.2.2).trans (agree c h mem)

theorem aggregateRadius34 (covers : AllCovers R E)
    (chains : RadiusChains 34 1024 1568 Early34.grid out34 R E) :
    MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  refine ⟨fillD1 ?_, fillD2 ?_⟩
  · intro c h mem
    have hh : c+h ≤ 34 := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.2.2
    rw [transfer,radiusExact chains covers (by decide) agrees34 c h mem,Int.cast_natCast]
    exact candidate78_le c h (by omega)
  · intro c h mem
    have m := Finset.mem_filter.mp (Finset.mem_filter.mp mem).1
    exact (chains.scaled covers (by decide) c h
      (Finset.mem_range.mp (Finset.mem_product.mp m.1).1)
      (m.2.2.2.trans (by decide))).trans (agrees28 c h mem)

#print axioms aggregateRadius34
end

theorem coveredRoutes : AllCovers Adaptive.lateRoutes Adaptive.earlyRoutes :=
  ⟨⟨Adaptive.Support500.routes_ok, Adaptive.Support501.routes_ok, Adaptive.Support502.routes_ok,
    Adaptive.Support503.routes_ok, Adaptive.Support511.routes_ok, Adaptive.Support512.routes_ok,
    Adaptive.Support513.routes_ok, Adaptive.Support523.routes_ok⟩, Adaptive.earlyRoutes_ok⟩

abbrev LateChains (n w : ℕ) (L : Cap.Grid) :=
  Eight (fun v => Chain n w 56 (trim n) (fun c h => c+h+Adaptive.loss v ≤ n)
    (Adaptive.lateRoutes v) (Cap.lookup 3 n L v))

abbrev EarlyChain (n w : ℕ) (L : Cap.Grid) (out : Values) :=
  Chain n w 179 (Cap.lookup 3 n L) (fun c _ => c < 6) Adaptive.earlyRoutes out

theorem checked34 (early : EarlyChain 34 1568 Early34.grid out34)
    (late : LateChains 34 1024 Early34.grid) :
    MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  aggregateRadius34 coveredRoutes ⟨late,early⟩

#print axioms checked34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
