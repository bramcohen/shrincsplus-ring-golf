import Uniform2754RimArithmeticEndIntervalAggregate
import Uniform2754RimArithmeticScaleAdaptiveEarly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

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

theorem aggregateRadius28 (covers : AllCovers R E)
    (chains : RadiusChains 28 864 1280 Early28.grid out28 R E)
    (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  fillD2 (radiusExact chains covers (by decide) agreesAt28) c h hc hh

#print axioms aggregateRadius34
#print axioms aggregateRadius28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
