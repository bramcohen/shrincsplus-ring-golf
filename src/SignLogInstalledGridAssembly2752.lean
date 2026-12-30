import SignLogInstalledGridLocal2752
import Uniform2752CoupledInstall
import Uniform2752ReaderTags

/-! Combine the physical pool with the reader source. Usability is fixed
by the sampled source leaf. Column shuffles are allowed to reassign that
leaf but must give the same private coins and the actual gate words. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (request unpackCoefficients install)
open _root_.Alias29.Contest (footprint)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000


variable {J Z : Type} [Fintype Z] [DecidableEq J] {keys : ProbComp J}
  (F : J → Failures) (T : Tags J Z) (a : Adversary SignerLog.sub.sizes)
  (D : Finset Query) (R : Type) (N : ℕ)

abbrev Exterior :=
  Tickets (rawMass unpackCoefficients) × Tickets (coinSample a).law.wt × Tickets T.p × R

abbrev Column := LocalPool (Exterior T a R) D N

def reorder : Column T a D R N ≃ Pool a D (Tickets T.p × R × Tp N) where
  toFun x := (x.1.1,x.2.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2.2)
  invFun t := ((t.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1),t.2.1,t.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Live := {w : Carrier T a D R N // ready F T a D R N w}

variable (σ : SecretKey → BitVec 128) (sites : ∀ sk b, request (σ sk) b ∈ D)

/-- Gate and service material on the actual usable rows. The column
permutations need not preserve the source tag. -/
structure Assembly (K V : Type) where
  layer : Live F T a D R N → Deep SignerLog.sub.sizes K
  tree : Live F T a D R N → Raw SignerLog.sub.sizes Bool
  labels : Live F T a D R N → K × Coord → Label
  gate : Live F T a D R N → Half → Half → ReaderGateP SignerLog.sub.sizes K V
  hd : ∀ u i j, (gate u i j).Δ = layer u
  hk : ∀ u i j, (gate u i j).sk = key i j
  column : Half → Half → Carrier T a D R N ≃ Column T a D R N
  coin : ∀ i j (w : Carrier T a D R N), privateTape a D (R × Tp N) w.2 =
    (coinSample a).out (column i j w).1.2.1.1
  tape : ∀ i j (u : Live F T a D R N), u.val.2.2.2.2.2 = (column i j u.val).2.2
  placed : ∀ i j u, (fun e : D => (gate u i j).T e.val) =
    install (σ (key i j)) D (sites (key i j)) (column i j u.val).1.1.1 (column i j u.val).2.1

variable {F T a D R N σ sites} {K V : Type} (C : Assembly F T a D R N σ sites K V)

def Assembly.draw : Draw (Carrier T a D R N) K V N D where
  usable := ready F T a D R N
  layer := C.layer
  suffix u := u.val.2.2.2.2.2
  tree := C.tree
  labels := C.labels
  gate := C.gate
  hd := C.hd
  hk := C.hk
  fallback w i j := install (σ (key i j)) D (sites (key i j))
    (C.column i j w).1.1.1 (C.column i j w).2.1
  coins w := privateTape a D (R × Tp N) w.2

variable (i j : Half)

theorem Assembly.before (w : Carrier T a D R N) :
    C.draw.before w i j = install (σ (key i j)) D (sites (key i j))
      (C.column i j w).1.1.1 (C.column i j w).2.1 := by
  unfold Draw.before
  split
  · rename_i h
    exact C.placed i j ⟨w,h⟩
  · rfl

theorem Assembly.physical [Fintype R] [Nonempty R] (rep : T.Represents keys)
    (f : Tables D → Short2755.Primary.RootGame.Alias29.External.Projection.Coins → ℚ) :
    (𝔼 w, f (C.draw.before w i j) (C.draw.coins w)) =
      lawAt D σ sites (key i j) (fun y => coinMean a (f y)) := by
  have := tickets_pos T.p T.p_nn (leaves_one T rep)
  refine Eq.trans ?_ (source_mean a D (Tickets T.p × R × Tp N) σ sites (key i j) f)
  refine Fintype.expect_equiv ((C.column i j).trans (reorder T a D R N)) _ _ ?_
  intro w
  rw [C.before]
  exact congrArg (f _) (C.coin i j w)


def Assembly.plan (x : Column T a D R N) : Plan D N :=
  if h : C.draw.usable ((C.column i j).symm x) then
    restrictPlan D (C.draw.planAt i j ⟨_,h⟩)
  else idle D N

theorem Assembly.last (high : ∀ sk, (σ sk).toNat = sk.toNat / 2^128)
    (x : Column T a D R N) :
    C.draw.before ((C.column i j).symm (move (C.plan i j) x)) i j =
      C.draw.lastTable ((C.column i j).symm x) i j := by
  rw [C.before, Equiv.apply_symm_apply]
  let w := (C.column i j).symm x
  have hw : C.column i j w = x := Equiv.apply_symm_apply _ _
  by_cases h : C.draw.usable w
  · let u : Live F T a D R N := ⟨w,h⟩
    have hp : C.plan i j x = restrictPlan D (C.draw.planAt i j u) := dif_pos h
    have src := C.placed i j u
    have hu : C.column i j u.val = x := hw
    rw [hu] at src
    have tape : C.draw.suffix u = x.2.2 := (C.tape i j u).trans (congrArg Prod.snd
      (congrArg Prod.snd hu))
    have skip : ∀ b k, (C.draw.planAt i j u).k x.2.2 k ≠
        some (request (σ (key i j)) b) := by
      intro b k hk
      have mem := (C.draw.planAt i j u).inN x.2.2 k _ hk
      exact (mem_filter.mp mem).2 (request_gen _ _ _ (high (key i j)))
    rw [Draw.lastTable, dif_pos h]
    refine (move_installed (C.plan i j) x (C.draw.planAt i j u) hp _ (sites (key i j))
      x.1.1.1 skip (C.gate u i j).T src).trans ?_
    rw [← tape]
    rfl
  · have hp : C.plan i j x = idle D N := dif_neg h
    rw [move_idle _ _ hp, Draw.lastTable, dif_neg h]
    change _ = install _ D (sites (key i j)) (C.column i j w).1.1.1 (C.column i j w).2.1
    rw [hw]
    rfl

theorem Assembly.free [Fintype R] (high : ∀ sk, (σ sk).toNat = sk.toNat / 2^128)
    (stable : Stable (C.plan i j)) :
    ∃ π : Equiv.Perm (Carrier T a D R N), ∀ w,
      C.draw.before (π w) i j = C.draw.lastTable w i j ∧ C.draw.coins (π w) = C.draw.coins w := by
  let e := C.column i j
  let p := Equiv.ofBijective _ (move_bijective _ stable)
  refine ⟨e.trans (p.trans e.symm), ?_⟩
  intro w
  obtain ⟨x,rfl⟩ := e.symm.surjective w
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  refine ⟨C.last i j high x, ?_⟩
  have hc (y : Column T a D R N) :
      C.draw.coins (e.symm y) = (coinSample a).out y.1.2.1.1 := by
    refine (C.coin i j (e.symm y)).trans ?_
    rw [show C.column i j (e.symm y) = y from e.apply_symm_apply y]
  rw [hc, hc]
  rfl


theorem Assembly.transfer [Fintype R] [Nonempty R] (Q : ℕ)
    (rep : T.Represents keys) (law : Laws keys F)
    (high : ∀ sk, (σ sk).toNat = sk.toNat / 2^128)
    (stable : ∀ i j, Stable (C.plan i j))
    (domain : logDomain a ⊆ D) (complete : SignerLog.sub.Completeness)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ D) :
    Nonempty {w // C.draw.usable w} ∧
    (Fintype.card {w // ¬ C.draw.usable w} : ℚ) =
      lostMass F T * Fintype.card (Carrier T a D R N) ∧
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (C.draw.score a Q)) := by
  have := carrier_nonempty T a D R N rep
  refine ⟨ready_nonempty F T a D R N rep law, carrier_count F T a D R N rep, ?_⟩
  exact C.draw.transfer a Q σ sites (fun i j => C.physical i j rep)
    (fun i j => C.free i j high (stable i j)) domain complete covers

#print axioms Assembly.before
#print axioms Assembly.physical
#print axioms Assembly.last
#print axioms Assembly.free
#print axioms Assembly.transfer
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
