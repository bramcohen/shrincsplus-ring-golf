import SignLogInstalledGridMatch2752
import SignLogInstalledGridPath2752
import Uniform2752ReaderTags

/-! A fixed reader template at each usable exterior. The free words and
suffix are sampled independently. Only a capacity inequality on usable
rows is needed to fill in the remaining source copies. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (request unpackCoefficients install)
open _root_.Alias29.Contest (footprint)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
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

section
variable {E K V : Type} {live : E → Prop} {D : Finset Query} {N : ℕ}

structure Template (K V : Type) (live : E → Prop) where
  layer : {e // live e} → Deep SignerLog.sub.sizes K
  tree : {e // live e} → Raw SignerLog.sub.sizes Bool
  labels : {e // live e} → K × Coord → Label
  gate : {e // live e} → Half → Half → ReaderGateP SignerLog.sub.sizes K V
  hd : ∀ u i j, (gate u i j).Δ = layer u
  hk : ∀ u i j, (gate u i j).sk = key i j

variable (G : Template K V live) (i j : Half)

def Template.planned (u : {e // live e}) (N : ℕ) :=
  let g := G.gate u i j
  sched (n := N) (schema g.Δ).service (N0 g.Δ (N1 g.fams))
    (G.tree u) (G.labels u) g.sk (uses_schema (schema g.Δ))

abbrev active (live : E → Prop) (w : LocalPool E D N) := live w.1

def Template.placed (u : {w : LocalPool E D N // active live w}) : Tables D :=
  fun x => (refill (G.gate ⟨u.val.1,u.property⟩ i j) u.val.2.1).T x.val

variable (coins : E → Coins)
  (fallback : LocalPool E D N → Half → Half → Tables D)

def Template.draw : Draw (LocalPool E D N) K V N D where
  usable := active live
  layer u := G.layer ⟨u.val.1,u.property⟩
  tree u := G.tree ⟨u.val.1,u.property⟩
  labels u := G.labels ⟨u.val.1,u.property⟩
  suffix u := u.val.2.2
  gate u a b := refill (G.gate ⟨u.val.1,u.property⟩ a b) u.val.2.1
  hd u a b := G.hd ⟨u.val.1,u.property⟩ a b
  hk u a b := G.hk ⟨u.val.1,u.property⟩ a b
  coins w := coins w.1
  fallback := fallback

def Template.swapAt (D : Finset Query) (N : ℕ) (e : E) : Equiv.Perm (Choices D N) :=
  if h : live e then switchWords D (G.planned i j ⟨e,h⟩ N) else Equiv.refl _

theorem Template.exchange :
    let B := G.draw coins fallback
    ∃ π : Equiv.Perm (LocalPool E D N), ∀ w,
      B.before (π w) i j = B.lastTable w i j ∧ B.coins (π w) = B.coins w := by
  intro B
  obtain ⟨π,hπ⟩ := switchRows (G.swapAt i j D N)
  refine ⟨π,?_⟩
  rintro ⟨e,x⟩
  rw [hπ]
  refine ⟨?_,rfl⟩
  by_cases h : live e
  · let u : {e // live e} := ⟨e,h⟩
    let g := G.gate u i j
    have old : B.usable (e,x) := h
    have new : B.usable (e,G.swapAt i j D N e x) := h
    rw [Draw.before,dif_pos new,Draw.lastTable,dif_pos old]
    funext q
    change (refill g (G.swapAt i j D N e x).1).T q.val =
      destS (schema (G.layer u)) (N0 (G.layer u) (N1 g.fams)) (G.tree u) (G.labels u)
        (key i j) (refill g x.1).T x.2 q.val
    rw [Template.swapAt,dif_pos h,← G.hd u i j,← G.hk u i j]
    exact complete_switch g.T (G.planned i j u N) x q
  · rw [Template.swapAt,dif_neg h]
    have inactive : ¬ B.usable (e,x) := h
    change B.before (e,x) i j = B.lastTable (e,x) i j
    rw [Draw.before,dif_neg inactive,Draw.lastTable,dif_neg inactive]

variable [Fintype E] (original : E → Half → Half → Tables D)

/-- Compare each physical atom only against its usable demand.
No cardinality for the fallback portion is supplied. -/
def Template.room (N : ℕ) : Prop :=
  ∀ a b (y : Coins × Tables D),
    Fintype.card {u : {w : LocalPool E D N // active live w} //
      (coins u.val.1,G.placed a b u) = y} ≤
    Fintype.card {w : LocalPool E D N // (coins w.1,original w.1 a b) = y}

theorem Template.matching (cap : G.room coins original N) :
    ∃ back : LocalPool E D N → Half → Half → Tables D, ∀ a b (f : Tables D → Coins → ℚ),
      (𝔼 w, f ((G.draw coins back).before w a b) (coins w.1)) =
        𝔼 w : LocalPool E D N, f (original w.1 a b) (coins w.1) := by
  have matchAt (a b : Half) := fillFallback (active (D := D) (N := N) live)
    (fun w => coins w.1) (G.placed a b) (fun w => original w.1 a b) (cap a b)
  choose π hπ using matchAt
  let back := fun w a b => original (π a b w).1 a b
  refine ⟨back,fun a b f => ?_⟩
  refine Fintype.expect_equiv (π a b) _ _ ?_
  intro w
  rw [(hπ a b).1 w]
  unfold Draw.before
  split
  · rename_i h
    exact congrArg (fun y => f y (coins w.1)) ((hπ a b).2 ⟨w,h⟩).symm
  · rfl
end

section
variable {A R H : Type} [Fintype A] [Fintype R] [Fintype H] [Nonempty R] [Nonempty H]
    (p : A → ℚ) (nn : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) (good : A → Prop)

include nn one in
theorem productDead :
    (Fintype.card {w : (Tickets p × R) × H // ¬ good w.1.1.1} : ℚ) =
      (∑ x ∈ univ.filter (fun x => ¬ good x), p x) * Fintype.card ((Tickets p × R) × H) := by
  let e := Equiv.prodAssoc (Tickets p) R H
  let f : {w : (Tickets p × R) × H // ¬ good w.1.1.1} ≃
      {w : Tickets p × (R × H) // ¬ rowsLive p good w} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr f, Fintype.card_congr e]
  exact countDead p nn one good

omit [Fintype H] in
include nn one in
theorem productLive (small : (∑ x ∈ univ.filter (fun x => ¬ good x), p x) < 1) :
    Nonempty {w : (Tickets p × R) × H // good w.1.1.1} := by
  obtain ⟨⟨⟨t,r⟩,ht⟩⟩ := someLive (E := R) p nn one good small
  exact ⟨⟨((t,r),Classical.choice inferInstance),ht⟩⟩

omit [Nonempty R] in
include nn one in
theorem productOriginal (f : R → ℚ) :
    (𝔼 w : (Tickets p × R) × H, f w.1.2) = 𝔼 r, f r := by
  have := tickets_pos p nn one
  rw [prodMean]
  simp only [ignoreMean]
  rw [prodMean]
  exact ignoreMean (X := Tickets p) (𝔼 r, f r)
end

section Complete
variable {K V : Type}
variable {J Z : Type} [Fintype Z] [DecidableEq J] {keys : ProbComp J}
  (F : J → Failures) (T : Tags J Z) (a : Adversary SignerLog.sub.sizes)
  (D : Finset Query) (R : Type) (N : ℕ)
  (σ : SecretKey → BitVec 128) (sites : ∀ sk b, request (σ sk) b ∈ D)

abbrev Rows := Tickets T.p × Pool a D R

def eligible (e : Rows T a D R) : Prop := usable (F (T.key e.1.1))

def coinAt (e : Rows T a D R) : Coins := privateTape a D R e.2

def originalAt (e : Rows T a D R) (i j : Half) : Tables D :=
  source a D R σ sites (key i j) e.2

/-- The fallback is constructed, and no schedule stability or column
permutation needs to be supplied. The sole distribution condition on
the gate templates concerns the usable part of the pre-exchange table. -/
theorem completeTransfer [Fintype R] [Nonempty R] (Q : ℕ)
    (rep : T.Represents keys) (law : Laws keys F)
    (P : Template K V (eligible F T a D R))
    (cap : P.room (coinAt T a D R) (originalAt T a D R σ sites) N)
    (domain : logDomain a ⊆ D) (complete : SignerLog.sub.Completeness)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ D) :
    ∃ back : LocalPool (Rows T a D R) D N → Half → Half → Tables D,
      let B := P.draw (coinAt T a D R) back
      Nonempty {w // B.usable w} ∧
      (Fintype.card {w // ¬ B.usable w} : ℚ) =
        lostMass F T * Fintype.card (LocalPool (Rows T a D R) D N) ∧
      logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (B.score a Q)) := by
  have one := leaves_one T rep
  have := tickets_pos T.p T.p_nn one
  have := pool_nonempty a D R
  obtain ⟨back,matchAt⟩ := P.matching (coinAt T a D R) (originalAt T a D R σ sites) cap
  let good := fun z => usable (F (T.key z))
  refine ⟨back, productLive (R := Pool a D R) (H := Choices D N) T.p T.p_nn one good
    ((lost_small F T rep law).trans_lt (by norm_num)),
    productDead (R := Pool a D R) (H := Choices D N) T.p T.p_nn one good, ?_⟩
  let B := P.draw (coinAt T a D R) back
  refine B.transfer a Q σ sites ?_ (fun i j => P.exchange i j (coinAt T a D R) back)
    domain complete covers
  intro i j f
  exact (matchAt i j f).trans ((productOriginal (H := Choices D N) T.p T.p_nn one
    (fun r => f (source a D R σ sites (key i j) r) (privateTape a D R r))).trans
      (source_mean a D R σ sites (key i j) f))

#print axioms Template.exchange
#print axioms Template.matching
#print axioms productDead
#print axioms productLive
#print axioms productOriginal
#print axioms completeTransfer
end Complete
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
