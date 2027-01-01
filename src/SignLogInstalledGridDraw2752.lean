import SignLogInstalledGridMean2752
import SignLogInstalledGrid2752

/-! A concrete price on the same usable grid as the service path.
Usability, the installed mixture and the free-coordinate reindexing
are supplied by the physical preparation. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open ShrincsGolf Finset OracleComp
open _root_.Alias29.U2752
open _root_.Alias29.Contest (extend footprint mem_footprint_query_inl mem_footprint_query_inr)
open _root_.Alias29.U2754.Images (request)
open _root_.Uniform2752.Machine.Retained (failed)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (wins)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute coin)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
set_option exponentiation.threshold 10000
attribute [local irreducible] footprint

theorem execute_restrict {A : Type} (D : Finset Query) (h : Hash)
    (c : Coins) (prog : OracleComp World A) (n : ℕ) (sub : footprint prog ⊆ D) :
    execute (extend D ∅ (fun e => h e.val)) c prog n = execute h c prog n := by
  induction prog using OracleComp.inductionOn generalizing n with
  | pure a => rfl
  | query_bind q k ih =>
    cases q with
    | inl m =>
      apply ih (coin c n m) (n+1)
      intro r hr
      exact sub ((mem_footprint_query_inl m k r).mpr ⟨coin c n m,hr⟩)
    | inr q =>
      have hq := sub ((mem_footprint_query_inr q k q).mpr (.inl rfl))
      let g := extend D ∅ (fun e => h e.val)
      have same : g q = h q := by
        unfold g extend
        rw [dif_pos hq] <;> rfl
      change execute g c (k (g q)) n = execute h c (k (h q)) n
      rw [same]
      apply ih (h q) n
      intro r hr
      exact sub ((mem_footprint_query_inr q k r).mpr (.inr ⟨h q,hr⟩))

variable {Ω K V : Type} {N : ℕ}

/-- The fallback table has no usability condition. On usable copies the
source is the placed table and the target is the exchanged destination. -/
structure Draw (Ω K V : Type) (N : ℕ) (D : Finset Query) where
  usable : Ω → Prop
  layer : {ω // usable ω} → Deep SignerLog.sub.sizes K
  suffix : {ω // usable ω} → Tp N
  tree : {ω // usable ω} → Raw SignerLog.sub.sizes Bool
  labels : {ω // usable ω} → K × Coord → Label
  gate : {ω // usable ω} → Half → Half → ReaderGateP SignerLog.sub.sizes K V
  hd : ∀ ω i j, (gate ω i j).Δ = layer ω
  hk : ∀ ω i j, (gate ω i j).sk = key i j
  fallback : Ω → Half → Half → Tables D
  coins : Ω → Coins

variable {D : Finset Query} (B : Draw Ω K V N D)
  (a : Adversary SignerLog.sub.sizes) (Q : ℕ)

def Draw.before (ω : Ω) (i j : Half) : Tables D :=
  if u : B.usable ω then fun e => (B.gate ⟨ω,u⟩ i j).T e.val else B.fallback ω i j

def Draw.oracle (ω : {ω // B.usable ω}) (i j : Half) :=
  gridDestP B.layer B.suffix B.tree B.labels B.gate ω i j

def Draw.lastTable (ω : Ω) (i j : Half) : Tables D :=
  if u : B.usable ω then fun e => B.oracle ⟨ω,u⟩ i j e.val else B.fallback ω i j

def Draw.score : PairValues Ω :=
  fun ω i j => paidWin a Q D (key i j) (B.lastTable ω i j) (B.coins ω)

theorem Draw.score_le (ω : Ω) (i j : Half) : B.score a Q ω i j ≤ 1 := by
  unfold Draw.score paidWin
  split_ifs <;> norm_num

def Draw.keep (ω : Ω) (i j : Half) : Prop :=
  ¬ failed SignerLog.sub D (key i j) (B.lastTable ω i j) ∧
    wins Q (execute (extend D ∅ (B.lastTable ω i j)) (B.coins ω) (counted a (key i j)) 0)

theorem Draw.score_eq (ω : Ω) (i j : Half) :
    B.score a Q ω i j = ind (B.keep a Q ω i j) := by
  unfold Draw.score paidWin ind Draw.keep
  by_cases bad : failed SignerLog.sub D (key i j) (B.lastTable ω i j)
  · rw [if_pos bad, if_neg (fun h => h.1 bad)]
  · simp [bad]

theorem Draw.keep_usable (ω : {ω // B.usable ω}) (i j : Half)
    (sub : footprint (counted a (key i j)) ⊆ D) :
    B.keep a Q ω.val i j ↔
      ¬ failed SignerLog.sub D (key i j) (fun e => B.oracle ω i j e.val) ∧
      wins Q (execute (B.oracle ω i j) (B.coins ω.val) (counted a (key i j)) 0) := by
  have eq : B.lastTable ω.val i j = fun e => B.oracle ω i j e.val := dif_pos ω.property
  rw [Draw.keep, eq, execute_restrict D _ _ _ _ sub]

variable [Fintype Ω] [Nonempty Ω]
  (σ : SecretKey → BitVec 128) (sites : ∀ sk j, request (σ sk) j ∈ D)

def Draw.prepare
    (pm : ∀ i j, ∀ F : Tables D → Coins → ℚ,
      univ.expect (fun ω => F (B.before ω i j) (B.coins ω)) =
        lawAt D σ sites (key i j) (fun y => coinMean a (F y)))
    (ff : ∀ i j, ∃ π : Equiv.Perm Ω, ∀ ω,
      B.before (π ω) i j = B.lastTable ω i j ∧ B.coins (π ω) = B.coins ω) :
    Preparation a Q D σ sites (B.score a Q) where
  source := B.before
  target := B.lastTable
  coin := B.coins
  mixture := pm
  exchange := ff
  path _ _ _ := le_rfl

theorem Draw.transfer
    (pm : ∀ i j, ∀ F : Tables D → Coins → ℚ,
      univ.expect (fun ω => F (B.before ω i j) (B.coins ω)) =
        lawAt D σ sites (key i j) (fun y => coinMean a (F y)))
    (ff : ∀ i j, ∃ π : Equiv.Perm Ω, ∀ ω,
      B.before (π ω) i j = B.lastTable ω i j ∧ B.coins (π ω) = B.coins ω)
    (domain : logDomain a ⊆ D) (complete : SignerLog.sub.Completeness)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ D) :
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (B.score a Q)) :=
  (B.prepare a Q σ sites pm ff).transfer domain complete covers

#print axioms Draw.transfer
#print axioms execute_restrict
#print axioms Draw.score_le
#print axioms Draw.score_eq
#print axioms Draw.keep_usable
#print axioms Draw.prepare
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
