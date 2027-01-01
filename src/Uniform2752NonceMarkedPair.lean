import Uniform2752NonceDirectCache
import Uniform2752NonceMarkedHit
import Uniform2752NoncePreColumn

/-! Member-local upper packets and the two cache orientations. See NonceSplice2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
variable [MemberTab (Member F T a D R) D]

variable (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D)
    (Q : ℕ) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type}
    (u : PoolReadout (installedDraw (directRows d hb) Q sites back) a sites E)

theorem markedOrigin (z : carrier (directRows d hb) Q sites × Half × Half)
    (ok : (installedDraw (directRows d hb) Q sites back).usable z.1) :
    let m := cacheMenu (directRows d hb) Q sites back z ok
    UpperOrigin (preBasis PoolReadout.raw (fun _ => m.upperRelease)) (u.index z).1 m
      (runTrial (directRows d hb) Q sites back inside z).h := by
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let ω : {o // B.usable o} := ⟨z.1,ok⟩
  let t := indexAt rs Q sites back ω
  let h := extend D ∅ (MemberTab.tab t)
  let m := (compiled rs Q t).menu
  have atRow : Attached m (rs t).seed h (key z.2.1 z.2.2) (B.gate ω z.2.1 z.2.2) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω z.2.1 z.2.2
  have col := (directSource d t).column hb (MemberTab.tab t)
    (raw := PoolReadout.raw) (release := fun _ => m.upperRelease) (b := (u.index z).1)
    (directRaw d hb Q sites back u z ok) rfl
  have old := preOrigin _ hb col
  have result := upperTransport (preBasis PoolReadout.raw (fun _ => m.upperRelease))
    (u.index z).1 hb atRow (lastKeeps B ω z.2.1 z.2.2) ⟨old.operand,rfl,old.packet⟩
  exact ⟨result.operand,rfl,result.packet⟩

variable (ok : DirectAgreement d hb Q sites back inside u)
    (y z : carrier (directRows d hb) Q sites × Half × Half)
    (uy : (installedDraw (directRows d hb) Q sites back).usable y.1)
    (uz : (installedDraw (directRows d hb) Q sites back).usable z.1)
    (p : P) (eq : (u.index y).1 = (u.index z).1)
    (same : ∀ q ∈ D, Away p q → (runTrial (directRows d hb) Q sites back inside y).h q =
      (runTrial (directRows d hb) Q sites back inside z).h q)

include ok eq same in
theorem markedMenu :
    let l := cacheMenu (directRows d hb) Q sites back y uy
    let r := cacheMenu (directRows d hb) Q sites back z uz
    MenuMatch p l {r with upperRelease := l.upperRelease} := by
  let ev := directCache d hb Q sites back inside u ok
  have left := ev.supplied y uy
  have right := ev.supplied z uz
  dsimp only at left right
  rw [eq] at left
  have forward := ev.agree y z uy uz p eq same
  have backward := ev.agree z y uz uy p eq.symm (fun q mem away => (same q mem away).symm)
  let l := cacheMenu (directRows d hb) Q sites back y uy
  let r := cacheMenu (directRows d hb) Q sites back z uz
  change MenuMatch p l {r with upperRelease := l.upperRelease}
  refine ⟨rfl,left.profile.trans right.profile.symm,left.cap.trans right.cap.symm,?_,?_,?_⟩
  · intro i ne
    change l.active i ↔ r.active i
    dsimp only [l,r]
    rw [left.active,right.active]
    exact ⟨fun yes => (forward i ne yes).active.mp yes,
      fun yes => (backward i ne yes).active.mp yes⟩
  · intro i ne yes s pos
    change (cacheMenu (directRows d hb) Q sites back y uy).active i at yes
    rw [left.active] at yes
    exact (forward i ne yes).picked pos left right
  · have a₁ := markedOrigin d hb Q sites back inside u y uy
    have a₂ := markedOrigin d hb Q sites back inside u z uz
    dsimp only at a₁ a₂
    rw [eq] at a₁
    exact upperPair (preBasis PoolReadout.raw (fun _ => l.upperRelease)) (u.index z).1
      hb (e := {r with upperRelease := l.upperRelease}) a₁ ⟨a₂.operand,rfl,a₂.packet⟩ same

include ok in
theorem markedTransfer (messages : ∀ r m, msg r m ∈ D)
    (a₀ : VisitWitness (runTrial (directRows d hb) Q sites back inside z) D
      (PoolReadout.Basis a E) p)
    (s : SourceRow (installedDraw (directRows d hb) Q sites back) (fun w => (u.index w).1)
      (runTrial (directRows d hb) Q sites back inside) z a₀) :
    let F₀ := (installedDraw (directRows d hb) Q sites back).gate ⟨z.1,uz⟩ z.2.1 z.2.2
    (∀ r, r ≠ p → a₀.old.kept r →
      (runTrial (directRows d hb) Q sites back inside z).kept r) ∧
    (∀ q es, (∀ r, s.g.G.U.chain r → s.g.G.U.uavail es r = F₀.U.uavail es r) →
      (viewOf F₀).hit packetPlace p q es → (viewOf s.g.G).hit packetPlace p q es) := by
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  have away : ∀ q ∈ D, Away p q → (tr s.y).h q = (tr z).h q := by
    intro q _ off
    change (runTrial rs Q sites back inside s.y).h q = _
    rw [← s.old]
    apply a₀.hashEq
    rintro ⟨j,rfl⟩
    exact off (packetRow p a₀.pair.zeros j)
  have m := markedMenu d hb Q sites back inside u ok s.y z s.useRow uz p s.same away
  constructor
  · intro r ne
    have l := trialKept a Q B inside (drawKey B) (retained rs Q sites back) s.y s.useRow
    have r' := trialKept a Q B inside (drawKey B) (retained rs Q sites back) z uz
    change (runTrial rs Q sites back inside s.y).kept = _ at l
    change (runTrial rs Q sites back inside z).kept = _ at r'
    rw [s.old,l,r']
    exact (m.active r ne).mp
  · intro q es
    rw [s.actual]
    let i : {w // B.usable w} := ⟨s.y.1,s.useRow⟩
    let j : {w // B.usable w} := ⟨z.1,uz⟩
    let t := indexAt rs Q sites back i
    let v := indexAt rs Q sites back j
    let l := (compiled rs Q t).menu
    let r := (compiled rs Q v).menu
    have old : Attached l (rs t).seed (ordinaryHash t) (key s.y.2.1 s.y.2.2)
        (B.gate i s.y.2.1 s.y.2.2) :=
      attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back i s.y.2.1 s.y.2.2
    have newRow : Attached r (rs v).seed (ordinaryHash v) (key z.2.1 z.2.2)
        (B.gate j z.2.1 z.2.2) :=
      attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back j z.2.1 z.2.2
    obtain ⟨md,hid,up⟩ := gateFields rs Q sites back i s.y.2.1 s.y.2.2
    obtain ⟨md',hid',up'⟩ := gateFields rs Q sites back j z.2.1 z.2.2
    have keys : key s.y.2.1 s.y.2.2 = key z.2.1 z.2.2 :=
      (u.secretAt s.y).symm.trans ((congrArg PoolReadout.secret s.same).trans (u.secretAt z))
    have menus : MenuMatch p l {r with upperRelease := l.upperRelease} :=
      ⟨m.point,m.profile,m.cap,m.active,m.picked,m.upper⟩
    exact markedHit (q := q) (es := es) old newRow
      (lastKeeps B i s.y.2.1 s.y.2.2) (lastKeeps B j z.2.1 z.2.2)
      (fun c => hb (Bank.included (show (deepQuery c).1 = 0 from rfl)))
      messages md hid up md' hid' up' keys away menus

def MarkedLaunch : Prop :=
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  let base := fun z => (u.index z).1
  let calc := compute (C := PoolReadout.Basis a E) (D := D) PoolReadout.secret
  ∀ (z : carrier rs Q sites × Half × Half) (useZ : B.usable z.1) (i : GridMarks base (lastTableAt B) hb calc tr z)
    (w : VisitWitness (tr z) D (PoolReadout.Basis a E) i.val),
    AtSource base (lastTableAt B) calc tr z w → ∀ s : SourceRow B base tr z w,
    let G := s.g.G
    let F₀ := B.gate ⟨z.1,useZ⟩ z.2.1 z.2.2
    ∀ t < w.stop,
      ((tr z).Agree t → (tr z).Active t → IsSign (tr z).p (tr z).tree (tr z).x t →
        (tr z).Agree (t+1)) ∧
      (∀ addr es, Ask w.old.p w.old.tree w.old.x t addr es →
        ∀ r, G.U.chain r → G.U.uavail es r = F₀.U.uavail es r)

def markedGrid (agreement : DirectAgreement d hb Q sites back inside u)
    (messages : ∀ r m, msg r m ∈ D)
    (launch : MarkedLaunch d hb Q sites back inside u) :
    ReadoutGrid (directRows d hb) Q sites back inside hb u := by
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  let base := fun z => (u.index z).1
  let keep := retained rs Q sites back
  unfold ReadoutGrid
  rw [funext u.destinationAt]
  have draw : ∀ (y : carrier rs Q sites × Half × Half) (v : B.usable y.1),
      OnDraw (tr y) B ⟨y.1,v⟩ y.2.1 y.2.2 :=
    fun y v => grid rs Q sites back ⟨y.1,v⟩ y.2.1 y.2.2 inside hb
      (directScan d hb Q sites back _ _ _)
  let pick := sourceRow B base (lastTableAt B) PoolReadout.secret tr
    (trace (compiled rs Q) sites (Q-6) back tr (fun _ => rfl))
    (trialOff a Q B inside (drawKey B) keep) (fun _ => rfl) u.secretAt draw
    (fun c => hb (Bank.included (show (deepQuery c).1 = 0 from rfl))) messages
  refine ⟨fun _ => rfl,actualCommon a Q B inside keep base hb (compute PoolReadout.secret) ?_,
    ?_,fun z p w src => (pick z p w src).g,draw,packetPlace,?_⟩
  · intro x y e
    exact ⟨(u.secretAt x).symm.trans ((congrArg PoolReadout.secret e).trans (u.secretAt y)),
      u.commonCoins x y e⟩
  · intro x j p clear _
    exact installedPay (tr x) rfl rfl clear p _ j
  · intro x v h src
    let old := fun i => pick x _ (h i) (src i)
    have pair := fun i => markedTransfer d hb Q sites back inside u agreement
      x v _ messages (h i) (old i)
    have prior := fun i => launch x v i (h i) (src i) (old i)
    refine markedFacts (draw x v) Subtype.val h (fun i => (old i).g)
      Subtype.val_injective ?_ (fun i => (pair i).1)
      (fun i t lt => (prior i t lt).1) ?_
    · intro i
      rw [(old i).old]
      rfl
    · intro i t lt q es ask test
      exact (pair i).2 q es ((prior i t lt).2 q es ask) test

theorem markedAtDraw [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D)
    (agreement : DirectAgreement d hb Q sites back inside u)
    (links : ReadoutRanks (directRows d hb) Q sites back inside hb u
      (directCache d hb Q sites back inside u agreement))
    (launch : MarkedLaunch d hb Q sites back inside u) :
    AtDraw (directRows d hb) Q sites back inside :=
  atReadout (directRows d hb) Q sites back inside hb u rep
    (directCache d hb Q sites back inside u agreement) links
    (markedGrid d hb Q sites back inside u agreement messages launch)

#print axioms markedAtDraw
#print axioms markedGrid
#print axioms markedTransfer
#print axioms markedOrigin
#print axioms markedMenu
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
