import Uniform2752NonceSourceRow
import Uniform2752NonceReadInstalled

/-! From single-copy field identities to the actual marked family. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
variable {V Ω C : Type} {D : Finset Query} {N : ℕ}
    (B : Draw Ω Empty V N D)
    (baseOf : Ω × Half × Half → C) (table : Ω × Half × Half → Tab D)
    (secret : C → SecretKey) (tr : Ω × Half × Half → Trial Empty)

structure Recipe (C V : Type) where
  loc : Query → P
  active : C → P → Hash → P → Prop
  view : C → P → Hash → GateView Empty V

structure Recorded (r : Recipe C V) : Prop where
  active : ∀ z : Ω × Half × Half, B.usable z.1 → ∀ p q, q ≠ p →
    ((tr z).kept q ↔ r.active (baseOf z) p (snapshot p D (tr z).h) q)
  fromRow : ∀ (z : Ω × Half × Half) (u : B.usable z.1) p, SameFields r.loc p
    (viewOf (B.gate ⟨z.1,u⟩ z.2.1 z.2.2)) (r.view (baseOf z) p (snapshot p D (tr z).h))
  toRow : ∀ (z : Ω × Half × Half) (u : B.usable z.1) p, SameFields r.loc p
    (r.view (baseOf z) p (snapshot p D (tr z).h)) (viewOf (B.gate ⟨z.1,u⟩ z.2.1 z.2.2))

def replayRow (r : Recipe C V) (book : Recorded B baseOf tr r)
    (point : ∀ z, (tr z).P = point2752)
    (z : Ω × Half × Half) (u : B.usable z.1)
    {p : P} {a : VisitWitness (tr z) D C p} (s : SourceRow B baseOf tr z a) :
    ReplayFields r.loc a s.g (B.gate ⟨z.1,u⟩ z.2.1 z.2.2) where
  point := by rw [s.old,point,point]
  active := r.active (baseOf z) p
  earlier := by
    intro q ne
    rw [s.old,← s.same]
    exact (book.active s.y s.useRow p q ne).mp
  later := fun q ne => (book.active z u p q ne).mpr
  view := r.view (baseOf z) p
  source := by
    rw [s.actual,s.old,← s.same]
    exact book.toRow s.y s.useRow p
  target := book.fromRow z u p

def assembleGrid (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (trace : Traced B tr)
    (off : ∀ y : Ω × Half × Half, ¬ B.usable y.1 → ∀ u, (tr y).E u)
    (hash : ∀ y, (tr y).h = extend D ∅ (table y))
    (keyAt : ∀ y, secret (baseOf y) = (tr y).sk)
    (common : ∀ p y z, keptProjection baseOf table hb (compute secret) p y =
      keptProjection baseOf table hb (compute secret) p z →
      (tr y).sk = (tr z).sk ∧ (tr y).tree = (tr z).tree ∧ (tr y).N = (tr z).N)
    (point : ∀ z, (tr z).P = point2752)
    (grid : ∀ (y : Ω × Half × Half) (u : B.usable y.1),
      OnDraw (tr y) B ⟨y.1,u⟩ y.2.1 y.2.2)
    (deep : ∀ c, deepQuery c ∈ D) (messages : ∀ r m, msg r m ∈ D)
    (r : Recipe C V) (book : Recorded B baseOf tr r)
    (write : ∀ z : Ω × Half × Half, B.usable z.1 → ∀ t < (tr z).N, (tr z).Agree t → (tr z).Active t →
      IsSign (tr z).p (tr z).tree (tr z).x t → (tr z).Agree (t+1)) :
    RunGrid B baseOf table hb (compute secret) tr := by
  let pick := sourceRow B baseOf table secret tr trace off hash keyAt grid deep messages
  refine ⟨hash,common,?_,fun z p a src => (pick z p a src).g,grid,r.loc,?_⟩
  · intro y j p clear _
    exact installedPay (tr y) (by rw [point]; rfl) (by rw [point]; rfl) clear p _ j
  · intro z u h src
    let rows := fun p => pick z _ (h p) (src p)
    exact localFacts (grid z u) Subtype.val h (fun p => (rows p).g)
      Subtype.val_injective (write z u) (fun p => (src p).1)
      (fun p => replayRow B baseOf tr r book point z u (rows p))

#print axioms replayRow
#print axioms assembleGrid
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
