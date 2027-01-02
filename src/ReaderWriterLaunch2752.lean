import ReaderWriterFloor2752
import SignIssueWire2752
import Uniform2754DrawPLaw

/-! Launch at one usable copy with both key coordinates fixed.
See R9aWriter2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
open ShrincsGolf OracleComp
open _root_.Alias29.Contest _root_.Alias29.U2752
open _root_.Alias29.U2754.Digest (Place)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2752.Reader.Program (queryList)
open Uniform2752.Machine.Retained (failed)
open ReaderService (pad)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
noncomputable section

abbrev size := SignerLog.sub.sizes
def programs := machinePrograms SignerLog.sub

structure Trial (K : Type) where
  sk : SecretKey
  h : Hash
  D : Finset Query
  c : Coins
  adv : Adversary size
  pk : PublicKey
  Q : ℕ
  p : Service size (K × Coord)
  x : K × Coord → Label
  E : ℕ → Prop
  P : Point
  kept : Place → Prop
  cover : ∀ m q, q ∈ queryList h (SignerLog.sub.honest sk m) → q ∈ D

namespace Trial
variable {K : Type} (w : Trial K)

def raw := compile programs (underCap w.adv (w.Q-2)) w.c w.pk
def tree := pad starQuery 3115008 w.raw
def N := w.Q-6

def Keep : Prop :=
  ¬ failed SignerLog.sub w.D w.sk (fun q => w.h q.val) ∧
  let r := execute w.h w.c (count (after programs w.sk w.adv) 0) 0
  r.1 = true ∧ r.2 ≤ w.Q

def X := ind w.Keep

theorem x1 : w.X ≤ 1 := by unfold X ind; split <;> norm_num

theorem hX : w.X ≤ ind w.Keep := le_rfl

def Clear : Prop :=
  w.Keep ∧ ¬ IGen w.sk w.p w.tree w.x w.N ∧ ¬ ∃ j < w.N, w.E j

def Agree (i : ℕ) : Prop :=
  real programs w.sk w.h w.p w.tree i = Run w.p w.tree w.x i

def Fits (i : ℕ) : Prop :=
  w.Clear ∧ (w.Agree i → IsSign w.p w.tree w.x i →
    3115008 ≤ i ∧ ∀ b < 3115008, Star w.p w.tree w.x (i-3115008+b))

def place (m : Message) (z : Signature size) : Place :=
  (Short2755.Primary.RootGame.Alias29.Draw2754P.read w.P
    (w.h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt z))).toFin).1

def Active (i : ℕ) : Prop :=
  ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
    ∃ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧ w.kept (w.place m z)

def AtPlace (i : ℕ) (a : Place) : Prop :=
  ∃ m k es rel z, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) ∧
    evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧ w.place m z = a

def First (i : ℕ) (a : Place) : Prop :=
  i < w.N ∧ (∀ j ≤ i, w.Agree j) ∧ IsSign w.p w.tree w.x i ∧
    3115008 ≤ i ∧ (∀ b < 3115008, Star w.p w.tree w.x (i-3115008+b)) ∧
    (∀ j < i, IsSign w.p w.tree w.x j → w.Active j) ∧ ¬ w.Active i ∧ w.AtPlace i a

def I : Prop := ∃ a, w.Clear ∧ ∃ i, w.First i a

theorem fits (keep : w.Keep) (gen : ¬ IGen w.sk w.p w.tree w.x w.N)
    (off : ¬ ∃ j < w.N, w.E j) : ∀ i < w.N, IsSign w.p w.tree w.x i → w.Fits i := by
  intro i _ sign
  exact ⟨⟨keep,gen,off⟩,fun _ _ => pad_room w.p w.raw w.x 3115008 i sign⟩

theorem hIL (launch : ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits) :
    w.I := by
  obtain ⟨i,hi,agree,sign,inactive,early,_,clear,room⟩ := launch
  obtain ⟨lo,stars⟩ := room agree sign
  have past := prefix_agree programs w.sk w.h w.p w.tree w.x agree
  obtain ⟨m,k,es,rel,command⟩ := sign
  obtain ⟨_,z,_,out,_⟩ := honest_outputs SignerLog.sub w.D w.sk w.h w.cover clear.1.1 m
  exact ⟨w.place m z,clear,i,hi,past,⟨m,k,es,rel,command⟩,lo,stars,early,inactive,
    m,k,es,rel,z,command,out,rfl⟩

theorem unique {i j : ℕ} {a b : Place} (u : w.First i a) (v : w.First j b) :
    i = j ∧ a = b := by
  obtain ⟨_,_,si,_,_,pi,ni,ai⟩ := u
  obtain ⟨_,_,sj,_,_,pj,nj,aj⟩ := v
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (ni (pj i lt si)).elim
  · subst j
    obtain ⟨m,k,es,rel,z,e,o,rfl⟩ := ai
    obtain ⟨m',k',es',rel',z',e',o',rfl⟩ := aj
    have same : Raw.sign m k = Raw.sign m' k' :=
      congrArg (fun r : RunState size (K × Coord) => r.1.1) (e.symm.trans e')
    injection same with msgs _
    subst m'
    exact ⟨rfl,congrArg (w.place m) (Option.some.inj (o.symm.trans o'))⟩
  · exact (nj (pi j gt sj)).elim

theorem terminal (boot : SignFloor.BootGoal) (keep : w.Keep)
    (kg : evalWithAnswerFn w.h (programs .keygen w.sk) = some w.pk)
    (floor : 380724 ≤ calls w.h (programs .keygen w.sk)) :
    (real programs w.sk w.h w.p w.tree w.N).1 =
      (.done true,(expand w.h 3115008 (Raw.eval w.h programs w.sk w.raw).2.2).reverse) := by
  have low := capped_floor boot w.D w.sk w.h w.cover keep.1
  obtain ⟨won,path,room⟩ := counted programs w.sk w.h w.c w.adv w.pk w.Q kg floor low keep.2
  have enough : (Raw.eval w.h programs w.sk w.tree).2.2.length ≤ w.N :=
    (Nat.le_add_right _ _).trans room
  rw [real,walk_done programs w.sk w.h w.p _ [] (fun _ => false) w.N enough,List.append_nil]
  exact Prod.ext (congrArg (fun b => Raw.done (sz := size) b) won) (congrArg List.reverse path)

#print axioms x1
#print axioms hX
#print axioms fits
#print axioms hIL
#print axioms unique
#print axioms terminal
end Trial
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
