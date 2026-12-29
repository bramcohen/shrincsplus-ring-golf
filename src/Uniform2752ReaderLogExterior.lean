import Uniform2752ReaderLogAccounts
import Uniform2752ReaderExteriorFees

/-! Use only the prepared walks on usable exteriors. The grid charge
is the live payment at every secret pair and zero elsewhere. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Query Hash SecretKey)


namespace LogExterior
open InputBill (low mid)
variable {Ω V : Type} {q : ℕ} (Us : Ω → Prop)
    (p : {o // Us o} → FourLeaf V) (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (g : {o // Us o} → Game Answer) (u : {o // Us o} → ReaderAtom q)

def account := Account.exterior Us (fun o => (p o).account a (g o) (u o) True)

theorem active (o : {o // Us o}) :
    account Us p a g u o.val = (p o).account a (g o) (u o) True :=
  Account.exterior_on Us (fun w => (p w).account a (g w) (u w) True) o

theorem nn (o : Ω) : (account Us p a g u o).Nonnegative :=
  Account.exterior_nn Us (fun w => (p w).account a (g w) (u w) True)
    (fun w => (p w).nonnegative a (g w) (u w) True) o

theorem budget (o : Ω) :
    (account Us p a g u o).charge =
      if h : Us o then ((p ⟨o,h⟩).pay a (g ⟨o,h⟩) (u ⟨o,h⟩)).fee else 0 := by
  by_cases h : Us o
  · rw [dif_pos h, account, Account.exterior, dif_pos h, FourLeaf.budget, if_pos trivial]
  · rw [dif_neg h, account, Account.exterior, dif_neg h, Account.zero_fee]

theorem cover (o : {o // Us o}) (cq : (p o).data.ChainQueries)
    (clear : Gated.Clear (p o).data.gates) (rs : RecShape (p o).data.R)
    (us : UpShape (p o).data.U) :
    let x := account Us p a g u o.val
    ind (∃ i < q-4, (p o).prepared.input a (g o) (u o) i) ≤ x.D0 + x.M + x.A := by
  dsimp only
  rw [active]
  simpa only [true_and] using (p o).counted a (g o) (u o) True cq clear rs us

theorem seeds (o : {o // Us o}) (clear : Gated.Clear (p o).data.gates) :
    (account Us p a g u o.val).Jx =
      (J (Channel.states Desk.labels
        ((schema ((p o).prepared.layer (g o) (u o))).service (Panel.suffix (u o).2.2))
        ((p o).prepared.tree a q) (q-4)) : ℚ) := by
  rw [active]
  exact (p o).seeds a (g o) (u o) clear

def bids (o : {o // Us o}) := (p o).bid a (g o) (u o)
def hits (o : {o // Us o}) := (p o).prepared.input a (g o) (u o)

variable [Fintype Ω]

def Rates (γ : ℚ) : Prop :=
  let b := bids Us p a g u
  let e := hits Us p a g u
  Account.StepBound (fun _ => True) b e low Bid.lowFee ∧
  Account.StepBound (fun _ => True) b e mid (fun z => if mid z then γ else 0) ∧
  Account.StepBound (fun _ => True) b e InputBill.high Bid.highFee

theorem fees (R S : Type) [Fintype R] [Fintype S] (γ : ℚ)
    (bound : Rates Us p a g u γ) :
    Account.GridFees γ (fun o (_ : R) (_ : S) => account Us p a g u o) :=
  Account.exterior_fees Us (fun o => (p o).account a (g o) (u o) True) R S γ
    (bids Us p a g u) (hits Us p a g u)
    (fun o => (p o).prepared.routed.active.shortViews (machinePrograms SignerLog.sub) a (g o) (u o))
    (fun _ => rfl) bound.1 bound.2.1 bound.2.2

end LogExterior
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
