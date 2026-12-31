import SignLogCapReframe2752

/-! See docs/reduction/SignLogCapBucketRun2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open SignerLog (image)
open SignerLog.Scan.Offers (Arrives)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (pad slots)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

inductive Reach (z : Site) (r : MachineState → MachineState → Prop) (b : Bool)
    (y : RowLabel) (d : Word) (start : MachineState) (ps : List Word) (xs : List RowLabel) :
    MachineState → List Word → List RowLabel → Prop where
  | initial : Reach z r b y d start ps xs start ps xs
  | next {w u v t qs x ys} (prev : Reach z r b y d start ps xs w qs (x::ys))
      (scan : AtScan z w b y qs d (x::ys)) (go : Routed z w u b y x qs d ys)
      (resume : r u v) (get : Reload v t) (pc : t.pc = z.callPC) :
      Reach z r b y d start ps xs t qs.tail ys

variable {h : Hash} {p : Place} {b : Bool} {y : RowLabel} {d : Word}
    {start : MachineState} {ps : List Word} {xs : List RowLabel}

section Lower
variable {l : Layer} {c : Fin (newCT (parent l).idx)}

def LowerBlock (h : Hash) (l : Layer) (p : Place) (c : Fin (newCT (parent l).idx))
    (b : Bool) (y : RowLabel) (d : Word) (start : MachineState) (ps : List Word)
    (xs : List RowLabel) (s : MachineState) (ys : List RowLabel) : Prop :=
  ∃ w qs, Arrives h l s w ∧ Reach (.lower l) (Again h l) b y d start ps xs w qs ys ∧
    AtScan (.lower l) w b y qs d ys ∧ LowerFrame l p c w qs

theorem lower_block :
    LowerSeek h l p c b y (LowerBlock h l p c b y d start ps xs) := by
  intro s x ys init
  obtain ⟨w,qs,path,seen,a,f⟩ := init
  refine ⟨w,qs,d,path,f,a.loaded,?_⟩
  intro u go v resume _ _ _ _ _ _
  obtain ⟨zone,live⟩ := a.lower f go resume
  obtain ⟨t,pre,get,scan⟩ := live.scan zone h
  exact ⟨t,qs.tail,⟨19,pre⟩,seen.next a go resume get scan.loaded.pc,scan,
    a.lower_frame f go resume get⟩

theorem lower_start {s : MachineState} (path : Arrives h l s start)
    (a : AtScan (.lower l) start b y ps d xs) (f : LowerFrame l p c start ps) :
    LowerBlock h l p c b y d start ps xs s xs :=
  ⟨start,ps,path,.initial,a,f⟩

end Lower

section Owner
variable {l : Tree} {c : Fin (newCT 0)} {reserve : ℕ} {J : MachineState → Prop}

def resumed (h : Hash) (l : Tree) (u v : MachineState) :=
  Done l u v (h (query u)) ∧ Resume l u v

def OwnerBlock (h : Hash) (l : Tree) (p : Place) (c : Fin (newCT 0))
    (b : Bool) (y : RowLabel) (d : Word) (start : MachineState) (ps : List Word)
    (xs : List RowLabel) (reserve : ℕ) (s : MachineState × ℕ) (ys : List RowLabel) : Prop :=
  ∃ w qs n, Prefix image h ownerStop s.1 w n ∧ n + 38*ys.length + reserve ≤ s.2 ∧
    pad w = pad s.1 ∧ slots w = slots s.1 ∧
    Reach (.owner l) (resumed h l) b y d start ps xs w qs ys ∧
    AtScan (.owner l) w b y qs d ys ∧ OwnerFrame l p c w qs ∧ w.getReg .x20 = source w

def Selects (h : Hash) (l : Tree) (p : Place) (c : Fin (newCT 0))
    (b : Bool) (y : RowLabel) (d : Word) (start : MachineState) (ps : List Word)
    (xs : List RowLabel) (J : MachineState → Prop) : Prop :=
  ∀ w qs x ys, Reach (.owner l) (resumed h l) b y d start ps xs w qs (x::ys) →
    AtScan (.owner l) w b y qs d (x::ys) → OwnerFrame l p c w qs →
    ∀ u, Routed (.owner l) w u b y x qs d ys → OwnerKept l p c w u → J u

theorem owner_block (select : Selects h l p c b y d start ps xs J) :
    OwnerSeek h l p c J b y (OwnerBlock h l p c b y d start ps xs reserve) := by
  intro s x ys init
  obtain ⟨w,qs,n,path,budget,refusals,credit,seen,a,f,ptr⟩ := init
  rw [List.length_cons] at budget
  refine ⟨w,qs,d,n,19+38*ys.length+reserve,path,by omega,refusals,credit,f,a.loaded,?_⟩
  intro u go kept
  refine ⟨select w qs x ys seen a f u go kept,?_⟩
  intro v done resume _ _ _ _ _ _
  obtain ⟨zone,live⟩ := a.owner f go done resume
  obtain ⟨t,pre,get,scan⟩ := live.scan zone h
  have addr : t.getReg .x20 = source v := get.current
  refine ⟨t,qs.tail,19,pre,le_rfl,?_,?_,seen.next a go ⟨done,resume⟩ get scan.loaded.pc,
    scan,a.owner_frame f ptr go done resume get,addr.trans get.same.address.symm⟩
  · change pad t = pad v
    unfold pad MachineState.getMem
    rw [get.mem]
  · change slots t = slots v
    unfold slots Signer.Scan.Stores.OwnerOffer.count MachineState.getWord32 MachineState.getMem
    rw [get.mem]

theorem owner_start {s : MachineState × ℕ} {n : ℕ}
    (path : Prefix image h ownerStop s.1 start n) (budget : n+38*xs.length+reserve ≤ s.2)
    (refusals : pad start = pad s.1) (credit : slots start = slots s.1)
    (a : AtScan (.owner l) start b y ps d xs) (f : OwnerFrame l p c start ps)
    (ptr : start.getReg .x20 = source start) :
    OwnerBlock h l p c b y d start ps xs reserve s xs :=
  ⟨start,ps,n,path,budget,refusals,credit,.initial,a,f,ptr⟩

end Owner
end Alias29.U2752.LogHeads.Bucket.Site
