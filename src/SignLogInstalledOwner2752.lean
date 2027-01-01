import SignLogOwnerNumber2752
import SignLogInstalledRows2752
import SignLogOwnerFirstPass2752

/-! See SignLogOwnerPorts2752.md. -/
noncomputable section
namespace Alias29.U2752.InstalledRows
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.Images.FieldTree (Node)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open SignerLog (sub)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (S visit)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.KeyTreeSep (KeyWord footprint_of_qall qall_root_layer)
open Uniform2752.SignRows (idx Stages)
open Uniform2752.CountScreen (newCT)
open Uniform2752.CapRowBounds (Ncap CappedFirstPass)
open LogRows (Header digit upperDigits drawSplit header payload CapPriced)
open LogRows.Orders (Root CapEvents)
open DirectRows (strictHit matchOffer)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] footprint seed message

open LogRows.Orders
open LogRows.Orders.OwnerModel (Inputs number Atom)
open LogCap.OwnerPass (Ordered pad slots)
open SignerLog (image)
open SignerLog.Scan.TargetStages (permitted ownerStart launch owner segment)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Uniform2752.Asked (projected restrict_eval)
open Uniform2752.Digest (Place)

def mask (p : Place) (g : Hash) : Hash := projected (permitted (.leaf p)) g

def response (p : Place) (g : Hash) (j : Index) : Ans :=
  g (packet 0 (digit p 0) (upperDigits p 0) (payload j))

def ReadyOrder (f : Hash) (c : Fin (newCT 0)) (read : Index → Ans)
    (xs : List Index) (start : MachineState) : Prop :=
  ∃ l I s n b, Ordered f l c read I ∧ I s b xs ∧ Prefix image f ownerStop start s n ∧
    pad s = 0 ∧ xs.length ≤ slots s ∧ n+b+12265*xs.length+84845 ≤ CYCLE_LIMIT

def OwnerAt {D : Finset Query} {p : Place}
    (hdr : Header D 0 p (digit p 0) (upperDigits p 0))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (sk : SecretKey) (m : Message) (sa : Salt) (a : BitVec 256) (u : D → Ans) : Prop :=
  ∃ (w : ℕ) (hw : w = 16 ∨ w = 32 ∨ w = 64) (load : Inputs) (c : Fin (newCT 0)),
    let tree := OwnerModel.model w ((number hw load).trans (Atom.cell hdr one))
    ∀ v : LogRows.R D 0 p → Ans,
      let z := ((drawSplit hdr.draw).equiv v).1
      let g := raw (i := 0) (p := p) u v
      let f := mask p g
      (tree.rootOf z).Good 0 → ¬ tree.ovfOf z →
      ReadyOrder f c (response p f) ((tree.rootOf z).order 0)
        (ownerStart (evalWithAnswerFn g (launch sk m)) sa a p
          ((S sk m sa a).r1 (extend D ∅ u) p).2.2)

variable {D : Finset Query} {p : Place} {sk : SecretKey} {m : Message}
    {sa : Salt} {a : BitVec 256} {u : D → Ans}
    {hdr : Header D 0 p (digit p 0) (upperDigits p 0)}
    {one : ∀ q : Query, q.1 = 0 → q ∈ D}

theorem response_mask (h : Header D 0 p (digit p 0) (upperDigits p 0)) (g : Hash) :
    response p (mask p g) = response p g := by
  funext j
  unfold response mask projected
  apply if_pos
  constructor
  · intro e
    have eq := congrArg BitVec.toNat e
    unfold packet at eq
    rw [query_word 1 (by decide) _ (by decide),OfferClass.word0_toNat (by decide) h.leaf] at eq
    change _ = 3 at eq
    omega
  · intro b found
    exact Option.some.inj (found.symm.trans (h.member (payload j)).2.1)

theorem cell_read (hdr : Header D 0 p (digit p 0) (upperDigits p 0))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D) (u : D → Ans) (v : LogRows.R D 0 p → Ans)
    (x : Atom) :
    mask p (raw (i := 0) (p := p) u v) (x.query p) =
      ((drawSplit hdr.draw).equiv v).1 (Atom.cell hdr one x) := by
  have ok : permitted (.leaf p) (x.query p) := by
    constructor
    · intro e
      exact (x.fields p).unframed (congrArg BitVec.toNat e)
    · intro b found
      exact Option.some.inj (found.symm.trans (x.row p))
  unfold mask projected
  rw [if_pos ok]
  let d := x.coord one p
  let y := (LogRows.place (LogRows.R D 0 p)).install u v
  exact (LogRows.extend_read y d.val).trans ((LogRows.place (LogRows.R D 0 p)).fresh u v d)

theorem prepared_loss {g ref : Hash} {c : Fin (newCT 0)} {xs : List Index}
    (ready : ReadyOrder (mask p g) c (response p (mask p g)) xs
      (ownerStart (evalWithAnswerFn g (launch sk m)) sa a p ((S sk m sa a).r1 ref p).2.2))
    (bad : LogRows.localFailure 0 p (S sk m sa a) g ref) :
    lost (strictHit c) (matchOffer c) (response p (mask p g)) xs 14 = true := by
  obtain ⟨l,I,s,n,b,order,init,pre,zero,size,room⟩ := ready
  change (evalWithAnswerFn g (segment sk m (.leaf p)
    (fun w => owner w sa a p ((S sk m sa a).r1 ref p).2.2))).2 = none at bad
  simp only [TargetStages.segment,evalWithAnswerFn_bind,restrict_eval] at bad
  exact order.loss (v := evalWithAnswerFn g (launch sk m)) (p := p) (r := sa) (a := a)
    (target := ((S sk m sa a).r1 ref p).2.2) init pre zero size room bad

theorem OwnerAt.works (machine : OwnerAt hdr one sk m sa a u) :
    Works hdr u (S sk m sa a) := by
  obtain ⟨w,hw,load,c,steps⟩ := machine
  let e := (number hw load).trans (Atom.cell hdr one)
  let tree := OwnerModel.model w e
  refine ⟨fun _ => c,tree.rootOf,tree.ovfOf,OwnerModel.model_events hw e,fun v good clear win bad => ?_⟩
  have miss := prepared_loss (steps v good clear) bad
  rw [response_mask hdr] at miss
  exact Bool.noConfusion (win.symm.trans miss)

#print axioms response_mask
#print axioms cell_read
#print axioms prepared_loss
#print axioms OwnerAt.works
end Alias29.U2752.InstalledRows
end
