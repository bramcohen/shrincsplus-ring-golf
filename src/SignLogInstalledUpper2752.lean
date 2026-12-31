import SignLogUpperNumber2752
import SignLogInstalledOwner2752
import SignLogCapMachine2752

/-! A5r for HT from the actual prepared order. See SignLogUpperPorts2752.md. -/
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
open LogRows.Orders.UpperModel (Inputs Atom number)
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages (rowIndex rowHash rowTarget basePlace start launch permitted
  packet_projected fits_credit lower_miss)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (projected)

def replies (i : Fin 4) (p : Place) (f : Hash) (j : Index) : Ans :=
  f (packet i.val (digit p i) (upperDigits p i) (payload j))

def HTReady (i : Fin 4) (p : Place) (sk : SecretKey) (m : Message) (sa : Salt)
    (a : BitVec 256) (g ref : Hash) (c : Fin (newCT i.val)) (xs : List Index) : Prop :=
  ∃ (l : Layer) (e : i = rowIndex l),
    Offers.Prepared (rowHash p l g) (basePlace p l) l
      (Fin.cast (congrArg (fun j : Fin 4 => newCT j.val) e) c)
      (replies i p (rowHash p l g)) xs
      (start (evalWithAnswerFn g (launch sk m)) (basePlace p l) (rowTarget sk m sa a ref p l) l)

variable {D : Finset Query} {p : Place} {sk : SecretKey} {m : Message}
    {sa : Salt} {a : BitVec 256} {u : D → Ans}
    {one : ∀ q : Query, q.1 = 0 → q ∈ D}

theorem HTReady.loss {i : Fin 4} (hdr : Header D i p (digit p i) (upperDigits p i))
    {g ref : Hash} {c : Fin (newCT i.val)} {r : Root}
    (ready : HTReady i p sk m sa a g ref c (r.order i))
    (bad : LogRows.localFailure i p (S sk m sa a) g ref) :
    lost (strictHit c) (matchOffer c) (replies i p g) (r.order i) 14 = true := by
  obtain ⟨l, e, prep⟩ := ready
  subst i
  have eq : replies (rowIndex l) p g = replies (rowIndex l) p (rowHash p l g) :=
    funext fun j => (packet_projected hdr g (payload j)).symm
  rw [eq]
  exact prep.failure (fits_credit r l) (lower_miss l bad)

variable {k : Fin 3}
    {hdr : Header D (UpperModel.index k) p (digit p (UpperModel.index k))
      (upperDigits p (UpperModel.index k))}

def UpperAt (hdr : Header D (UpperModel.index k) p (digit p (UpperModel.index k))
      (upperDigits p (UpperModel.index k)))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (sk : SecretKey) (m : Message) (sa : Salt) (a : BitVec 256) (u : D → Ans) : Prop :=
  let i := UpperModel.index k
  ∃ (load : Inputs) (carry : ((drawSplit hdr.draw).N → Ans) → Fin (newCT i.val)),
    let tree := UpperModel.model k ((number k).trans (Atom.cell hdr one load))
    ∀ v : LogRows.R D i.val p → Ans,
      let z := ((drawSplit hdr.draw).equiv v).1
      let g := raw (i := i) (p := p) u v
      (tree.rootOf z).Good i → ¬ tree.ovfOf z →
      HTReady i p sk m sa a g (extend D ∅ u) (carry z) ((tree.rootOf z).order i)

theorem UpperAt.works (machine : UpperAt hdr one sk m sa a u) :
    Works hdr u (S sk m sa a) := by
  obtain ⟨load,carry,steps⟩ := machine
  let e := (number k).trans (Atom.cell hdr one load)
  let tree := UpperModel.model k e
  refine ⟨carry,tree.rootOf,tree.ovfOf,UpperModel.model_events k e,fun v good clear win bad => ?_⟩
  have miss := HTReady.loss hdr (steps v good clear) bad
  exact Bool.noConfusion (win.symm.trans miss)

theorem upper_read (hdr : Header D (UpperModel.index k) p (digit p (UpperModel.index k))
      (upperDigits p (UpperModel.index k)))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D) (load : Inputs) (u : D → Ans)
    (v : LogRows.R D (UpperModel.index k).val p → Ans) (x : Atom) :
    projected (permitted (LogRows.addr (UpperModel.index k).val p))
      (raw (i := UpperModel.index k) (p := p) u v) (x.query load k p) =
      ((drawSplit hdr.draw).equiv v).1 (Atom.cell hdr one load x) := by
  have ok : permitted (LogRows.addr (UpperModel.index k).val p) (x.query load k p) := by
    constructor
    · intro e
      have eq : TargetStages.Packets.w0 (x.query load k p) = 3 := congrArg BitVec.toNat e
      rw [(x.words load k p).1] at eq
      have := (x.fields load k).2.1
      omega
    · intro b found
      exact Option.some.inj (found.symm.trans (x.row load k p))
  unfold projected
  rw [if_pos ok]
  let d := x.coord one load k p
  let y := (LogRows.place (LogRows.R D (UpperModel.index k).val p)).install u v
  exact (LogRows.extend_read y d.val).trans ((LogRows.place (LogRows.R D (UpperModel.index k).val p)).fresh u v d)

#print axioms HTReady.loss
#print axioms UpperAt.works
#print axioms upper_read
end Alias29.U2752.InstalledRows
end
