import ReaderOwnerLayer2752
import SignLogCapChildPhysicalRows2752

/-! Physical evaluation equations. See ReaderOwnerLayer2752.md. -/
-- SignLogOwnerActiveLabels2752.md
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipValue joinValue joinHeader)
open Alias29.U2752.Signer.Scan.Stores.Menu (High)
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy (sameTag)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (childLayout rowTag selectByte)
open Alias29.Shortage (Ans)
open Alias29.U2752 (legacy2752)
open Uniform2752.Digest (Place)
open Uniform2754.Calls (halves)
open Uniform2754.Calls.Wire (rootCount)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {Q : Type} {p : Place} {f : Hash} {s : MachineState} {L : Inputs}
    {e : Atom ↪ Q} {z : Q → Ans} {h : Height} {i d k j : ℕ}

structure Access (p : Place) (f : Hash) (s : MachineState) (L : Inputs)
    (e : Atom ↪ Q) (z : Q → Ans) (h : Height) : Prop where
  read : ReadsAtoms p f (z ∘ e)
  pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p
  loads : ∀ o : Fin 64, o.val < h.count → LoadAt s L o
  high : ∃ input : ShrincsGolf.Input legacy2752.sizes .sign,
    High (initialState legacy2752 .sign input) s

def threshold (h : Height) (i : ℕ) :=
  if i < 8 then 2319 else if i < 16 then 1183 else (childLayout h).cap i

def Access.data (a : Access p f s L e z h) (tips : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.TipUnique h f s) :
    Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.Data h f s where
  pos := by
    unfold Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.Position
    rw [a.pos]
    have := Alias29.U2752.SignerLog.Keys.pos_lt p
    omega
  tips := tips
  threshold := threshold h

theorem physicalJoin (A : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.Data h f s) (lo : 2 ≤ i) (hi : i < h.count) :
    (A.rows i).evalPhys f =
      joinResult (sameTag (rowTag h i)) (A.old i) ((childLayout h).cap i)
        (joinValue f (joinHeader h.value.toNat i.log2 i) (s.getMem 4320))
        ((A.rows (2*i)).evalPhys f) ((A.rows (2*i+1)).evalPhys f) := by
  rw [A.rows_eq lo (by omega),A.rows_eq (i := 2*i) (by omega) (by omega),
    A.rows_eq (i := 2*i+1) (by omega) (by omega)]
  rw [Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.Data.node.eq_def A i lo (by omega),dif_pos hi] <;> rfl

theorem physicalLeaf (A : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.Data h f s) (lo : h.count ≤ i) (hi : i < 2*h.count)
    {o : Fin 64} (owner : i-h.count = o.val) (xs : List Label) (nd : xs.Nodup)
    (eq : xs = List.ofFn (fun k : Fin (rootCount (ownerWidth h)) =>
      tipValue f s o.val (selectByte s k.val 0) (selectByte s k.val 1))) :
    (A.rows i).evalPhys f = some xs := by
  rw [A.atLeaf lo hi]
  let values := fun k : Fin ((childLayout h).cap i) =>
    Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.decodeLabel (f (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.tipEmbed A.tips lo hi k))
  have val : List.ofFn values = xs := by
    change List.ofFn (fun k : Fin ((childLayout h).cap i) =>
      tipValue f s (i-h.count) (selectByte s k.val 0) (selectByte s k.val 1)) = xs
    rw [tipCapacity h lo hi,owner,eq]
  change (if (List.ofFn values).Nodup then some (List.ofFn values) else none) = some xs
  rw [val,if_pos nd]

theorem Access.leaf (a : Access p f s L e z h) (tips : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.TipUnique h f s)
    {o : Fin 64} (lt : o.val < h.count) {xs : List Label}
    (ok : TipAtOk L (ownerWidth h) o e z xs) :
    ((a.data tips).rows (h.count+o.val)).evalPhys f = some xs := by
  obtain ⟨input,high⟩ := a.high
  have nd := ((tip (halves (ownerWidth h)) (rootCount (ownerWidth h))).build
    ((tipAt L o.val o.isLt).run.trans e)).tree.phys_spec z xs ok
  exact physicalLeaf (a.data tips) (by omega) (by omega) (o := o) (by omega)
    xs nd.1 (orderedTip a.read a.pos (a.loads o lt) high ok)

theorem heapLog (hj : j < 2^d) : (2^d+j).log2 = d := by
  rw [Nat.log2_eq_iff (by omega),Nat.pow_succ]
  omega

theorem Access.merge (a : Access p f s L e z h) (height : d+(k+1) = h.value.toNat)
    (hj : j < 2^d) (kk : k < 5) (lt : j < 32) :
    joinValue f (joinHeader h.value.toNat (2^d+j).log2 (2^d+j)) (s.getMem 4320) =
      fun u => labelDec (z (e (.merge ⟨k,kk⟩ ⟨j,lt⟩ u.1 u.2))) := by
  rw [heapLog hj]
  funext u
  exact mergeRead a.read a.pos u.1 u.2 (h := ⟨k,kk⟩) (j := ⟨j,lt⟩)
    (by dsimp; omega) (by dsimp; omega)

#print axioms Access.data
#print axioms physicalJoin
#print axioms physicalLeaf
#print axioms Access.leaf
#print axioms heapLog
#print axioms Access.merge
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
end
