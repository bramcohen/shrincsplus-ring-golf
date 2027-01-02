import SignOwnerHead
import SignPathTriples

/-! Reconstruct the dependent path tail from the five sibling strips.
Only the four earlier walk outputs are needed at owner return. -/
namespace Alias29.U2752.Signer.Scan.OwnerCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Place)
open Lower (Layer Pairs)
open HT3 (value word)
open PathWire (owner ownerStart row start count Keeps topCount Walk ZeroPads
  topNode lowerNode ownerNode slot)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

abbrev key := PathWire.profile

/-- The path data available before the owner traversal begins. -/
structure Earlier (p : Place) (s : MachineState) where
  topIn : MachineState
  topOut : MachineState
  lowerIn : Layer → MachineState
  lowerOut : Layer → MachineState
  pairs : Layer → Pairs
  topTable : PathData.Table topIn
  lowerTable : ∀ l, PathData.Table (lowerIn l)
  topRun : HT3.Output p.2.2.2.val topIn topOut
  lowerRun : ∀ l, Lower.Output l (row p l) (start (key p) l) (pairs l) (lowerIn l) (lowerOut l)
  gap3 : Keeps (topCount (key p)) topOut (lowerIn .ht2)
  gap2 : Keeps (start (key p) .ht1) (lowerOut .ht2) (lowerIn .ht1)
  gap1 : Keeps (start (key p) .ht0) (lowerOut .ht1) (lowerIn .ht0)
  gap0 : Keeps (ownerStart (key p)) (lowerOut .ht0) s

variable {p : Place} {s t : MachineState} {ps : Pairs} {r : Nat}

def Earlier.complete (h : Earlier p s)
    (out : OwnerPath.Output (owner (key p)) r (ownerStart (key p)) ps s t) : Walk p t :=
  ⟨h.topIn,h.topOut,h.lowerIn,h.lowerOut,h.pairs,s,ps,r,h.topTable,h.lowerTable,h.topRun,
    h.lowerRun,out,h.gap3,h.gap2,h.gap1,h.gap0⟩

def Earlier.Source (h : Earlier p s) (r : Nat) (ps : Pairs) (i : Fin 36) (x : Word × Word) : Prop :=
  (∃ q, q < topCount (key p) ∧ slot q = i ∧ x = topNode p h.topIn q) ∨
  (∃ l q, q < count (key p) l ∧ slot (start (key p) l + q) = i ∧
    x = lowerNode p l (h.pairs l) (h.lowerIn l) q) ∨
  (∃ q, q ≤ OwnerPath.top (owner (key p)) ∧ slot (ownerStart (key p) + q) = i ∧
    x = ownerNode (key p) r ps s q)

theorem pads (out : OwnerPath.Output (owner (key p)) r (ownerStart (key p)) ps s t)
    (z : ZeroPads s) : ZeroPads t := by
  intro i
  have room : ownerStart (key p) + OwnerPath.height (owner (key p)) ≤ 38 := by
    rw [PathWire.total]
    decide
  exact (pad (i := 144+i.val) out room (by omega)).trans (z i)

/-- Derive the dependent path from the actual sibling quotients.
There is no assumption about the final owner output or the path values. -/
theorem walk (entry : Returned (owner (key p)) r (ownerStart (key p)) ps s)
    (h : Earlier p s)
    (bound : ∀ i x, h.Source r ps i x → value x.1 x.2 < 131 * 2^120)
    (z : ZeroPads s) (ready : Reveal.Opening.Ready (tip r ps s))
    (prof : s.getMem 0x1900 = word (key p).val) {head : Head} (common : head.agrees r ps s) :
    ∃ path : Path (key p), ∃ t c,
      (∀ i, ∃ x, ∃ a : h.Source r ps i x,
        path i = Wire.pathField (key p) i (value x.1 x.2) (bound i x a)) ∧
      c ≤ 676*OwnerPath.height (owner (key p))+80889 ∧
      readBuffer t 80 2752 = Wire.pack (head.attach path) ∧
      Wire.unpack (key p) (readBuffer t 80 2752) = some (head.attach path) ∧
      ∀ (hash : Hash) (fuel : Nat),
        evalWithAnswerFn hash (Riscv.execute image
          (fuel+(676*OwnerPath.height (owner (key p))+80889)) s) = ⟨.success,t,c,0⟩ := by
  obtain ⟨u,_,_,_,_,_,out⟩ := entry.opening
  obtain ⟨path,spec⟩ := (h.complete out).triples bound (pads out z)
  have tail (i : Fin 36) : (pathField (owner (key p)) r ps s (144+i.val)).toNat =
      (path i).val := by
    rw [← afterPath out (PathWire.total _) (by omega)]
    exact (spec i).1
  have typed := Head.join common tail
  obtain ⟨t,c,le,data,decode,stop⟩ := profile entry ready prof typed
  exact ⟨path,t,c,fun i => (spec i).2,le,data,decode,stop⟩

end Alias29.U2752.Signer.Scan.OwnerCodec
