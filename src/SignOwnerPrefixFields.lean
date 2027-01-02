import SignOwnerPrefixPaid

/-! Separate the 120 fixed head slots known before the right child
from the two opening marks, 21 winning chain marks and ring nonce. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Place)
open PathWire (ownerRow observed Linked MenuLinks ZeroPads)
open OwnerCodec (tip)
open OwnerFinish (capacity input)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {start root t s old d : MachineState} {h : Tree} {q : Hash} {p : Place}
  {l : HT3.Loop.Layout} {n b : Nat} {a : BitVec 256}

def Replaced (i : Nat) := i = 2 ∨ i = 3 ∨ (48 ≤ i ∧ i < 69) ∨ i = 138

def Fixed (p : Place) (start : MachineState) :=
  ∀ i, i < 144 → ¬Replaced i →
    (PackValue.triple start.mem i).toNat < capacity (PathWire.profile p) i

local notation "picked" => ownerRow a (PathWire.profile p)
local notation "pairs" => observed (PathWire.profile p) picked s

def Opened (p : Place) (a : BitVec 256) (q : Hash) (s : MachineState) :=
  let row := ownerRow a (PathWire.profile p)
  let ps := observed (PathWire.profile p) row s
  ∀ i, Replaced i → input row ps s (q (query s)) i < capacity (PathWire.profile p) i

theorem fixed_input (keep : Retains start s) (r : Nat) (ps : Lower.Pairs)
    (ans : BitVec 256) (i : Nat) (hi : i < 144) (unchanged : ¬Replaced i) :
    input r ps s ans i = (PackValue.triple start.mem i).toNat := by
  unfold Replaced at unchanged
  have other : ¬(48 ≤ i ∧ i < 69) := by omega
  rw [input,OwnerFinish.expected,dif_neg other,OwnerCodec.replacement,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg other,
    keep.triple _ (by omega)]
  rfl

theorem Fixed.ranges (oldBounds : Fixed p start) (keep : Retains start s)
    (opened : Opened p a q s) :
    OwnerFinish.Ranges (input picked pairs s (q (query s))) := by
  apply OwnerFinish.Ranges.of_layout (PathWire.profile p)
  intro i hi
  by_cases change : Replaced i
  · exact opened i change
  rw [fixed_input keep _ _ _ i hi change]
  exact oldBounds i hi change

/-- For a live caller the path table is already known. The two
selector bits, old padding and fixed slot bounds are supplied at the
earlier entry. The 24 replacement bounds use only the winning pair,
the completed child lists and the reply. -/
theorem Selected.packed {run : Passage h q l start root t n b} {left paid : Nat}
    (yes : Selected p run) (saved : Attached.Route.Saved VisitData.region old d p left paid start)
    (bits : ∀ row : Reveal.Opening.Row, row.bit start)
    (f : Attached.Route.Records p a old d start) (pad : ZeroPads old) (fixed : Fixed p start) :
    ∃ u k, b = k+1 ∧ Winner h q root u t k ∧
      let s := withPair root u
      let keep := run.children.saved.retains.trans (Retains.withPair root u)
      let records := keep.records f
      let ps := observed (PathWire.profile p) picked s
      Linked (PathWire.profile p) picked s → MenuLinks (tip picked ps s) →
      ∀ small : records.Bounded, ∀ opened : Opened p a q s,
        let sig := (fixed.ranges keep opened).head.attach (records.pathFields small)
        ∃ v cost, records.Tail q t sig v cost ∧
          ∃ steps cycles, ∀ fuel, evalWithAnswerFn q (Riscv.execute image
            (fuel+Attached.Route.Records.tailAllowance p+steps) start) =
              ⟨.success,v,cycles+cost,n+b⟩ := by
  obtain ⟨u,k,fee,_,_,win,_,data⟩ := yes
  have emit := (data ⟨saved.table,bits⟩ f).2
  refine ⟨u,k,fee,win,?_⟩
  intro s keep records ps links menu small opened
  exact emit links menu small pad (fixed.ranges keep opened)

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
