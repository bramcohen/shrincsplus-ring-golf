import SignOwnerScanReads

/-! Read the opening marks, nonce, chain bank and 120 fixed fields
before any failed callbacks. The query uses the actual root pair. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open PathWire (ownerRow observed Linked MenuLinks InMenu)
open OwnerCodec (tip replacement)
open OwnerFinish (winningMark expected)
open Reveal.Opening (Row half quarter)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {s u d old : MachineState} {p : Place} {a : BitVec 256} {k : Fin 4} {r : Nat}

private theorem Untouched.half_child (keep : Untouched s u) {x : Word} (e : Entry x)
    (b : Bool) : Row.half.child u x b = Row.half.child s x b := by
  unfold Row.child MachineState.getWord32
  rw [keep.high]
  obtain ⟨lo,hi,_⟩ := e
  rw [alignToDword_toNat,Row.addr,BitVec.toNat_add,BitVec.toNat_add]
  cases b <;> simp [Row.offset,signExtend12] <;> omega

private theorem Retains.read (keep : Retains s u) {x : Word} (e : InMenu x)
    (y : Word) (hy : y.toNat ≤ 52) : u.getWord32 (x+y) = s.getWord32 (x+y) := by
  unfold MachineState.getWord32
  rw [keep]
  obtain ⟨lo,hi,_⟩ := e
  rw [alignToDword_toNat,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem Retains.quarter_child (keep : Retains s u) {x : Word} (e : InMenu x)
    (b : Bool) : Row.quarter.child u x b = Row.quarter.child s x b := by
  rw [Row.child,Row.child,Row.addr,BitVec.add_assoc,keep.read e _ (by cases b <;> decide)]

private theorem Untouched.opening (keep : Untouched s u) (root : Entry (s.getReg .x17))
    (same : u.getReg .x17 = s.getReg .x17) (menu : MenuLinks s) :
    MenuLinks u ∧ OwnerFinish.Links s u := by
  have side (b : Row) : b.side u = b.side s := by rw [Row.side,Row.side,keep.retains.selector]
  have hs : half u = half s := by
    rw [half,half,Row.chosen,Row.chosen,side,same,keep.half_child root]
  have qs := keep.retains.quarter_child (x:=half s) (menu.halves _)
  refine ⟨⟨fun b => ?_,fun b => ?_⟩,⟨?_,?_,?_⟩⟩
  · rw [same,keep.half_child root]; exact menu.halves _
  · rw [hs,qs]; exact menu.quarters _
  · rw [Row.sibling,Row.sibling,same,side,keep.half_child root]
  · rw [Row.sibling,Row.sibling,hs,side,qs]
  · rw [quarter,quarter,hs,Row.chosen,Row.chosen,side,qs]

private theorem Retains.record (keep : Retains s u) {x : Word} (e : InMenu x) :
    Reveal.Opening.record u x = Reveal.Opening.record s x := by
  have read (y : Word) (hy : y.toNat ≤ 40) : u.getMem (x+y) = s.getMem (x+y) := by
    obtain ⟨lo,hi,_⟩ := e
    apply keep
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Reveal.Opening.record,Reveal.Opening.record,read 24 (by decide),read 32 (by decide),
    read 40 (by decide)]

private theorem Untouched.mark (keep : Untouched s u) (b : BitVec 256) (j : Fin 21) :
    Reveal.lowerValue u (winningMark b j) = Reveal.lowerValue s (winningMark b j) := by
  have read (y : Word) (hy : y.toNat ≤ 16) :
      u.getMem (winningMark b j+y) = s.getMem (winningMark b j+y) := by
    apply keep.high
    rw [winningMark,BitVec.toNat_add,Reveal.atN_nat (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have lo : u.getMem (winningMark b j) = s.getMem (winningMark b j) := by
    simpa only [show winningMark b j + 0 = winningMark b j from BitVec.add_zero _] using read 0 (by decide)
  rw [Reveal.lowerValue,Reveal.lowerValue,lo,read 8 (by decide),read 16 (by decide)]

private theorem Untouched.expected_eq (keep : Untouched s u)
    (menu : MenuLinks s) (same : OwnerFinish.Links s u) (b : BitVec 256) (i : Nat) :
    expected u b i = expected s b i := by
  rw [expected,expected]
  split
  · rw [keep.mark]
  · rename_i other
    have h : InMenu (Row.half.sibling s (s.getReg .x17)) := menu.halves _
    have q : InMenu (Row.quarter.sibling s (half s)) := menu.quarters _
    have z : InMenu (quarter s) := menu.quarters _
    rw [replacement,replacement,same.siblingH,same.siblingQ,same.selected,
      keep.retains.record h,keep.retains.record q,keep.retains.read z 48 (by decide),
      keep.retains 0x70d00 (by decide),keep.retains 0x70cf8 (by decide),if_neg other,if_neg other]

/-- Both menu links and the numeric values at all 144 head positions
are determined by scan-entry memory, the pair and the winning answer. -/
theorem Reads.head (h : Reads s u) (links : Linked k r s)
    (menu : MenuLinks (tip r (observed k r s) s)) (q : Hash) :
    MenuLinks (tip r (observed k r u) u) ∧
    ∀ i, i < 144 → OwnerFinish.input r (observed k r u) u (q (query u)) i =
      OwnerFinish.input r (observed k r s) s (q (query s)) i := by
  let ps := observed k r s
  have keep : Untouched (tip r ps s) (tip r ps u) := h.kept
  have root : Entry ((tip r ps s).getReg .x17) := (links.both h.pair (Nat.zero_le _)).1
  obtain ⟨fresh,same⟩ := keep.opening root rfl menu
  rw [h.observed_eq links,h.query_eq]
  refine ⟨fresh,fun i hi => ?_⟩
  rw [OwnerFinish.input,OwnerFinish.input,keep.expected_eq menu same,h.kept.retains.triple _ (by omega)]

local notation "picked" => ownerRow a (PathWire.profile p)

/-- All 180 numeric values use the memory at the start of the scan.
Only the two root pointers are supplied by the later search. -/
theorem Reads.fields (h : Reads s u) (f : Attached.Route.Records p a old d s)
    (links : Linked (PathWire.profile p) picked s)
    (menu : MenuLinks (tip picked (observed (PathWire.profile p) picked s) s)) (q : Hash) :
    (h.kept.retains.records f).emittedFields q = f.emittedFields q := by
  have head := (h.head links menu q).2
  rw [Attached.Route.Records.emittedFields,Attached.Route.Records.emittedFields,
    h.sibling_eq f links]
  exact congrArg (fun xs => xs ++ _) (congrArg List.ofFn (funext fun i : Fin 144 => head i i.isLt))

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
