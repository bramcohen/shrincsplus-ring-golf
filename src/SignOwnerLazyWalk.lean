import SignOwnerLazyDispatch
import SignMenuThirdDispatch

/-! The first-pass branch retains the walk, ports and child lists.
A miss prepares another fresh descent. A hit carries a restart cursor
and the ordered pair at the actual owner matched site. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {j n k i r : Nat}
open Attached.Route (WalkFrame OwnerInputs)

theorem Change.outside (c : Change s t j) (hi : j < 128) (x : Word)
    (away : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) : t.getMem x = s.getMem x := by
  apply c.mem
  intro eq
  have frame := frame_nat hi
  have d : (24 : Word).toNat = 24 := rfl
  rw [eq,BitVec.toNat_add_of_lt (by omega)] at away
  omega

theorem Change.inputs (c : Change s t j) (hi : j < 128) : OwnerInputs s t :=
  fun x hx => c.outside hi x (by omega)

theorem Change.frame {A : Word → Prop} (c : Change s t j) (hi : j < 128)
    (support : ∀ x, A x → Retained x) : WalkFrame A s t :=
  WalkFrame.outside support c.regs (c.outside hi)

theorem Change.ports (c : Change s t j) (ports : TopHash.Ports s) : TopHash.Ports t :=
  ⟨(c.regs _ (by decide)).trans ports.mode,(c.regs _ (by decide)).trans ports.src,
    (c.regs _ (by decide)).trans ports.bytes,(c.regs _ (by decide)).trans ports.dst,
    (c.regs _ (by decide)).trans ports.radix⟩

private theorem Change.early (c : Change s t j) (hi : j < 128) (lt : i < 128)
    (d : Word) (le : d.toNat ≤ 16) :
    t.getMem (framePtr i+d) = s.getMem (framePtr i+d) := by
  apply c.mem
  intro eq
  have x := frame_nat hi
  have y := frame_nat lt
  have z : (24 : Word).toNat = 24 := rfl
  have same := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega)] at same
  omega

theorem Change.first (c : Change s t j) (hi : j < 128) (lt : i < 128) :
    TopSeek.first t (framePtr i) = TopSeek.first s (framePtr i) := by
  have same := c.early hi lt 0#64 (by decide)
  rw [BitVec.add_zero] at same
  rw [TopSeek.first,TopSeek.first,same]

theorem Change.records (c : Change s t j) (hi : j < 128) (lt : i < 128)
    (b : Records s i r) : Records t i r := by
  have atEnd : word t (framePtr i) 4 = word s (framePtr i) 4 := by
    rw [word,word,c.early hi lt _ (by decide)]
  constructor
  · rw [c.first hi lt]; exact b.low
  · rw [c.first hi lt]; exact b.align
  · rw [c.first hi lt,atEnd]; exact b.formed
  · rw [atEnd]; exact b.high

theorem Change.openAt (c : Change s t j) (hi : j < 128) (room : openAt s j) : openAt t j := by
  rcases room with top|available
  · exact .inl top
  · right
    rw [word,word,c.early hi hi _ (by decide),c.early hi hi _ (by decide)]
    exact available

theorem Change.parent (c : Change s t j) (a : Parent s j n)
    (step : (word t (framePtr j) 24).toNat = i) : Parent t j i := by
  have hi : j < 128 := by have := a.high; omega
  refine ⟨a.low,a.high,(c.regs _ (by decide)).trans a.root,
    (c.regs _ (by decide)).trans a.pass,?_,step⟩
  rw [word,c.early hi hi _ (by decide)]
  exact a.left

theorem Advanced.descend (a : Advanced h s t j n k) (b : Row s j n k) (room : openAt s j) :
    ∃ u, Steps image t (tests j+12) (tests j+12) u ∧ u.pc = h.seek ∧
      u.getReg .x4 = framePtr (source j (n+1)) ∧ Kept t u := by
  have size := b.small
  have hi := b.high
  have node : Parent t j (n+1) :=
    a.parent b.toParent (by rw [a.step,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
  exact node.descend a.pc a.ptr (a.openAt (by omega) room) a.cursor

theorem Hit.saved (a : Hit h s t j n k r) (b : Row s j n k) :
    Row t j n (k+r+1) ∧ word t (framePtr j) 28 = partner t j n (k+r+1) := by
  have high := b.high
  have hi : j < 128 := by omega
  have drawn : source j n < 128 := by unfold source; omega
  have other : peer j n < 128 := by unfold peer; omega
  have node : Parent t j n :=
    a.parent b.toParent (by rw [a.step,← b.index]; exact b.step)
  refine ⟨⟨node,a.records hi drawn b.input,a.records hi other b.others,a.bound⟩,?_⟩
  rw [a.cursor,partner,partner,record,record,a.first hi other]

theorem Hit.ordered (a : Hit h s t j n k r) (b : Row s j n k) :
    TopHash.Span (t.getReg .x17) 16 ∧ TopHash.Span (t.getReg .x18) 16 := by
  have span (x : Word) (ok : TopHash.Span x 32) : TopHash.Span x 16 :=
    ⟨ok.lo,by have := ok.hi; omega,ok.align⟩
  have l := span _ b.drawn
  have p := span _ (b.others.span a.bound)
  rw [a.lo,a.hi,left,right]
  split
  · exact ⟨l,p⟩
  · exact ⟨p,l⟩

theorem Hit.ready (a : Hit h s t j n k r) (b : Row s j n k)
    (nonroot : 1 < j) (ports : TopHash.Ports s) : TopHash.PairReady t := by
  have high := b.high
  have hi : j < 128 := by omega
  refine ⟨a.ports ports,?_,?_,(a.ordered b).1,(a.ordered b).2⟩
  · rw [a.ptr,a.regs _ (by decide),b.root]; exact frame_ne nonroot hi
  · rw [a.ptr]
    exact ⟨by rw [frame_nat hi]; omega,b.span.2,b.span.1⟩

/-- The parent room and table layout are separate from the scan.
With an empty table the hit executes exactly one 47-instruction insertion. -/
theorem Hit.insert_empty {m : Nat} (a : Hit h s t j n k r) (b : Row s j n k)
    (nonroot : 1 < j) (ports : TopHash.Ports s) (table : HT3.Matched.Table t 0 m) (q : Hash) :
    ∃ u, OwnerLoop.Run q t u 1 64 ∧
      OwnerMatched.Inserted h.seek 90 t u (q (OwnerMatched.request t)) 0 m :=
  OwnerMatched.insert_empty q (.owner h.site) a.pc (a.ready b nonroot ports) table
    ((a.regs _ (by decide)).trans b.pass)

theorem Result.cost {c : Nat} (a : Result h s t j n k c) : c ≤ 4*(count n-k)+5 := by
  rcases a with ⟨rfl,_⟩|⟨r,rfl,hit⟩
  · exact le_rfl
  · have := hit.bound; omega

theorem Result.change {c : Nat} (a : Result h s t j n k c) : Change s t j := by
  rcases a with ⟨_,done⟩|⟨_,_,hit⟩
  · exact done.toChange
  · exact hit.toChange

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
