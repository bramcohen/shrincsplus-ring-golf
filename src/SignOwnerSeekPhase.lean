import SignOwnerSeekFunds

/-! Control state of each inner frame. A child may return with exactly
one parent's phase outstanding. The subsequent scan restores that parent
or passes the obligation to its own caller. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

structure Pending (s : MachineState) (c : Nat → Nat) (j n k : Nat) : Prop where
  drawn : Drawn c j n
  step : (word s (framePtr j) 24).toNat = n
  cursor : word s (framePtr j) 28 = Lazy.partner s j n k
  seen : k ≤ count n

inductive Phase (s : MachineState) (c : Nat → Nat) (j : Nat) : Prop
  | fresh {n : Nat} : Waiting s c j n → Phase s c j
  | saved {n k : Nat} : Pending s c j n k → Phase s c j

theorem Phase.move (p : Phase s c j) (lt : j < 64)
    (control : t.getMem (framePtr j+24) = s.getMem (framePtr j+24))
    (base : ∀ i, i < 128 → TopSeek.first t (framePtr i) = TopSeek.first s (framePtr i))
    (children : ∀ i, i = 2*j ∨ i = 2*j+1 → d i = c i) : Phase t d j := by
  have step : word t (framePtr j) 24 = word s (framePtr j) 24 := by
    rw [word,word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,control]
  have cursor : word t (framePtr j) 28 = word s (framePtr j) 28 := by
    rw [word,word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,control]
  have left (n : Nat) : d (source j n) = c (source j n) := children _ (by unfold source; omega)
  have right (n : Nat) : d (peer j n) = c (peer j n) := children _ (by unfold peer; omega)
  cases p with
  | @fresh n x =>
    exact .fresh (n := n) ⟨by rw [step,x.step],cursor.trans x.cursor,(left n).trans x.fromCount,
      (right n).trans x.otherCount⟩
  | @saved n k x =>
    refine .saved (n := n) (k := k) ⟨⟨(left n).trans x.drawn.fromCount,
      (right n).trans x.drawn.otherCount⟩,by rw [step,x.step],?_,x.seen⟩
    rw [cursor,x.cursor,Lazy.partner,Lazy.partner,Lazy.record,Lazy.record,base _ (by unfold peer; omega)]

theorem Phase.change (p : Phase s c i) (lt : i < 64) (bound : j < 128)
    (ne : i ≠ j) (f : Lazy.Change s t j) : Phase t c i := by
  refine p.move lt (f.mem _ ?_) (fun _ hi => f.first bound hi) (fun _ _ => rfl)
  intro eq
  have x := frame_nat (j := i) (by omega)
  have y := frame_nat bound
  have off : (24:Word).toNat = 24 := rfl
  have same := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega)] at same
  omega

theorem Phase.append (p : Phase s c i) (lt : i < 64) (ne : i ≠ j)
    (other : i ≠ j/2) (f : Update s t j 1) : Phase t (bump c j 1) i := by
  refine p.move lt (f.untouched (by omega) ne.symm) (fun _ hi => f.first hi) ?_
  intro k hk
  rw [bump,if_neg (by omega)]

/-- All inner frames except the caller have a valid phase. Zero as
caller means the whole tree is ready for a seek. The last-leaf register
stays live until the first-pass full handler restarts the tree. -/
structure Prepared (h : Height) (s : MachineState) (c : Nat → Nat) (caller : Nat) : Prop where
  active : Active h s c
  params : Menu.Parameters s
  last : s.getReg .x28 = framePtr (2*h.count-1)
  phase : ∀ i, 1 ≤ i → i < h.count → i ≠ caller → Phase s c i

theorem initial (e : Installed h t) (a : Menu.AtSeek h s t) : Prepared h t (fun _ => 0) 0 := by
  obtain ⟨v,wait⟩ := start e a
  exact ⟨v,a.parameters,by rw [a.seek.last,Height.count,Nat.mul_comm],fun i lo hi _ => .fresh (wait i lo hi)⟩

theorem Prepared.kept (v : Prepared h s c j) (f : Kept s t) : Prepared h t c j := by
  have := width h
  refine ⟨v.active.kept f,v.params.keep (fun _ _ => congrFun f.mem _) (congrFun f.mem _),
    (f.regs _ (by decide)).trans v.last,?_⟩
  intro i lo hi ne
  refine (v.phase i lo hi ne).move (by omega) (congrFun f.mem _) ?_ (fun _ _ => rfl)
  intro x _
  rw [TopSeek.first,TopSeek.first,MachineState.getMem,MachineState.getMem,f.mem]

theorem Prepared.except (v : Prepared h s c 0) (j : Nat) : Prepared h s c j :=
  ⟨v.active,v.params,v.last,fun i lo hi _ => v.phase i lo hi (by omega)⟩

theorem Prepared.restore (v : Prepared h s c j) (p : Phase s c j) : Prepared h s c 0 := by
  refine ⟨v.active,v.params,v.last,?_⟩
  intro i lo hi _
  by_cases eq : i = j
  · exact eq.symm ▸ p
  exact v.phase i lo hi eq

theorem Prepared.scan (v : Prepared h s c j) (x : Scanned h s t c j n k r) : Prepared h t c j := by
  have high := width h
  have bound : j < 128 := by have := x.row.high; omega
  have stay := x.result.change.inputs bound
  exact ⟨x.after,v.params.keep (fun a ha => stay a (by omega)) (stay _ (by decide)),
    (x.result.change.regs _ (by decide)).trans v.last,fun i lo hi ne => (v.phase i lo hi ne).change (by omega) bound ne x.result.change⟩

theorem Prepared.menu (v : Prepared h s c 0) (leaf : h.count ≤ j)
    (x : Served h q s u t c j) : Prepared h t (bump c j 1) (j/2) := by
  have := width h
  exact ⟨x.active,x.params,(x.result.saved _ (by decide)).trans v.last,fun i lo hi ne =>
    (v.phase i lo hi (by omega)).append (by omega) (by omega) ne x.update⟩

theorem Prepared.insert (v : Prepared h s c j) (x : Appended h q s t c j n k r)
    (draw : Drawn (bump c j 1) j n) : Prepared h t (bump c j 1) (j/2) := by
  have := width h
  have stay := x.outside.inputs
  obtain ⟨_,_,out⟩ := x.result
  refine ⟨x.active,v.params.keep (fun a ha => stay a (by omega)) (stay _ (by decide)),
    (out.regs _ (by decide)).trans v.last,?_⟩
  intro i lo hi ne
  by_cases eq : i = j
  · subst i
    exact .saved ⟨draw,x.next.step,x.saved,x.next.seen⟩
  exact (v.phase i lo hi eq).append (by omega) eq ne x.update

#print axioms initial
#print axioms Prepared.scan
#print axioms Prepared.menu
#print axioms Prepared.insert
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
