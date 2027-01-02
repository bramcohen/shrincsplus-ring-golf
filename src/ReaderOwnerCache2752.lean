import SignLogA5HalfLinks2752
import SignLogRingTwinSearch2752

/-! See ReaderOwnerCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss (row degree serial parent)
open Signer.MenuChain (load spec Done)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {h : Height} {L M N : Finset (Slot h)} {s t u v a : MachineState}
  {q : Hash} {p : Place} {x : Slot h}

theorem copyLabels (d : Height) (cp : KeptCopy s t) : SameLabels d.value.toNat s t := by
  have eq : SameLabels d.value.toNat s s := fun _ _ _ _ => rfl
  exact eq.move (by cases d <;> decide) ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩ cp

#print axioms copyLabels

theorem copies (e : KeptCopy s t) (f : KeptCopy t u) : KeptCopy s u :=
  ⟨e.inputs.trans f.inputs,fun z lo hi => (f.labels z lo hi).trans (e.labels z lo hi)⟩

def QuarterBorn (q : Hash) (p : Place) (a s : MachineState) (x : Slot h) :=
  ∃ (o : Fin h.count) (i j : Fin 2) (n : Fin 5) (k : ℕ) (hdr : Word) (b c d : MachineState),
    x = quarterSlot o i j n ∧ Chain.Header p hdr ∧ KeptCopy a b ∧
    QuarterPath.Arm o.val i.val k j.val n.val hdr b c ∧
    Done c d hdr (addrOf x) (spec q c hdr (serial o.val i.val j.val) (degree b 1) n.val) ∧
    Unchanged d s x

def HalfBorn (q : Hash) (p : Place) (a : MachineState) (L : Finset (Slot h))
    (s : MachineState) (x : Slot h) :=
  ∃ (o : Fin h.count) (i : Fin 2) (k : Fin 25) (l r : Fin 5) (hdr : Word) (b c d : MachineState),
    x = halfSlot o i k ∧ Chain.Header p hdr ∧ KeptCopy a b ∧
    quarterSlot o i 0 l ∈ L ∧ quarterSlot o i 1 r ∈ L ∧
    HalfPath.Linked o i k l r b ∧ c.mem = b.mem ∧
    c.getReg .x6 = HalfPath.child o i 0 l ∧ c.getReg .x7 = HalfPath.child o i 1 r ∧
    Done c d hdr (addrOf x) (spec q c hdr (parent o.val i.val) (degree b 0) 0) ∧
    Unchanged d s x ∧ Unchanged b s (quarterSlot o i 0 l) ∧ Unchanged b s (quarterSlot o i 1 r)

structure History (q : Hash) (p : Place) (a : MachineState) (L : Finset (Slot h))
    (s : MachineState) : Prop where
  copy : KeptCopy a s
  born : ∀ x ∈ L, QuarterBorn q p a s x ∨ HalfBorn q p a L s x

theorem History.empty (q : Hash) (p : Place) (a : MachineState) :
    History (h := h) q p a ∅ a :=
  ⟨⟨fun _ _ => rfl,fun _ _ _ => rfl⟩,fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩

theorem joinCell (l : Unchanged s t x) (r : Unchanged t u x) : Unchanged s u x :=
  fun k hk => (r k hk).trans (l k hk)

theorem History.weaken (old : History q p a L s) (sub : L ⊆ M)
    (keep : ∀ y ∈ L, Unchanged s u y) (hx : x ∈ L) :
    QuarterBorn q p a u x ∨ HalfBorn q p a M u x := by
  rcases old.born x hx with e|e
  · obtain ⟨o,i,j,n,k,hdr,b,c,d,eq,tag,cp,arm,out,r⟩ := e
    exact .inl ⟨o,i,j,n,k,hdr,b,c,d,eq,tag,cp,arm,out,joinCell r (keep x hx)⟩
  · obtain ⟨o,i,k,l,r,hdr,b,c,d,eq,tag,cp,hl,hr,pt,mem,lx,rx,out,y,z,w⟩ := e
    exact .inr ⟨o,i,k,l,r,hdr,b,c,d,eq,tag,cp,sub hl,sub hr,pt,mem,lx,rx,out,
      joinCell y (keep x hx),joinCell z (keep _ hl),joinCell w (keep _ hr)⟩

theorem History.move (old : History q p a L s) (copy : KeptCopy s u)
    (keep : ∀ y ∈ L, Unchanged s u y) : History q p a L u :=
  ⟨copies old.copy copy,fun _ hx => old.weaken (fun _ h => h) keep hx⟩

structure Growth (q : Hash) (p : Place) (L M : Finset (Slot h)) (s t : MachineState) : Prop where
  sub : L ⊆ M
  keep : ∀ x ∈ L, Unchanged s t x
  advance : ∀ {a}, History q p a L s → History q p a M t

theorem Growth.stay (copy : KeptCopy s u) (keep : ∀ x ∈ L, Unchanged s u x) :
    Growth q p L L s u :=
  ⟨fun _ hx => hx,keep,fun old => old.move copy keep⟩

theorem Growth.trans (e : Growth q p L M s t) (f : Growth q p M N t u) :
    Growth q p L N s u :=
  ⟨fun _ hx => f.sub (e.sub hx),fun y hy => joinCell (e.keep y hy) (f.keep y (e.sub hy)),
    fun old => f.advance (e.advance old)⟩

#print axioms copies
#print axioms History.empty
#print axioms joinCell
#print axioms History.weaken
#print axioms History.move
#print axioms Growth.stay
#print axioms Growth.trans
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
