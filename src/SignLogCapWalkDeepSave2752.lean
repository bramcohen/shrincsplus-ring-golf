import SignLogCapWalkStore2752
import SignLogCapWalkDeep2752

/-! The flag of an old twin lies outside the row controls. This
gives the same Update used by the leaf case. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining parentMod)
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open LogHeads.Bucket.Site (ChildReady ControlMemory)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open LogHeads.Bucket.Site.ChildInsert.Layout (bump)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {h : Height} {s t entry : MachineState} {c : Nat → Nat} {j i : Nat}
    {l : Tree} {q : Hash}

theorem Store.deep (a : Store h s c) (lo : 4 ≤ j) (hi : j < h.count)
    (pc : s.pc = TopSeek.loc l.seek 90) (ptr : s.getReg .x4 = framePtr j)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (ready : ChildReady s)
    (room : c j < (childLayout h).cap j) (fr : Frozen entry s) (cache : CacheOK q entry s)
    (height : remaining h j = i+1)
    (left : AtDepth (childLayout h) c (remaining h) i (s.getReg .x17))
    (right : AtDepth (childLayout h) c (remaining h) i (s.getReg .x18)) :
    ∃ t, Leg q s t 1 (7*c j+72) ∧ t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧
      t.getReg .x4 = framePtr j ∧ t.getReg .x7 = 0 ∧ t.getReg .x6 = 0x101040 ∧
      t.getReg .x3 = s.getReg .x3 ∧ CacheOK q entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      Heap.Update s t j 1 ∧ Store h t (bump c j) := by
  have low : 2 ≤ j := by omega
  have high : j < 2*h.count := by omega
  have size := (Heap.width h).2
  obtain ⟨pair,tab⟩ := a.pair low hi ptr root ready room left right
  have cell := a.placed.cells j (by omega) high
  obtain ⟨installed,base⟩ := cell.installedNode low high ptr root
  have start := base.trans (a.placed.bases j low high)
  have pos := (Heap.slot_eq ptr).trans (a.placed.window low high).endEq
  obtain ⟨t,tw,run,out,_,next,rt,x4,x7,x6,x3,ct,ft,ctrl,slots⟩ :=
    a.slots.deep low room height pc pair tab (installed.deep lo) installed.bounds.1
      installed.bounds.2 mode ready cache fr start pos left right
  have node := x4.trans ptr
  have update : Heap.Update s t j 1 := by
    refine ⟨by omega,?_,?_,?_⟩
    · have first := out.startEq
      rw [TopHash.start,TopHash.start,node,ptr] at first
      exact first
    · rw [← Heap.slot_eq node,← Heap.slot_eq ptr]
      exact out.endEq
    · intro z zlo zhi ne _
      have valid := ((childLayout h).range low room).1
      apply out.keep _ (by omega) (by rw [ptr]; exact ne) (.inl (by omega))
      intro r hr eq
      have used := (childLayout h).old_used low room start (out.twinLt r hr)
      have e := ((childLayout h).used_pool c).entry _ used
      unfold Entry at e
      have off : (24 : Word).toNat = 24 := rfl
      rw [eq,BitVec.toNat_add_of_lt (by omega)] at zhi
      omega
  exact ⟨t,run,next,rt,node,x7,x6.trans root,x3,ct,ft,ctrl,update,
    a.save low high room update slots⟩

#print axioms Store.deep
end Alias29.U2752.LogCap.OwnerWalk
