import SignOwnerHeapDivisors
import SignOwnerLazyWalk

/-! An inventory indexes all active frames by their current list lengths.
Parent scans change only STEP and CUR. Appending one record changes END
at that frame and preserves all other list lengths. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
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

structure Inventory (h : Height) (s : MachineState) (c : Nat → Nat) : Prop where
  cells : ∀ j, 1 ≤ j → j < 2*h.count → Bounds h s j (c j)
  moduli : ∀ j, 1 ≤ j → j < h.count → Modulus s j

theorem Inventory.installed (e : Installed h s) : Inventory h s (fun _ => 0) :=
  ⟨fun _ lo hi => initial e lo hi,fun _ lo hi => modulus e lo hi⟩

def bump (c : Nat → Nat) (j d : Nat) (i : Nat) := if i = j then c i + d else c i

/-- The touched frame can change its list header and STEP/CUR.
The two cases used here are d = 0 for a scan and d = 1 for an append. -/
structure Update (s t : MachineState) (j d : Nat) : Prop where
  bound : j < 128
  start : TopSeek.first t (framePtr j) = TopSeek.first s (framePtr j)
  finish : endAt t j = endAt s j + 32*d
  keep : ∀ x : Word, 0x101000 ≤ x.toNat → x.toNat < 0x103000 →
    x ≠ framePtr j → x ≠ framePtr j+24 → t.getMem x = s.getMem x

variable {d : Nat}

private theorem Update.head (a : Update s t j d) (hi : i < 128) (ne : i ≠ j) :
    t.getMem (framePtr i) = s.getMem (framePtr i) := by
  have x := frame_nat hi
  have y := frame_nat a.bound
  apply a.keep _ (by omega) (by omega)
  · intro eq
    rw [eq] at x
    omega
  · intro eq
    have off : (24:Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at x
    omega

private theorem Update.static (a : Update s t j d) (hi : i < 128)
    (x : Word) (off : x.toNat = 8 ∨ x.toNat = 16 ∨ x.toNat = 40) :
    t.getMem (framePtr i+x) = s.getMem (framePtr i+x) := by
  have p := frame_nat hi
  have q := frame_nat a.bound
  have pos : (framePtr i+x).toNat = (framePtr i).toNat + x.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  apply a.keep _ (by omega) (by omega)
  · intro eq
    rw [eq] at pos
    omega
  · intro eq
    have off : (24:Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at pos
    omega

theorem Update.field (a : Update s t j d) (hi : i < 128)
    (x : Nat) (off : x = 8 ∨ x = 12 ∨ x = 16 ∨ x = 20 ∨ x = 40) :
    word t (framePtr i) x = word s (framePtr i) x := by
  rw [word,word,a.static hi _ (by rcases off with rfl|rfl|rfl|rfl|rfl <;> decide)]

theorem Update.first (a : Update s t j d) (hi : i < 128) :
    TopSeek.first t (framePtr i) = TopSeek.first s (framePtr i) := by
  by_cases eq : i = j
  · subst i; exact a.start
  · rw [TopSeek.first,TopSeek.first,a.head hi eq]

theorem Update.length (a : Update s t j d) (hi : i < 128) :
    Heap.endAt t i = Heap.endAt s i + 32*(if i = j then d else 0) := by
  split
  · next eq => subst i; exact a.finish
  · next ne =>
    rw [Heap.endAt,Heap.endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
      BitVec.add_zero,a.head hi ne,Nat.mul_zero,Nat.add_zero]

theorem Update.bounds (a : Update s t j d) (b : Bounds h s i (c i)) (hi : i < 128)
    (ok : endAt s j + 32*d ≤ limitAt s j) : Bounds h t i (bump c j d i) := by
  have start : beginAt t i = beginAt s i := congrArg BitVec.toNat (a.first hi)
  have limit : limitAt t i = limitAt s i := congrArg BitVec.toNat (a.field hi 8 (by decide))
  have count := b.count
  have endEq := a.length hi
  refine ⟨by rw [start]; exact b.low,by rw [start]; exact b.align,?_,?_,
    by rw [limit]; exact b.high,(a.field hi 20 (by decide)).trans b.parent,?_,?_⟩
  · unfold bump
    rw [start,endEq]
    by_cases eq : i = j
    · rw [if_pos eq,if_pos eq]; omega
    · rw [if_neg eq,if_neg eq]; omega
  · obtain ⟨cap,room,bound,leaf⟩ := b.capacity
    refine ⟨cap,?_,by rw [start,limit,bound],leaf⟩
    unfold bump
    split
    · next eq => subst i; omega
    · exact room
  · intro inner
    exact (a.field hi 16 (by decide)).trans (b.inner inner)
  · intro leaf
    rw [a.field hi 16 (by decide),a.field hi 40 (by decide)]
    exact b.leaf leaf

theorem Inventory.move (v : Inventory h s c) (a : Update s t j d)
    (ok : endAt s j + 32*d ≤ limitAt s j) : Inventory h t (bump c j d) := by
  have bound := (width h).2
  refine ⟨fun i lo hi => a.bounds (v.cells i lo hi) (by omega) ok,?_⟩
  intro i lo hi
  obtain ⟨m,fit,eq⟩ := v.moduli i lo hi
  exact ⟨m,fit,(a.field (i := i) (by omega) 12 (by decide)).trans eq⟩

theorem Inventory.append (v : Inventory h s c) (a : Update s t j 1)
    (lo : 1 ≤ j) (hi : j < 2*h.count) (room : endAt s j < limitAt s j) :
    Inventory h t (bump c j 1) := v.move a ((v.cells j lo hi).room room)

theorem Inventory.same (v : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (keep : ∀ x, x ≠ framePtr j+24 → t.getMem x = s.getMem x) :
    Inventory h t c := by
  have head := keep (framePtr j) (by simp)
  have bound := (width h).2
  have a : Update s t j 0 := by
    refine ⟨by omega,?_,?_,fun x _ _ _ ne => keep x ne⟩
    · rw [TopSeek.first,TopSeek.first,head]
    · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
        BitVec.add_zero,head,Nat.mul_zero,Nat.add_zero]
  have eq : bump c j 0 = c := by funext i; simp [bump]
  rw [← eq]
  exact v.move a (by simpa using (v.cells j lo hi).size)

theorem Inventory.kept (v : Inventory h s c) (mem : t.mem = s.mem) :
    Inventory h t c :=
  v.same (j := 1) le_rfl (by have := width h; omega) (fun x _ => congrFun mem x)

theorem Inventory.scan (v : Inventory h s c) (b : Lazy.Row s j n k)
    (hi : j < h.count) (out : Lazy.Result h s t j n k r) :
    Inventory h t c := v.same b.low (by omega) out.change.mem

#print axioms Inventory.installed
#print axioms Inventory.append
#print axioms Inventory.scan
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
