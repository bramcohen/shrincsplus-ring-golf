import SignOwnerHeapMenu
import SignOwnerHeapInsert

/-! A parent alternates draws between its children. Before each draw
the source has floor(n/2) records and the other child has ceil(n/2).
Appending at the source always supplies the records for the next scan. -/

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
open Lazy (source peer count)

structure Waiting (s : MachineState) (c : Nat → Nat) (j n : Nat) : Prop where
  step : (word s (framePtr j) 24).toNat = n
  cursor : word s (framePtr j) 28 = 0
  fromCount : c (source j n) = n/2
  otherCount : c (peer j n) = count n

structure Drawn (c : Nat → Nat) (j n : Nat) : Prop where
  fromCount : c (source j n) = n/2+1
  otherCount : c (peer j n) = count n

theorem Drawn.available (a : Drawn c j n) : Available c j n :=
  ⟨a.fromCount.ge,a.otherCount.ge⟩

theorem start (e : Installed h t) (a : Menu.AtSeek h s t) :
    Active h t (fun _ => 0) ∧
      ∀ j, 1 ≤ j → j < h.count → Waiting t (fun _ => 0) j 0 := by
  have ports := e.firsts.1
  simp only [Owner.ports,Prod.mk.injEq] at ports
  refine ⟨⟨.installed e,a.state,a.seek.root,a.seek.pass,
    ⟨ports.1,ports.2.1,ports.2.2.1,ports.2.2.2,a.seek.radix⟩⟩,?_⟩
  intro j lo hi
  have zero := initial_step e lo (by omega)
  refine ⟨?_,?_,rfl,rfl⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,zero]
    rfl
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,zero]
    rfl

theorem Waiting.kept (a : Waiting s c j n) (f : Kept s t) : Waiting t c j n := by
  refine ⟨?_,?_,a.fromCount,a.otherCount⟩
  · rw [word,MachineState.getMem,f.mem]; exact a.step
  · rw [word,MachineState.getMem,f.mem]; exact a.cursor

theorem Update.untouched {d : Nat} (u : Update s t i d) (lt : j < 128) (ne : i ≠ j) :
    t.getMem (framePtr j+24) = s.getMem (framePtr j+24) := by
  have p := frame_nat lt
  have q := frame_nat u.bound
  have off : (24:Word).toNat = 24 := rfl
  have pos : (framePtr j+24).toNat = (framePtr j).toNat + (24:Word).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  apply u.keep _ (by omega) (by omega)
  · intro eq
    rw [eq] at pos
    omega
  · intro eq
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at pos
    omega

theorem Waiting.away {d : Nat} (a : Waiting s c j n) (u : Update s t i d) (lt : j < 128)
    (ne : i ≠ j) (left : i ≠ 2*j) (right : i ≠ 2*j+1) : Waiting t (bump c i d) j n := by
  have same := u.untouched lt ne
  refine ⟨?_,?_,?_,?_⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,same]; exact a.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,same]; exact a.cursor
  · rw [bump,if_neg (by unfold source; omega)]; exact a.fromCount
  · rw [bump,if_neg (by unfold peer; omega)]; exact a.otherCount

theorem Waiting.fulfilled (a : Waiting s c j n) (u : Update s t (source j n) 1) (lo : 1 ≤ j) :
    (word t (framePtr j) 24).toNat = n ∧ Drawn (bump c (source j n) 1) j n := by
  have lt := u.bound
  unfold source at lt
  have same := u.untouched (j := j) (by omega) (by unfold source; omega)
  refine ⟨?_,?_,?_⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,same]; exact a.step
  · rw [bump,if_pos rfl,a.fromCount]
  · rw [bump,if_neg (by unfold source peer; omega),a.otherCount]

theorem Waiting.resume (a : Waiting s c j n) (u : Update s t (source j n) 1)
    (v : Active h t (bump c (source j n) 1)) (lo : 1 ≤ j) (hi : j < h.count)
    (pc : t.pc = loc h.seek 18) (ptr : t.getReg .x4 = framePtr (source j n)) :
    ∃ w r, Steps image t (16+r) (16+r) w ∧ Scanned h t w (bump c (source j n) 1) j n 0 r ∧
      Drawn (bump c (source j n) 1) j n := by
  obtain ⟨step,draw⟩ := a.fulfilled u lo
  obtain ⟨w,r,run,out⟩ := v.resume lo hi pc ptr step draw.available
  exact ⟨_,_,run,out,draw⟩

theorem Drawn.advance (d : Drawn c j n) (a : Lazy.Advanced h s t j n k)
    (b : Lazy.Row s j n k) : Waiting t c j (n+1) := by
  have next : source j (n+1) = peer j n := by unfold source peer; omega
  have other : peer j (n+1) = source j n := by unfold source peer; omega
  have := b.small
  refine ⟨?_,a.cursor,?_,?_⟩
  · rw [a.step,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [next,d.otherCount]; rfl
  · rw [other,d.fromCount]; unfold count; omega

theorem Drawn.saved (d : Drawn c j n) (lo : 1 ≤ j) : Drawn (bump c j 1) j n := by
  constructor
  · rw [bump,if_neg (by unfold source; omega),d.fromCount]
  · rw [bump,if_neg (by unfold peer; omega),d.otherCount]

/-- A completed row of misses returns to seek for the next draw. A hit
executes the actual pair HASH and saves the next untested partner.
This branch is for inner nonroot nodes with an available slot. -/
theorem Scanned.finish (v : Active h s c) (lo : 1 < j) (hi : j < h.count)
    (room : endAt s j < limitAt s j) (a : Scanned h s t c j n k r)
    (d : Drawn c j n) (q : Hash) :
    (Lazy.Advanced h s t j n k ∧ Waiting t c j (n+1) ∧ r = 4*(count n-k)+5) ∨
      ∃ i u cost, Lazy.Hit h s t j n k i ∧ r = 4*i+9 ∧
        Appended h q t u c j n (k+i+1) cost ∧ Drawn (bump c j 1) j n := by
  rcases a.result with ⟨eq,miss⟩|⟨i,eq,hit⟩
  · exact .inl ⟨miss,d.advance miss a.row,eq⟩
  · obtain ⟨u,cost,out⟩ := v.insert lo hi room a.row hit q
    exact .inr ⟨_,_,_,hit,eq,out,d.saved (by omega)⟩

#print axioms start
#print axioms Waiting.resume
#print axioms Scanned.finish
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
