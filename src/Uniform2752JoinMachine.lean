import SignLowerSeek
import Uniform2752JoinPartner

/-! Refine the RV64 partner loop at PC 39 of the actual tree routines.
On a match the new output is a selected pair, pending its insertion or
root callback. The cursor already points beyond that partner. -/

namespace Alias29.U2752.JoinMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinCursor Uniform2752.JoinPartner
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure Site (im : Image) (base : Word) (dest : Nat) : Prop where
  codeAt : Shared im base
  choose : Matched im base dest

theorem lower {base : Word} (site : LowerSeek.Site base) :
    Site Signer.image base (LowerSeek.matchedIndex base) :=
  ⟨site.shared,site.matched⟩

private theorem single {im : Image} {base : Word} (h : CodeAt im base TopSeek.code) :
    Site im base 99 :=
  ⟨Or.inl h,fun {s} pc frame => TopSeek.matched (s := s) h pc frame⟩

theorem keySite : Site Keygen.Image2752.image 0x137c 99 := single TopSeek.keygen
theorem signSite : Site Signer.image 0x5a3c 99 := single TopSeek.signer

variable {im : Image} {base : Word} {dest : Nat} {s : MachineState}
  {test : Pair → Bool} {nx ny cap a k n : Nat} {outPairs : List Pair}

/-- Labels need to agree only on readable slots in the remaining interval. -/
theorem scan_suffix (site : Site im base dest) (pc : s.pc = loc base 39)
    (frame : Span (s.getReg .x4) 64) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n)
    (labels : ∀ i < n, test (entry a (k+i)) = true ↔ s.getReg .x21 = label s (slot s i))
    (inv : Inv test nx ny cap (a+1) outPairs (pending test a k n))
    (room : outPairs.length < cap) :
    ∃ t cycles, Steps im s cycles cycles t ∧ cycles ≤ 4*n+5 ∧
      ((t.pc = base ∧ Write s t (incWord s) ∧ Inv test nx ny cap (a+1) outPairs []) ∨
       ∃ i < n, t.pc = loc base dest ∧
         Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
         t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
         t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i) ∧
         Inv test nx ny cap (a+1) (outPairs ++ [entry a (k+i)])
           (pending test a (k+i+1) (n-(i+1)))) := by
  obtain ⟨t,cycles,path,cost,exitCase⟩ :=
    site.codeAt.partners site.choose pc frame n space endOfRow
  refine ⟨t,cycles,path,cost,?_⟩
  rcases exitCase with ⟨skip,next,w⟩ | ⟨i,hi,skip,hit,next,w,x,y⟩
  · exact Or.inl ⟨next,w,Uniform2752.JoinPartner.advance inv
      (fun j hj e => (skip j hj).2 ((labels j hj).mp e))⟩
  · exact Or.inr ⟨i,hi,next,w,x,y,Uniform2752.JoinPartner.save inv room hi
      (fun j hj e => (skip j hj).2 ((labels j (Nat.lt_trans hj hi)).mp e))
      ((labels i hi).mpr hit)⟩

#print axioms lower
#print axioms keySite
#print axioms signSite
#print axioms scan_suffix
end Alias29.U2752.JoinMachine
