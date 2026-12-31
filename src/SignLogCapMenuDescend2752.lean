import SignLogCapMenuPath2752
import MenuChainRun2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Keeping the existing chain witnesses".
The degree induction follows MenuChainRun2752, preserving the installed prefix at each cut. -/
namespace Alias29.U2752.Signer.MenuChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Menu.Chain (by_steps by_path)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {hdr dest : Word} {base nonce d n : Nat} {x : Triple}

private theorem menuSaved (p : Span dest 64) (sep : 0x2060 ≤ dest.toNat) (g : Scratch s t) :
    load t (dest+24) = load s (dest+24) := by
  have eq (i : Nat) (h : i ≤ 64) : t.getMem (dest+w i) = s.getMem (dest+w i) :=
    g _ (Or.inr (by rw [p.add h]; omega))
  simp only [load, BitVec.add_assoc]
  congr 1
  · exact eq 24 (by decide)
  · exact eq 32 (by decide)
  · exact eq 40 (by decide)

private theorem menuMarkPrice (d n : Nat) :
    extra d (n+1) + markCost d n = markCost d (n+1) := by
  unfold extra markCost
  split_ifs <;> omega

theorem prefixDescend (q : Hash) (h : AtDegree s hdr dest base d n x) :
    ∃ t, Prefix SignerLog.image q ownerStop s t (steps d n) ∧
      Done s t hdr dest ((walk q hdr base d n x).1,
        if d ≤ n then (walk q hdr base d n x).2 else load s (dest+24)) := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨t, run, chk⟩ := degree code_at h
    obtain ⟨u, last, done⟩ := exit code_at h chk
    have time : 2+extra d 0 + 5 = steps d 0 := by
      unfold extra steps markCost
      split_ifs <;> omega
    have a := (by_steps q run (by rw [h.pc]; unfold extra; split <;> decide)).1
    have b := (by_steps q last (by rw [chk.pc]; decide)).1
    refine ⟨u, time ▸ a.trans b, ?_⟩
    · simpa only [walk, Nat.le_zero] using done
  | succ n ih =>
    obtain ⟨v, save, chk⟩ := degree code_at h
    obtain ⟨b, call, cur, scratch, kept⟩ :=
      onward code_at q h (t := v) chk.pc chk.ports chk.regs
    obtain ⟨t, rest, done⟩ := ih cur
    have regs : RegsPreserved smallRegs s b := fun r he =>
      (kept r he).trans (chk.regs r)
    have stored := (menuSaved h.record h.apart scratch).trans chk.mark
    have price := menuMarkPrice d n
    have same : b.getMem (dest+48) = s.getMem (dest+48) := by
      have out : (dest+48).toNat = dest.toNat+48 := h.record.add (k := 48) (by decide)
      have hi := h.apart
      exact (scratch _ (Or.inr (by omega))).trans (chk.frame _ (by omega))
    have a := (by_steps q save (by rw [h.pc]; unfold extra; split <;> decide)).1
    have c := (by_path call.toPath (by rw [chk.pc,if_neg (Nat.succ_ne_zero n)]; decide)).1
    refine ⟨t, ?_,
      done.pc.trans (regs _ (by decide)), done.ports, regs.trans done.regs (by decide)
        (fun _ h => h), ?_, done.links.trans same, done.flag, done.root, ?_⟩
    · have count : (2+extra d (n+1)) + 25 + steps d n = steps d (n+1) := by
        unfold steps
        omega
      rw [← count]
      exact (a.trans c).trans rest
    · intro z out away
      exact (done.frame z out away).trans ((scratch z out).trans (chk.frame z (by omega)))
    · rw [done.mark, stored, walk]
      simp only
      split_ifs <;> first | rfl | omega

theorem prefixRun (q : Hash) (h : Ready s hdr base d nonce dest) :
    ∃ t, Prefix SignerLog.image q ownerStop s t 243 ∧ Done s t hdr dest (spec q s hdr base d nonce) := by
  obtain ⟨u, first, input, scratch, kept⟩ := start code_at q h
  obtain ⟨t, rest, done⟩ := prefixDescend q input
  rw [if_pos h.degree] at done
  have out : (dest+48).toNat = dest.toNat+48 := h.record.add (k := 48) (by decide)
  refine ⟨t, ?_, done.pc.trans (kept _ (by decide)),
    done.ports, kept.trans done.regs (fun _ h => h) (fun _ h => h), ?_,
    done.links.trans (scratch _ (Or.inr (by have := h.apart; omega))), done.flag,
    done.root, done.mark⟩
  · have a := (by_path first.toPath (by rw [h.pc]; decide)).1
    rw [steps,markCost,if_pos h.degree] at rest
    exact a.trans rest
  · intro z outside away
    exact (done.frame z outside away).trans (scratch z outside)

end Alias29.U2752.Signer.MenuChain
