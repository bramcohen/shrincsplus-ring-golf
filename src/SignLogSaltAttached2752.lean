import SignLogSaltHistory2752
import SignLogAttached2752

/-!
The paid branch after a refreshed scan. Follow the decoder to 0x1b48 and identify
the salt, digest and place passed to the selected visit. The 310 ordinary steps
after the paid prologue issue no further HASH. The tree walk starts at the endpoint.
-/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.U2752.Signer.Scan (Ready AttachedEntry TargetReads reply_frame)
open Alias29.U2752.SignLoop.Counter (TPrefix)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History issuedOf nonce baseOf nonce_index)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some jobPhys)
open Uniform2752.Refresh
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open DigestGate (ticks)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local irreducible] seed SaltWire.index msg

variable {entry s t : MachineState} {g h : Hash} {a : BitVec 256} {n k : ℕ}
  {mark : Mark} {fs : History Place} {p : Place}

private theorem rebase (hit : AttachedEntry entry g s t n k a p)
    (same : baseOf entry h = baseOf entry g) : AttachedEntry entry h s t n k a p := by
  refine ⟨hit.pc, hit.base, hit.row, hit.pair, hit.bit, hit.counter, hit.paid, ?_,
    hit.coords, hit.memory⟩
  rw [same]
  exact hit.salt

private theorem log_unwritten {x : Word} (range : 0x58200 ≤ x.toNat ∧ x.toNat < 0x59000) :
    Alias29.U2752.Signer.Scan.Stores.Unwritten x := by
  refine ⟨by unfold Alias29.Images.Fields.Outside; omega, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd range (by decide)

/-- Neither the count nor any of the 26 log slots is touched, even if the slot is unused. -/
theorem attached_log_word (hit : AttachedEntry entry h s t n k a p)
    (j : ℕ) (hj : j ≤ 26) :
    t.getMem (BitVec.ofNat 64 (0x58200 + 8*j)) = s.getMem (BitVec.ofNat 64 (0x58200 + 8*j)) := by
  refine (hit.memory _ (log_unwritten ?_)).trans ((reply_frame s a).mem _ (log_outside j hj))
  rw [BitVec.toNat_ofNat]
  omega

/-- The coordinates' limits, the two bitmaps and the failure log survive the stores. -/
theorem attached_history (hit : AttachedEntry entry h s t n k a p)
    (history : HistoryReads s fs) : HistoryReads t fs := by
  refine ⟨history.limits.preserve (fun x hx => hit.keep x (.inl (.inr (by omega)))),
    Alias29.U2752.Signer.Scan.Bitmap.preserve history.bitmap (fun x hx => hit.keep x (.inr hx)),
    history.log.frame (attached_log_word hit)⟩

variable {D : Finset Query} {x : Env D (2^25)} {o : Fresh D}
    {keep : BitVec 256 → Set D} {locked : Set D}

/-- Both refreshes start the tree walk at the very same state with the same paid count,
saved counter, salt, parsed coordinates, and unmodified history. -/
theorem attached_comparison (ready : Ready entry (extend D ∅ x.1) (2^25 - (n+1)) s)
    (read : Visible entry n (refresh keep n x o) h)
    (fixed : Kept locked (seed entry)) (safe : locked ⊆ keep o.1)
    (hn : n < 2^25) (setup : TargetReads s mark o.1) (history : HistoryReads s fs)
    (slots : (s.getMem 0x18d8).toNat + (k+1) = 26)
    (selected : selectPhys mark fs o.1 = some p) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    let u := prefixHash entry n (refresh (fun _ => locked) n x o)
    ∃ t c, TPrefix image h (Eq t) s [q] 1 (101 + ticks o.1 + c + 424) ∧
      TPrefix image u (Eq t) s [q] 1 (101 + ticks o.1 + c + 424) ∧ c ≤ 322 ∧
      AttachedEntry entry h s t n k o.1 p ∧ AttachedEntry entry u s t n k o.1 p ∧
      HistoryReads t fs := by
  obtain ⟨v, c, pre, cmp, cap, _, out⟩ :=
    history_comparison ready read fixed safe hn setup (fun _ _ => history)
  obtain ⟨t, run, hit⟩ := ready.attached' hn setup.state slots (selectPhys_some selected).1
    (out.paying selected)
  have full := prefix_visible (by decide : 2^25 ≤ 2^64) entry n
    (refresh (fun _ => locked) n x o)
  exact ⟨t, c, pre.append_steps run, cmp.append_steps run, cap,
    rebase hit (read.fresh_index (fun hq => safe (fixed hq)) hn).1,
    rebase hit (full.fresh_index fixed hn).1, attached_history hit history⟩

/-- Read back the two saved salt words and the four digest words. Together with the
selected place these are exactly the arguments of the suffix of the physical job. -/
theorem attached_issued {m : Message} {Out : Type}
    (hit : AttachedEntry entry h s t n k o.1 p)
    (read : Visible entry n (refresh keep n x o) h)
    (fixed : Kept (keep o.1) (seed entry)) (loaded : Uniform2752.Loop.Loaded entry m) (hn : n < 2^25)
    (selected : selectPhys mark fs o.1 = some p)
    (visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    let salt := nonce (baseOf entry h) (2^25) n
    q = msg salt m ∧ h q = o.1 ∧
      t.getMem 0x70000 = BitVec.ofNat 64 salt.val ∧
      t.getMem 0x70008 = BitVec.ofNat 64 (salt.val / 2^64) ∧
      Alias29.Images.Check.Words t o.1 ∧
      issuedOf (jobPhys mark visit) m (baseOf entry h) (2^25) h n fs =
        q :: Uniform2752.Asked.calls h (visit salt o.1 p) := by
  obtain ⟨same, answer⟩ := read.fresh_index fixed hn
  have len : 2^25 ≤ 2^64 := by decide
  have calls := read.issued_refresh fixed loaded len hn (jobPhys mark visit) fs
  rw [show (jobPhys mark visit).select fs o.1 = some p from selected, ← same] at calls
  refine ⟨?_, answer, hit.salt.1, hit.salt.2, hit.digest, calls⟩
  rw [same]
  exact (nonce_index loaded len (extend D ∅ x.1) n hn).symm

#print axioms attached_log_word
#print axioms attached_history
#print axioms attached_comparison
#print axioms attached_issued
end
end Alias29.U2752.SignerLog.Scan
