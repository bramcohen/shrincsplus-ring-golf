import SignLogCapWalkEdgeScan2752
import SignLogCapWalkRow2752
import SignLogCapChildWindow2752

/-! Part of CERT.8.2.4.5: the owner walk edge at a deep child return
(cut 7d of docs/reduction/Carbon3OwnerWalkLive.md, section 2.4).
`Parent.returnPaid` reaches the parent's partner scan in 6 cycles, paid
by the reserve drop from back (B+42) to scan (B+36). The lazy row of
the parent comes from the store (`Store.lazyRow`).

Hypotheses: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining)
open Signer.Scan.Attached.Route (height)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Returned)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {z tree t₀ u : MachineState} {q : Hash} {mark : Mark} {fs : History Place}
  {i j : Nat} {p : Place} {a : Account} {b : Budget} {r depth step k : Nat} {cur : Word}
  {h : Height}

/-- The lazy row of an internal frame whose supplier holds one draw. -/
theorem Store.lazyRow (store : Store h u a.c) (regs : TreeRegs u) (lo : 2 ≤ r)
    (hi : r < h.count) (ctrl : Control u r step cur) (len : Lengths a r step 1)
    (seen : k ≤ width step) : Lazy.Row u r step k := by
  have top := count_le h
  have one := store.placed.window (i := supplier r step)
    (by unfold supplier; omega) (by unfold supplier; omega)
  have two := store.placed.window (i := peer r step)
    (by unfold peer; omega) (by unfold peer; omega)
  rw [len.draw] at one
  rw [len.other] at two
  have recs := one.records (r := step/2+1) le_rfl
  have f := recs.formed.trans recs.high
  unfold MEMORY_BYTES at f
  have stp : (TopSeek.word u (framePtr r) 24).toNat = step := by
    rw [ctrl.step, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  exact LogHeads.Bucket.Site.ChildInsert.Layout.installedRow lo (by omega) regs.root regs.mode
    ((store.placed.cells r (by omega) (by omega)).inner hi) stp one two seen

theorem kept_one {s t : MachineState} (kept : TopSeek.Kept s t) (r : Nat) : OneWord r s t :=
  fun x _ => congrFun kept.mem x

theorem kept_regs {s t : MachineState} (kept : TopSeek.Kept s t) :
    RegsPreserved (.x1 :: TopSeek.scratch) s t :=
  fun x hx => kept.regs x (fun m => hx (List.mem_cons_of_mem _ m))

theorem edge_back_deep (deep : 2 ≤ r) (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u) (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.back r depth step))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat depth .back) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  obtain ⟨stack, others, pc, x4, _, hi, ctrl, len, inner, _⟩ := cut
  obtain ⟨sw, room⟩ := inner deep
  have top := count_le (height p)
  have row := Store.lazyRow (k := 0) phys.store regs deep hi ctrl len (Nat.zero_le _)
  have link : TopSeek.word u (framePtr (Lazy.source r step)) 20 = framePtr r := by
    have e := (phys.store.placed.cells (supplier r step) (by unfold supplier; omega)
      (by unfold supplier; omega)).parent
    rw [supplier_half] at e
    exact e
  obtain ⟨t, run, at'⟩ := row.toParent.returnPaid pc x4 link
  have kept : TopSeek.Kept u t := at'.toKept
  have ow := kept_one kept 2
  have phys' := phys.cursor le_rfl (by omega) ow phys.valid rfl
  have ret' := ret.cursor (by decide) ow
  have regs' := regs.cursor (by decide) ow (kept_regs kept)
  have bounds := stack.bounds
  obtain ⟨d, rfl⟩ : ∃ d, depth = d+1 := ⟨depth-1, by omega⟩
  have cut' : At (height p) (ownerTree p) (ownerTop p) a t (.scan r d step 0 0) :=
    ⟨stack.move (fun x _ => congrFun kept.mem _) (fun _ _ => rfl) (fun _ _ => rfl),
      fun r' lo' hi' ne => (others r' lo' hi' ne).move (congrFun kept.mem _)
        (fun _ _ => rfl) rfl,
      by rw [at'.pc, Lazy.siteHeight_seek], deep, hi, room,
      ⟨ctrl.move (congrFun kept.mem _), len, sw, Nat.zero_le _⟩, u, row, at'⟩
  have same := ow.sums (by decide) (height p) a
  have pay := spend_plain (n := 6) (y := usage (height p) a t)
    (r' := reserve (height p).value.toNat (d+1) .scan) ok (by rw [same]) (by rw [same])
    (by rw [same]) (by rw [same]; simp only [phi, reserve]; omega)
  refine Edge.step .plain 6 _ pay (by simp [Ticket.fee, Budget.fuel])
    (.steps (o := 0) run (.next (.inr ?_)))
  refine ⟨a, .scan r d step 0 0, phys', ret', ?_, cut', ok_least _ _ _⟩
  simp only [Cut.isOffer, Bool.false_eq_true, if_false]
  exact regs'

#print axioms Store.lazyRow
#print axioms edge_back_deep
end Alias29.U2752.LogCap.OwnerWalk
