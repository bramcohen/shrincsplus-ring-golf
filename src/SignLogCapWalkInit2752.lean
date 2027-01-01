import SignLogCapWalkLive2752
import SignLogCapChildSource2752
import SignLogCapChildOwnerPrepared2752
import SignLogCapChildDebitReadback2752

/-! Initial owner-walk state. See `docs/reduction/OwnerWalkInit2752.md`. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner (Height)
open Signer.Scan.Stores.Owner.LogRows (Ready childLayout sourceFields sourceControlData headZero
  startPad)
open Signer.Scan.Stores.OwnerOffer (count)
open Signer.Scan.Attached.Route (height)
open LogHeads.Bucket.Site (head)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen cacheAtSeek entryAt_agree entryAt_pad)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Source Start tip_inputs)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The entry index can be replaced after resuming an offer. -/
def LivePlus (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : Nat) (p : Place) : Live := fun b u =>
  ∃ entry : MachineState, Signer.Scan.Stores.Menu.Table entry ∧
    (∀ j < 2, Signer.MenuMiss.degree entry j ≤ 7) ∧
    LiveAt z tree h mark fs i j p entry b u

private theorem initialHeads {d : Height} {u : MachineState} {r : Nat} {live : Word → Prop}
    (lo : 2 ≤ r) (cap : (childLayout d).cap r = 12250)
    (zero : ∀ j, j < 64 → u.getMem (LogHeads.slot ((childLayout d).limit r) j) = 0) :
    Heads u (head ((childLayout d).limit r)) live (fun _ => []) (head ((childLayout d).limit r)) := by
  have room := (childLayout d).limit_room lo cap
  refine Heads.clear ?_ (headZero lo cap zero) ?_
  · intro k
    apply accessValid_of_nat <;> rw [(childLayout d).head_nat lo cap] <;>
      (try unfold MEMORY_BYTES) <;> omega
  · intro k m eq
    have same := congrArg BitVec.toNat eq
    rw [(childLayout d).head_nat lo cap, (childLayout d).head_nat lo cap] at same
    exact Fin.ext (by omega)

private theorem initialBudget (d : Height) (u : MachineState)
    (cnt : (count u).toNat = 1150000) (padZero : pad u = 0) :
    OK d.value.toNat (usage d Account.empty u) (reserve d.value.toNat 0 .rootFresh)
      (budget d.value.toNat) := by
  have sums : usage d Account.empty u = ⟨0, 0, 0, 0, 0, 1150000, 0⟩ := by
    simp [usage, Account.empty, twins, cnt, padZero]
  rw [sums]
  cases d <;> decide

theorem live_at_start
    {z tree s t₀ : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place}
    (source : Source z tree h mark fs i j p s)
    (st : Start z tree h mark fs i j p s t₀) :
    LiveAt z tree h mark fs i j p t₀ (budget (height p).value.toNat) t₀ := by
  have cnt : (count t₀).toNat = 1150000 :=
    Signer.Scan.Stores.Owner.LogRows.DebitReadback.credit st.installed
  have padZero : pad t₀ = 0 := startPad st
  obtain ⟨path, heightEq, pathTable⟩ := sourceFields source st
  have offers := (sourceControlData source st).1
  obtain ⟨v, pc, stack, link, pos, ready, run⟩ := st.installed
  have leftCap := (root_caps (height p)).1
  have rightCap := (root_caps (height p)).2
  have seek := st.search.ready
  refine ⟨Account.empty, .rootFresh 0, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, cleared⟩ := ready.clearBanks
    have agree := entryAt_agree t₀ t₀
    have frozen : Frozen t₀ t₀ := fun _ _ => rfl
    refine ⟨Account.valid_empty _, Store.start ready pc run, ?_, ?_,
      (cacheAtSeek seek heightEq h).reentry agree,
      frozen.reentry agree (entryAt_pad t₀ t₀).symm, heightEq⟩
    · exact ⟨_, _, initialHeads (by decide) leftCap
        (fun k hk => cleared.zero k hk _ (.inl rfl))⟩
    · exact ⟨_, _, initialHeads (by decide) rightCap
        (fun k hk => cleared.zero k hk _ (.inr rfl))⟩
  · refine ⟨st.retry, ready.link.trans (link.trans (ownerTree_link p).symm),
      Signer.Scan.PathWire.Header.of_seek seek pathTable, ?_, path, offers, rfl, ?_⟩
    · exact ⟨(t₀.getMem 4368).toNat, by simp [Signer.Scan.HT3.word]⟩
    · rw [padZero]; decide
  · exact ⟨ready.childReady stack pos, ready.seek.ctrl, ready.seek.root, ready.seek.pass⟩
  · have rootInside : 1 < (height p).count := by cases height p <;> decide
    obtain ⟨step, cursor⟩ := ready.emptyCursor (i := 1) (by decide) (by omega)
    have left := (ready.inventory.cells 1 (by decide) (by omega)).inner rootInside
    refine ⟨?_, ready.seek.pc.trans (ownerTree_seek p).symm, ?_, ⟨rfl, rfl⟩⟩
    · intro r lo hi
      obtain ⟨stepZero, cursorZero⟩ := ready.emptyCursor (i := r) (by omega) (by omega)
      exact .inl ⟨0, ⟨stepZero, cursorZero⟩, ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨⟨LogHeads.FreshDraw.owner_root_valid, by decide, ready.seek.root,
        ready.seek.pass, left, congrArg BitVec.toNat step⟩, ready.seek.node, cursor⟩
  · exact initialBudget (height p) t₀ cnt padZero

theorem live_at_initial_and_budget_hook
    {z tree s t₀ : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place}
    (source : Source z tree h mark fs i j p s)
    (st : Start z tree h mark fs i j p s t₀) :
    LivePlus z tree h mark fs i j p (budget (height p).value.toNat) t₀ := by
  obtain ⟨table, degree, _⟩ := tip_inputs st.search
  exact ⟨t₀, table, degree, live_at_start source st⟩

#print axioms live_at_start
#print axioms live_at_initial_and_budget_hook
end Alias29.U2752.LogCap.OwnerWalk
