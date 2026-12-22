import Uniform2754ChainLateProofSatCacheTail

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch Sparse
noncomputable section
set_option maxHeartbeats 1600000

def Span (P : ℕ → Prop) (lo hi : ℕ) := ∀ r, lo ≤ r → r < hi → P r

theorem Span.link {P : ℕ → Prop} {lo mid hi : ℕ} (a : Span P lo mid)
    (z : Span P mid hi) : Span P lo hi := by
  intro r hr hx
  rcases lt_or_ge r mid with h|h
  · exact a r hr h
  exact z r h hx

theorem Span.part {P : ℕ → Prop} [inst : DecidablePred P] {lo count : ℕ}
    (h : (List.range count).all (fun j => decide (P (lo+j))) = true) :
    Span P lo (lo+count) := by
  intro r hr hx
  have e := List.all_eq_true.mp h (r-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hr] at e
  exact of_decide_eq_true e

theorem Span.all {P : ℕ → Prop} {hi : ℕ} (h : Span P 0 hi) :
    ∀ r < hi, P r := fun r hr => h r (Nat.zero_le _) hr

def Routing.indexOK (r : Routing) (a : Atlas) (g : ℕ) :=
  let L := 4*(r.total g+1)
  (∀ q < L, r.bank.values (a.store.page r.n) g q = r.site g q) ∧
    r.bank.holes g = _root_.Uniform2754.DirectKernel.missing L (r.site g)

instance (r : Routing) (a : Atlas) : DecidablePred (r.indexOK a) := by
  intro g
  unfold Routing.indexOK
  infer_instance

def Routing.gatherOK (r : Routing) (rows data g : ℕ) :=
  r.word rows g = r.bank.fill r.site data g

instance (r : Routing) (rows data : ℕ) : DecidablePred (r.gatherOK rows data) := by
  intro g
  unfold Routing.gatherOK
  infer_instance

def ChannelRows.Reads (F : ChannelRows) (R : Channels) (bits : ℕ)
    (i : Bool) (k d : ℕ) :=
  2^288 * Blend.rowSum (fun e => Blend.rowSum (F i k d e) (4*(k+d+1))) (d+1) < 2^bits ∧
  ∀ e ≤ d, ∀ q < 4*(k+d+1), R.row k i d e q = F i k d e q

instance (F : ChannelRows) (R : Channels) (bits : ℕ) (i : Bool) (k d : ℕ) :
    Decidable (F.Reads R bits i k d) := by unfold ChannelRows.Reads; infer_instance

def Routing.Linked (r : Routing) (i : Bool) (k d : ℕ) :=
  r.bank.Matches (r.table (fun _ _ _ _ _ => 0) i k) k d (r.address i k d)

instance (r : Routing) (i : Bool) (k d : ℕ) : Decidable (r.Linked i k d) := by
  unfold Routing.Linked
  infer_instance

theorem Routing.wire {r : Routing} {F : ChannelRows} {R : Channels} {i : Bool} {k d : ℕ}
    (idx : r.Linked i k d) (ok : F.Reads R r.bits i k d)
    (base : ChannelRows) (q bits : ℕ) (rows : ℕ → ℕ) :
    ((r.jobs base q).tune F rows bits).Wired R i k d := ⟨idx,ok⟩

#print axioms Routing.wire
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
