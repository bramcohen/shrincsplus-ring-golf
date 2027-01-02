import SignLogA5DeepDispatch2752

/-! See SignLogA5DeepRow2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores (atByte)
open Stores.Owner (Height framePtr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {s t u v : MachineState} {j n k i r : Nat}

open Stores.Owner.Heap (Active)
open Uniform2752.Digest (Place)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy (count equal missed)
variable {p : Option ℕ} {c : ℕ → ℕ}

def Agree (s t : MachineState) (j n k : ℕ) :=
  ∀ i, k+i < count n → (equal s j n (k+i) ↔ equal t j n (k+i))

theorem Plan.move (a : Plan s j n k p) (eq : Agree s t j n k) : Plan t j n k p := by
  cases p with
  | none =>
    change missed s j n k (count n-k) at a
    exact fun i hi same => a i hi ((eq i (by omega)).mpr same)
  | some r =>
    change k+r < count n ∧ missed s j n k r ∧ equal s j n (k+r) at a
    have := a.1
    exact ⟨a.1,fun i hi same => a.2.1 i hi ((eq i (by omega)).mpr same),(eq r a.1).mp a.2.2⟩

theorem Outcome.change (a : Outcome h s u j n k p) : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Change (linked h s) u j := by
  cases p with
  | none => exact (show Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (linked h s) u j n k from a).toChange
  | some i => exact (show Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Hit h (linked h s) u j n k i from a).toChange

theorem Outcome.active (a : Outcome h s u j n k p) (inv : Active h s c)
    (lo : 1 ≤ j) (hi : j < h.count) : Active h u c := by
  have base : Active h (linked h s) c :=
    ⟨inv.toInventory.kept rfl,inv.base,inv.root,inv.pass,
      inv.ports.mode,inv.ports.src,inv.ports.bytes,inv.ports.dst,inv.ports.radix⟩
  exact base.changed lo (by omega) a.change

theorem Outcome.stable (a : Outcome h s u j n k p) (hi : j < 128) : StableWords s u := by
  have same (x : Word) (hx : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) :
      u.getMem x = s.getMem x := a.change.outside hi x hx
  exact ⟨fun x hx => same x (by unfold LogCap.OwnerPass.ownerRegion at hx; omega),
    same _ (by decide),same _ (by decide),same _ (by decide)⟩

theorem Outcome.result (a : Outcome h s u j n k p) :
    Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Result h (linked h s) u j n k (price n k p) := by
  cases p with
  | none => exact .inl ⟨rfl,a⟩
  | some i => exact .inr ⟨i,rfl,a⟩

theorem Outcome.dest (a : Outcome h s u j n k p) :
    u.pc = if p.isSome then loc h.seek 90 else h.seek := by
  cases p with
  | none => exact (show Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (linked h s) u j n k from a).pc
  | some i => exact (show Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Hit h (linked h s) u j n k i from a).pc

theorem pairDry (q : Hash) (d : Place) {len : ℕ} (hi : j < 128)
    (l : Steps image s len len u) (r : Steps image t len len v)
    (x : Outcome h s u j n k p) (y : Outcome h t v j n k p) :
    OwnerWalk q d s t u v len ∧ Dry q s u len := by
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    rw [x.dest]
    split <;> cases h <;> decide
  exact ⟨OwnerWalk.ordinary q d (x.stable hi) (y.stable hi) l r le_rfl le_rfl outside
    (y.dest.trans x.dest.symm),drySteps (Issue.OwnerExit.stopped q l outside) l⟩

theorem pair (q : Hash) (d : Place) {len : ℕ} (hi : j < 128)
    (l : Steps image s len len u) (r : Steps image t len len v)
    (x : Outcome h s u j n k p) (y : Outcome h t v j n k p) :
    OwnerWalk q d s t u v len :=
  (pairDry q d hi l r x y).1

structure Ready (h : Height) (s : MachineState) (j n : ℕ) : Prop where
  row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n 0
  pc : s.pc = loc h.seek 18
  child : s.getReg .x4 = framePtr (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.source j n)
  link : word s (framePtr (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.source j n)) 20 = framePtr j

theorem freshPair (q : Hash) (d : Place) (l : Ready h s j n) (r : Ready h t j n)
    (deep : 1 < j) (same : Agree s t j n 0) :
    ∃ u v p, OwnerWalk q d s t u v (19+price n 0 p) ∧ Dry q s u (19+price n 0 p) ∧ Plan s j n 0 p ∧
      Outcome h s u j n 0 p ∧ Outcome h t v j n 0 p := by
  obtain ⟨p,plan⟩ := choose s j n 0
  obtain ⟨u,a,x⟩ := fresh l.row deep l.pc l.child l.link plan
  obtain ⟨v,b,y⟩ := fresh r.row deep r.pc r.child r.link (plan.move same)
  obtain ⟨walk,dry⟩ := pairDry q d (by have := l.row.high; omega) a b x y
  exact ⟨u,v,p,walk,dry,plan,x,y⟩

structure Pending (h : Height) (s : MachineState) (j n k : ℕ) : Prop where
  row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k
  pc : s.pc = h.seek
  ptr : s.getReg .x4 = framePtr j
  room : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.openAt s j
  saved : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k

theorem pendingPair (q : Hash) (d : Place) (l : Pending h s j n k) (r : Pending h t j n k)
    (deep : 1 < j) (same : Agree s t j n k) :
    ∃ u v p, OwnerWalk q d s t u v (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests j+22+price n k p) ∧ Dry q s u (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests j+22+price n k p) ∧ Plan s j n k p ∧
      Outcome h s u j n k p ∧ Outcome h t v j n k p := by
  obtain ⟨p,plan⟩ := choose s j n k
  obtain ⟨u,a,x⟩ := suspended l.row deep l.pc l.ptr l.room l.saved plan
  obtain ⟨v,b,y⟩ := suspended r.row deep r.pc r.ptr r.room r.saved (plan.move same)
  obtain ⟨walk,dry⟩ := pairDry q d (by have := l.row.high; omega) a b x y
  exact ⟨u,v,p,walk,dry,plan,x,y⟩

#print axioms Plan.move
#print axioms Outcome.change
#print axioms Outcome.active
#print axioms Outcome.stable
#print axioms Outcome.result
#print axioms Outcome.dest
#print axioms pair
#print axioms freshPair
#print axioms pendingPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
