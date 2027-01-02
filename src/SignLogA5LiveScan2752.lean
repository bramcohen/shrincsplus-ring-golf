import SignLogA5LiveTip2752

/-! See SignLogA5LiveRows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open Uniform2752.Digest (Place)
variable {p : Option ℕ}

def Unchanged (s u : MachineState) :=
  ∀ z : Word, (0x80000 ≤ z.toNat ∧ z.toNat < 0x100000) ∨ 0x103000 ≤ z.toNat → u.getMem z = s.getMem z

theorem Layout.cursor (a : Layout h A c s) (lo : 1 ≤ j) (hi : j < h.count)
    (out : Deep.Outcome h s u j n k p) : Layout h A c u := by
  have := Stores.Owner.Heap.width h
  have update := out.change
  refine ⟨a.inv.same lo (by omega) (fun z hz => update.mem z hz),?_⟩
  intro i low high
  have e := update.first (by omega) (i := i) (by omega)
  exact (congrArg BitVec.toNat e).trans (a.start i low high)

theorem Layout.same (a : Layout h A c s) (mem : u.mem = s.mem) : Layout h A c u :=
  ⟨a.inv.kept mem,fun i lo hi => by
    rw [← a.start i lo hi,beginAt,beginAt,TopSeek.first,TopSeek.first,MachineState.getMem,
      MachineState.getMem,mem]⟩

theorem Book.transport (a : Book A c L s t) (l : Layout h A c u) (r : Layout h A c v)
    (one : Unchanged s u) (two : Unchanged t v) : Book A c L u v := by
  have left : Cache.Keep L s u := Cache.Keep.region L (fun z lo hi => one z (.inl ⟨lo,hi⟩))
  have right : Cache.Keep L t v := Cache.Keep.region L (fun z lo hi => two z (.inl ⟨lo,hi⟩))
  refine ⟨l,r,a.cache.move left right,?_⟩
  intro j lo hi i lt
  obtain ⟨al,min,_,lim⟩ := a.left.span lo hi lt
  refine (a.rows j lo hi i lt).move al lim (fun _ => le_rfl) (fun _ hx => hx) ?_ ?_
  · intro k hk
    apply one
    rw [small (by omega)]
    omega
  · intro k hk
    apply two
    rw [small (by omega)]
    omega

theorem Book.same (a : Book A c L s t) (l : u.mem = s.mem) (r : v.mem = t.mem) :
    Book A c L u v :=
  a.transport (a.left.same l) (a.right.same r) (fun z _ => congrFun l z) (fun z _ => congrFun r z)

theorem Book.scan (a : Book A c L s t) (lo : 1 ≤ j) (hi : j < h.count)
    (l : Deep.Outcome h s u j n k p) (r : Deep.Outcome h t v j n k p) :
    Book A c L u v := by
  have := Stores.Owner.Heap.width h
  exact a.transport (a.left.cursor lo hi l) (a.right.cursor lo hi r)
    (fun z hz => l.change.outside (by omega) z (by omega)) (fun z hz => r.change.outside (by omega) z (by omega))

theorem Book.fresh (a : Book A c L s t) (q : Hash) (dest : Place)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (l : Deep.Ready h s j n) (r : Deep.Ready h t j n) :
    ∃ u v p, OwnerWalk q dest s t u v (19+Deep.price n 0 p) ∧ Dry q s u (19+Deep.price n 0 p) ∧ Book A c L u v ∧
      Deep.Plan s j n 0 p ∧ Deep.Outcome h s u j n 0 p ∧ Deep.Outcome h t v j n 0 p := by
  obtain ⟨u,v,p,walk,dry,plan,x,y⟩ := Deep.freshPair q dest l r lo (a.agree (by omega) hi draw 0)
  exact ⟨u,v,p,walk,dry,a.scan (by omega) hi x y,plan,x,y⟩

theorem Book.suspended (a : Book A c L s t) (q : Hash) (dest : Place)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (l : Deep.Pending h s j n k) (r : Deep.Pending h t j n k) :
    ∃ u v p, OwnerWalk q dest s t u v (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests j+22+Deep.price n k p) ∧
      Dry q s u (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests j+22+Deep.price n k p) ∧ Book A c L u v ∧
      Deep.Plan s j n k p ∧ Deep.Outcome h s u j n k p ∧ Deep.Outcome h t v j n k p := by
  obtain ⟨u,v,p,walk,dry,plan,x,y⟩ := Deep.pendingPair q dest l r lo (a.agree (by omega) hi draw k)
  exact ⟨u,v,p,walk,dry,a.scan (by omega) hi x y,plan,x,y⟩

#print axioms Layout.cursor
#print axioms Layout.same
#print axioms Book.transport
#print axioms Book.same
#print axioms Book.scan
#print axioms Book.fresh
#print axioms Book.suspended
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
