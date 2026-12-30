import SignLogA5LinkCommit2752
import SignLogRetainedOwner2752

/-! See SignLogRetainedOwner2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open Stores.Owner.Heap (Drawn baseAt)
open Signer (OwnerMenu OwnerTip)
open OwnerMatched (request)
variable {p : Place} {oracle : Hash} {v a z : MachineState} {m n r : ℕ}

theorem Linked.retains {q : Word} {x : BitVec 32}
    (l : Linked h s u j q x) (term : Terminal h A c s j q) :
    Retains h A (bump c j 1) (bump c j 1) s u := by
  have := term.child
  have size : 3 < h.count := by cases h <;> decide
  have lay := term.layout.grow (by omega) (by omega) term.room l.update
  refine ⟨fun _ => le_rfl,?_⟩
  intro k lo hi i lt
  obtain ⟨al,min,_,max⟩ := lay.span lo hi lt
  have gap := term.clear lo hi lt
  have before := l.written.before min max al term.align gap
  refine ⟨l.written.full min max gap 0 (.inl rfl),l.written.full min max gap 8 (.inr rfl),
    congrArg BitVec.toNat (before 24 (by decide) (by decide)),?_⟩
  intro e he
  rw [Nat.add_assoc]
  exact before _ (by omega) (by omega)

theorem Pending.retains {reply : BitVec 256} (d : Pending h A c j s u reply)
    (space : Spacing h s) : Retains h A c (bump c j 1) s u := by
  refine ⟨fun k => by unfold bump; split <;> omega,?_⟩
  intro k lo hi i lt
  obtain ⟨al,_,_,lim⟩ := d.layout.span lo hi lt
  exact RowCopy.kept (d.prior space lo hi lt) al lim

variable {x : Paid} {L : Finset (Cache.Slot h)}

theorem Origins.indexed (o : Origins x h A c L s) (f : Fixed h x.p s)
    (root : TopSeek.word s (framePtr 1) 12 = Uniform2752.JoinLabel.divisor 128)
    (row : MatchedRow h A c a s j n k r) (draw : Drawn c j n)
    (write : ∃ stage q val, Pending h A c j s stage (x.h (request s)) ∧
      Terminal h A c stage j q ∧ Linked h stage u j q val) :
    Origins x h A (bump c j 1) L u := by
  obtain ⟨v,q,val,d,term,l⟩ := write
  have last := l.retains term
  have keep := (d.retains row.space).trans last
  have := d.child
  have size : 3 < h.count := by cases h <;> decide
  have table := d.layout.childTable d.ptr d.child d.room root
  have fresh : c j < bump c j 1 j := by rw [bump,if_pos rfl]; omega
  have lc : Cache.Keep L v u := Cache.Keep.region L (fun z _ lt => l.staticWords z (by omega))
  have g : Cache.Growth x.h x.p L L s v := .stay d.copy (d.cache L).body
  have next := g.trans (Cache.Growth.stay l.copy lc.body)
  apply o.push next
  exact Ledger.insert (o.remap next) keep ⟨c,s,rfl,rfl,keep,.inl
    ⟨by omega,by omega,f,a,n,k,r,128,v,row,draw,table,d.position.1,d.fields.1,
      last.copy j (by omega) (by omega) _ fresh⟩⟩

#print axioms Linked.retains
#print axioms Pending.retains
#print axioms Origins.indexed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
