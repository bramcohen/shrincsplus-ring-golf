import SignLogCapWalkFront2752
import SignLogCapMenuExit2752
import OwnerMenu2752

/-! Complete the charged owner tip, including the early twin match.
The store equations follow SignLogCapMenuComplete2752 without the
successful-list premises. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerTip Scan.Stores WordMem
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Silent Retained)
open Menu.Physical (Halves choice)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable {s t u v entry : MachineState} {p : Word} {f a n : Nat} {q : Hash}

private theorem priceResult (e : Entry s p f a n) (b : Back q s u v p f a n)
    (d : OwnerTip.Done v t p f a n) : Result q s u t p f a n :=
  OwnerMenu.result e b d

#print axioms priceResult

theorem menuPrice (e : Entry s p f a n) (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ u t, Leg q s t 49 (7*n+1838) ∧ u.pc = 0x6f60 ∧
      u.getMem 4320 = entry.getMem 4320 ∧ Halves q entry s u (args s f a n) ∧
      Result q s u t p f a n ∧ CacheOK q entry t ∧ Retained s t ∧ Silent u t := by
  obtain ⟨u,v,pre,pc,pos,halves,back,ok,keep,postMenu⟩ := frontPrice e frozen cache
  obtain ⟨t,post,done⟩ := Installed.finishUnit q e.site e.site.code_at back.toReturned
  have silent : Silent v t := by
    apply Silent.outside
    intro z _ hi
    have start := e.list_lo
    have frame := e.frame_lo
    have room := e.room
    have sep := e.apart
    apply done.frame back.toReturned z
    · rintro rfl
      rw [small (by omega)] at hi
      omega
    · rintro rfl
      rw [small (by omega)] at hi
      omega
    · intro i found eq
      have range := search_found found
      rw [eq,small (by omega)] at hi
      omega
  have cost : OwnerTip.cost v a n ≤ 7*n+9 := cost_bound
  have paid := pre.trans (Leg.steps q post.steps)
  exact ⟨u,t,paid.weaken le_rfl (by omega),pc,pos,halves,priceResult e back done,
    silent.cache ok,keep.trans silent.keep,postMenu.trans silent⟩

#print axioms menuPrice
end Alias29.U2752.Signer.OwnerMenu
