import OwnerMenuCall2752
import SignLogSaltParse2752
import SignLogAppend2752

/-! The owner tip sites have identical instructions on the failure-log
image. Surround a traced menu call with its setup and the search for the
first matching older value. Neither surrounding segment issues a HASH. -/
namespace Alias29.U2752.SignerLog.OwnerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip (Ready Calling Returned Done cost lookup read byte)
open Signer.OwnerMenu (Site)
open SignLoop.Counter (TPrefix)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

variable {s t u v : MachineState} {p : Word} {f a n : Nat}

theorem installed (site : Site p) : CodeAt image p Signer.OwnerTip.code := by
  rcases site with rfl|rfl|rfl <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem prepare (site : Site p) (pc : s.pc = p) (r : Ready s f a n) :
    ∃ t, Steps image s 7 7 t ∧ Calling s t p f a n :=
  Signer.OwnerTip.prepare (installed site) pc r

theorem finish (site : Site p) (r : Returned u p f a n) :
    ∃ v, Steps image u (cost u a n) (cost u a n) v ∧ Done u v p f a n :=
  Signer.OwnerTip.finish (installed site) r

/-- All stores after the menu return are at the frame or in the list.
In particular the older match, if present, is inside the list. -/
theorem below (r : Returned u p f a n) (d : Done u v p f a n)
    (q : Word) (lo : q.toNat < f) : v.getMem q = u.getMem q := by
  have sep := r.apart
  have hi := r.room
  have away (x : Nat) (hx : f ≤ x) (ok : x < 2^64) : q ≠ Signer.OwnerTip.w x := by
    rintro rfl
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok] at lo
    omega
  apply d.frame r q (away _ le_rfl (by omega)) (away _ (by omega) (by omega))
  intro i e
  obtain ⟨ll,hh,_⟩ := Signer.OwnerTip.search_found e
  exact away _ (by omega) (by omega)

theorem log {fs : History Place} (r : Returned u p f a n) (d : Done u v p f a n)
    (lo : 0x101000 ≤ f) (saved : Keys.LogInv fs u) : Keys.LogInv fs v := by
  apply saved.frame
  intro i hi
  apply below r d
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

/-- The menu supplies the trace, returns to its saved link and restores
the frame and cursors. No bound on the number of calls is assumed. -/
theorem around {h : Hash} {tr : List Query} {b o : Nat} (site : Site p)
    (pc : s.pc = p) (r : Ready s f a n)
    (body : ∀ t, Steps image s 7 7 t → Calling s t p f a n → ∃ u,
      TPrefix image h (Eq u) t tr b o ∧ u.pc = t.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x4 = t.getReg .x4 ∧ u.getReg .x8 = t.getReg .x8 ∧
      u.getReg .x9 = t.getReg .x9) :
    ∃ u v, TPrefix image h (Eq v) s tr b (7 + (o + cost u a n)) ∧
      7 + cost u a n ≤ 7*n + 16 ∧ Returned u p f a n ∧ Done u v p f a n ∧
      read v (f+4) = a+32*n+32 ∧ read v (a+32*n+24) = byte u ∧
      read v (a+32*n+28) = (if (lookup u a n).found.isSome then 1 else 0) := by
  obtain ⟨t,pre,c⟩ := prepare site pc r
  obtain ⟨u,trace,link,frame,dst,start⟩ := body t pre c
  have back := c.returned r link site.even frame dst start
  obtain ⟨v,tail,d⟩ := finish site back
  have bound : cost u a n ≤ 7*n + 9 := Signer.OwnerTip.cost_bound
  exact ⟨u,v,.steps pre (trace.append_steps tail),by omega,back,d,d.last back,d.new back⟩

#print axioms prepare
#print axioms finish
#print axioms log
#print axioms around
end Alias29.U2752.SignerLog.OwnerDraw
