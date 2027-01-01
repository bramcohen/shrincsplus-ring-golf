import Uniform2752NonceTrackedHalfChain
import SignLogA5Half2752

/-! NonceTrackedSides2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (listedAt)
open Cache (Slot Paired Meta addrOf halfSlot quarterSlot halfAddr quarterAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

private theorem finishedHalf {a b c : ℕ} (first : Begin a b c s t)
    (holds : Hold a b t u) (last : u.pc = 0x6f50)
    (points : Points a b c u (left s a b c) (right s a b c))
    (flag : u.getMem (half a b c+56) = 131) : Filled a b c s u := by
  have m := first.frame.trans holds.mem
  refine ⟨last,?_,m.frame,m,holds.head.trans first.live.head,holds.pad.trans first.live.pad,points,flag⟩
  intro z hz
  exact (holds.reg z (fun h => hz (List.mem_cons_of_mem _ h))).trans (first.regs z hz)

theorem fillBothTracked (q : Hash) {g : Hash} (data : TrackedSide q g p o i k L s t) (cache : Paired L s t)
    (cold : halfSlot o i k ∉ L) (a : Input o.val i.val k.val s) (b : Input o.val i.val k.val t)
    (pcA : s.pc = 0x6e30) (pcB : t.pc = 0x6e30)
    (keyA : s.getReg .x8 = w k.val) (keyB : t.getReg .x8 = w k.val)
    (localA : OfferAt p s) (localB : OfferAt p t)
    (hn : ∀ j < 2, nonce s k.val j < 5) (hd : ∀ j < 2, degree s j ≤ 7) :
    ∃ u v len, ∃ (M : Finset (Slot h)), good q ownerStop (.leaf p) s u len ∧ GoodAt p g (fun z : Slot h => z ∈ M) t v len ∧
      Paired M u v ∧ Cache.Growth q p L M s u ∧ L ⊆ M ∧ halfSlot o i k ∈ M ∧ len + credit M ≤ 72 + credit L ∧
      Filled o.val i.val k.val s u ∧ Filled o.val i.val k.val t v := by
  obtain ⟨x,pre,A⟩ := beginRun q p pcA a keyA
  obtain ⟨y,pre',B⟩ := beginRun g p pcB b keyB
  have stage := cache.move (A.cache L) (B.cache L)
  have g0 : Cache.Growth q p L L s x :=
    Cache.Growth.stay (QuarterPath.copy A.frame a.ho) (A.cache L).body
  have same := data.move (QuarterPath.copy A.frame a.ho) (QuarterPath.copy B.frame b.ho) g0
  have tag := Chain.header localA
  have equal : header t = header s := BitVec.eq_of_toNat_eq ((Chain.header localB).trans tag.symm)
  have rb := B.live
  rw [equal] at rb
  let m : Fin 5 := ⟨nonce s k.val 0,hn 0 (by decide)⟩
  let n : Fin 5 := ⟨nonce s k.val 1,hn 1 (by decide)⟩
  obtain ⟨c,d,len,N,one,two,mid,g1,sub,hl,hr,free,cost,pcC,pcD,hc,he,lc,ld⟩ :=
    linkBothTracked (l := m) (r := n) q tag same stage cold A.live rb A.pcAt B.pcAt
      (A.frame.nonce_eq a.ho a.hk (by decide)) (A.frame.nonce_eq a.ho a.hk (by decide))
      (by rw [A.frame.degree_eq]; exact hd 1 (by decide))
  have next := same.move (QuarterPath.copy hc.mem a.ho) (QuarterPath.copy he.mem a.ho) g1
  obtain ⟨u,v,post,post',cert,g2,pu,pv,hu,hv,lu,lv,fu,fv⟩ :=
    completeTracked q tag next mid free (A.live.keep hc) (rb.keep he) pcC pcD
      (by rw [hc.mem.degree_eq,A.frame.degree_eq]; exact hd 0 (by decide)) hl hr lc ld
      ((hc.mem.nonce_eq a.ho a.hk (by decide : 0 < 2)).trans
        (A.frame.nonce_eq a.ho a.hk (by decide : 0 < 2)))
      ((hc.mem.nonce_eq a.ho a.hk (by decide : 1 < 2)).trans
        (A.frame.nonce_eq a.ho a.hk (by decide : 1 < 2)))
  have price := Cache.consume free
  refine ⟨u,v,9+len+254,insert (halfSlot o i k) N,
    goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ pre.goodPath one) post,
    GoodAt.trans (GoodAt.trans (GoodAt.noCalls pre')
      (two.mono (fun _ hz => Finset.mem_insert.mpr (.inr hz)))) post',
    cert,(g0.trans g1).trans g2,fun _ hx => Finset.mem_insert.mpr (.inr (sub hx)),Finset.mem_insert_self _ _,by omega,
    finishedHalf A (hc.trans hu) pu lu fu,finishedHalf B (he.trans hv) pv ?_ fv⟩
  rw [left,right,commonNonce data.high k.isLt (show 0 < 2 by decide),
    commonNonce data.high k.isLt (show 1 < 2 by decide)]
  exact lv

#print axioms finishedHalf
#print axioms fillBothTracked
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
