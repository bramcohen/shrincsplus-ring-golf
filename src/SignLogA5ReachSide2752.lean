import SignLogA5ReachRoute2752

/-! Bound each side from its test through the pointer advance. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores (Cached Menu)
open Cached (Args Valid ptr Side WalkRegs)
open Signer (MenuMiss)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot halfAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}


section
variable {j : ℕ}
private theorem payFinish {a : MachineState} {n : ℕ} (q : Hash) (hi : j < 2)
    (pre : Steps image s 12 15 a) (test : Probe.Tested g j s a)
    (path : Meter q p a u n 24 54) (arr : Arrived g j a u) :
    ∃ t, Meter q p s t (12+n+4) 24 57 ∧ Advanced g j s t ∧ t.mem = u.mem := by
  obtain ⟨t,steps,pc,c,m,w⟩ := Probe.advanceSide arr.pc arr.side hi
  have first := Meter.steps q p pre (by rw [test.pc,Probe.target]; split <;> decide)
  have last := Meter.steps q p steps (by rw [pc]; split <;> decide)
  exact ⟨t,Meter.trans (Meter.trans first path) last,
    ⟨pc,c,⟨a,test.write,fun z hz => (congrFun m z).trans (arr.frame z hz)⟩,
      w.trans (arr.regs.trans test.regs)⟩,m⟩
end

theorem paySide (q : Hash) (valid : Valid g) (owner : g.owner.toNat = o.val)
    (data : MenuData h s t) (cache : Paired L s t) (size : Menu.Bounds g s)
    (la : OfferAt p s) (lb : OfferAt p t) (i : Fin 2)
    (pc : s.pc = 0x6e00) (pc' : t.pc = 0x6e00) (l : Side g i.val s) (r : Side g i.val t) :
    ∃ u v n M, Meter q p s u n 24 57 ∧ Meter q p t v n 24 57 ∧
      Paired M u v ∧ L ⊆ M ∧ n + credit M ≤ 88 + credit L ∧
      Advanced g i.val s u ∧ Advanced g i.val t v ∧
      ∃ k, halfSlot o i k ∈ M ∧ ptr g s i.val = addrOf (halfSlot o i k) ∧
        ptr g t i.val = addrOf (halfSlot o i k) := by
  let k : Fin 25 := ⟨_,size.half_index i.val i.isLt⟩
  have key : (s.getByte (g.table i.val)).toNat = k.val := rfl
  obtain ⟨a,pre,x⟩ := Probe.test pc valid l i.isLt
  obtain ⟨b,pre',y⟩ := Probe.test pc' valid r i.isLt
  obtain ⟨u,v,n,M,left,right,pair,sub,live,cost,ra,rb⟩ :=
    payRoute (i := i) q valid owner data cache x y key size la lb
  obtain ⟨u',one,out,mem⟩ := payFinish q i.isLt pre x left ra
  obtain ⟨v',two,out',mem'⟩ := payFinish q i.isLt pre' y right rb
  have post := pair.move (Cache.Keep.region M (t := u') (fun z _ _ => congrFun mem z))
    (Cache.Keep.region M (t := v') (fun z _ _ => congrFun mem' z))
  exact ⟨u',v',_,M,one,two,post,sub,by omega,out,out',k,live,location (i := i) (k := k) valid owner key,
    location (i := i) (k := k) valid owner (by rw [(commonHalf data.high valid i.isLt).1,key])⟩

#print axioms payFinish
#print axioms paySide
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
