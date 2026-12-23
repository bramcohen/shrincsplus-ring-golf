import Uniform2754ChainThreeShell
import Uniform2754ChainThreeLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

theorem mixBit (r : Ticket) (u z : Tape k) (d : ℕ) :
    centerBit j s r (mix j s u z) d = centerBit j s r z d := by
  unfold centerBit
  split
  · rfl
  split
  · simp only [mix,if_neg (show ¬j.val+1+d < j.val+1+Ordinary2754.Triple.near s by omega)]
  rfl

theorem mixCenter (r : Ticket) (u z : Tape k) (d : ℕ) :
    center j s r (mix j s u z) d = center j s r z d := by
  induction d with
  | zero => rfl
  | succ d h => rw [center,center,h,mixBit]

theorem mixDigit (u z : Tape k) (e : ℕ) :
    Paths.ordinary (mix j s u z).2.1 (j.val+e) = Paths.ordinary z.2.1 (j.val+e) := by
  simp only [Paths.ordinary,mix,if_neg (show ¬(j.val+e)/4 < j.val/4 by omega)]

theorem swapTest (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket) (z : Tape k) :
    test j (s,g) (swapPrefix j s (g 2) (a,z)).1 r (swapPrefix j s (g 2) (a,z)).2 =
    test j (s,g) a r z := by
  simp only [swapPrefix,replaceTest]
  funext e
  simp only [test,mixBit,mixCenter,mixDigit]

private theorem changeBill (F : Bucket n → Ticket → Tape k × Tape k → ℚ) :
    bill k F = Load.unitCap k * avg (fun r => avg (fun a => avg (fun x =>
      avg (fun y => F a r (x,y))))) := by
  unfold bill
  rw [avgTimes,Paired.swapAvg (fun a r => avg (F a r))]
  apply congrArg (Load.unitCap k * ·)
  apply congrArg avg
  funext r
  apply congrArg avg
  funext a
  exact avgProd (F a r)

theorem freshBill (g : Fin 3 ↪ Fin n) (F : Bucket n → Ticket → Tape k × Tape k → ℚ) :
    bill k (fun a r p =>
      let w := swapPrefix j s (g 2) (a,p.1)
      F w.1 r (w.2,p.2)) = bill k F := by
  rw [changeBill,changeBill]
  apply congrArg (Load.unitCap k * ·)
  apply congrArg avg
  funext r
  let G := fun w : Bucket n × Tape k => avg (fun y => F w.1 r (w.2,y))
  have h := avgCongr (swapPrefixInv (k:=k) j s (g 2)).toPerm G
  rw [avgProd G, avgProd] at h
  exact h.symm

#print axioms freshBill
#print axioms swapTest

theorem kept (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (p : Tape k × Tape k) (h : pins j.val k (recover j hj g s a r p) r (s,g)) :
    initial j s g k (swapPrefix j s (g 2) (a,p.1)).1 r := by
  let v := route (cut j s hj) k ((firstFrame k r j.val).turnBit true)
  obtain ⟨⟨x,y⟩,rfl⟩ := v.surjective p
  change pins j.val k (Function.update a (g 2) (v.symm (v (x,y))).1) r (s,g) at h
  rw [Equiv.symm_apply_apply] at h
  exact initialRoute hj g a r x y h

#print axioms kept

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
