import Uniform2752NonceMixedTrace
import Uniform2752NonceRankFill

/-! NonceMixedPackets2752. Address each actual chain query before hashing. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring widen unary half)
open Physical (packed)
open _root_.Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open _root_.Alias29.U2752.Signer.MenuChain (load initial)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (GoodAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Slot Fill)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
set_option exponentiation.threshold 5000

variable {p : P} {o : Owner p} {t : Fin 6} {i : Rank p t} {f : Fill} {g : Hash}

theorem rankPacket (a : AtRank g (Ordered.canonical p) o t i f)
    (e : ℕ) (he : e ≤ 7) :
    ∃ k, f.input g e = ringQuery
      (Ordered.dependency (vectorAt p (Ordered.canonical p) g) o t i k) := by
  let H := fun j : Ring => g (ringQuery j)
  let v := fun j => H (packets p (Ordered.canonical p) j)
  by_cases top : e = 7
  · subst e
    refine ⟨none,?_⟩
    unfold AtRank at a
    by_cases ht : t.val < 2
    · rw [dif_pos ht] at a
      obtain ⟨site,nonce,child,each,left,right⟩ := a
      have tip (b : Bool) : (child b).label g 0 = wireLabel (endValue o H v ht i b) :=
        throughFill g H (child b) p 1 (siteIndex p (branchSite o ht b))
          (machineAligned (fun _ => rfl) (each b).site) _
          (startAt (q := g) (H := H) (v := v) (fun _ => rfl) (fun _ => rfl) (each b)) 7 le_rfl
      have small : f.right.hi.toNat < 2 := right.symm ▸ highBound g (child true)
      rw [pairAddress site 0 nonce small,left,right]
      simp only [Ordered.dependency,dif_pos ht,vectorAt,tipValue,joinPacket]
      rw [← tip false,← tip true]
      rfl
    · rw [dif_neg ht] at a
      rw [pairAddress a.site (cell o (Nat.le_of_not_lt ht) i).2 a.nonce a.small,a.left,a.right]
      simp only [Ordered.dependency,dif_neg ht] <;> rfl
  · let k : Fin 7 := ⟨6-e,by omega⟩
    let d : Fin 8 := ⟨k.val,by omega⟩
    refine ⟨some k,?_⟩
    have val : f.label g (7-d.val) =
        wireLabel (vectorAt p (Ordered.canonical p) g o t d i) :=
      atRankValue (H := H) (v := v) (fun _ => rfl) (fun _ => rfl) a d
    rw [show 7-d.val = e+1 by simp only [d,k]; omega] at val
    have deg : (⟨e,by omega⟩ : Fin 7) = ⟨6-k.val,by omega⟩ :=
      Fin.ext (by simp only [k]; omega)
    unfold AtRank at a
    by_cases ht : t.val < 2
    · rw [dif_pos ht] at a
      rw [unaryAddress a.1 e (by omega),val,deg,Ordered.dependency,dif_pos ht]
      rfl
    · rw [dif_neg ht] at a
      rw [unaryAddress a.site e (by omega),val,deg,Ordered.dependency,dif_neg ht]
      rfl

private theorem remainingInput (f : Fill) (g : Hash) (n : ℕ) (le : n ≤ 7) (q : Query)
    (mem : q ∈ _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.remaining g f.header f.base n (f.node g n)) :
    ∃ e, e ≤ 7 ∧ q = f.input g e := by
  induction n with
  | zero => simp [_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.remaining] at mem
  | succ n ih =>
    rw [_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.remaining,List.mem_cons,← Fill.node_next g f (by omega : n < 7)] at mem
    rcases mem with eq|tail
    · exact ⟨n,by omega,by rw [Fill.input,if_neg (by omega : n ≠ 7)]; exact eq⟩
    · exact ih (by omega) tail

def InsertCalls {p : P} {h : Height} (g : Hash) (z : Slot h)
    (xs : List Query) : Prop :=
  ∀ q ∈ xs, ∃ (o : Owner p) t i k, Birth o t i z ∧
    q = ringQuery (Ordered.dependency (vectorAt p (Ordered.canonical p) g) o t i k)

theorem insertCalls {h : Height} {z : Slot h} {s : MachineState}
    (a : AtRank g (Ordered.canonical p) o t i f) (born : Birth o t i z)
    (left : load s (s.getReg .x6) = f.left) (right : load s (s.getReg .x7) = f.right) :
    InsertCalls (p := p) g z (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.requests g s f.header f.base f.nonce) := by
  intro q mem
  have existsInput : ∃ e, e ≤ 7 ∧ q = f.input g e := by
    rw [_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.requests,List.mem_cons,initial,left,right] at mem
    rcases mem with eq|tail
    · exact ⟨7,le_rfl,by rw [Fill.input,if_pos rfl]; exact eq⟩
    · apply remainingInput f g 7 le_rfl q
      rw [Fill.node_top]
      exact tail
  obtain ⟨e,le,eq⟩ := existsInput
  obtain ⟨k,addr⟩ := rankPacket a e le
  exact ⟨o,t,i,k,born,eq.trans addr⟩

theorem listedAt {h : Height} {K : Slot h → Prop} {z : Slot h} {s u : MachineState}
    {xs : List Query} {n : ℕ} (calls : InsertCalls (p := p) g z xs) (live : K z)
    (path : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed p g s u n xs) : GoodAt p g K s u n := by
  refine ⟨path.1,_,path.2.1,?_⟩
  intro q mem
  obtain ⟨o,t,i,k,born,eq⟩ := calls q mem
  exact ⟨(path.2.2 q mem).1,.inr ⟨o,t,i,k,z,born,live,eq⟩⟩

#print axioms insertCalls
#print axioms rankPacket
#print axioms remainingInput
#print axioms listedAt
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
