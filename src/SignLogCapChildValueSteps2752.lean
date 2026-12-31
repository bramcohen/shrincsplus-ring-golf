import SignLogCapChildValueList2752

/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {Q V : Type} {e : Atom ↪ Q} {z : Q → Ans} {s : Shape} {m n : Nat}

open PairOrder (atPair)
variable {f g : Nat → Endpoint}

theorem single (e : Fin 5 ↪ Q) (z : Q → Ans) :
    Gives ((Kit.single 5 menuDec menu_low).build e).tree z 5
      (fun i => menuDec (z (e ⟨i%5,by omega⟩))) := by
  intro xs hit
  obtain ⟨rfl,_⟩ := (TreeModel.singleTip_evalPhys_eq_some 5 e menuDec menu_low z xs).mp hit
  refine ⟨List.length_ofFn,?_⟩
  intro i hi
  rw [List.getElem_ofFn]
  have sm : i < 5 := by simpa using hi
  simp only [Nat.mod_eq_of_lt sm]

theorem unary (K : Kit Endpoint s menuDec) (same : s.old = s.cap)
    (done : s.extra = []) (p : (K.Port ⊕ Endpoint) ↪ Q)
    (run : Gives (K.build (lhs p)).tree z n f) :
    Gives ((K.unary same done menuDec menu_low).build p).tree z n
      (fun i => menuDec (z (rhs p (f i)))) := by
  intro ys hit
  have away := separate p (K.build (lhs p)).inside Set.Subset.rfl
  obtain ⟨xs,ok,rfl,_⟩ := (TreeModel.unaryStep_evalPhys_eq_some (K.build (lhs p)).tree
    (rhs p) away menuDec menu_low z ys).mp hit
  exact (run xs ok).map _

theorem squareRun (K : Kit Endpoint s menuDec) (n : Nat)
    (dec : Ans → Endpoint) (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (p : PairSite K.Port Endpoint ↪ Q) (le : m ≤ 25) (lim : n ≤ m*m)
    (left : Gives (K.build (lhs (lhs p))).tree z m f)
    (right : Gives (K.build (rhs (lhs p))).tree z m g) :
    Gives ((square K n dec low).build p).tree z n
      (fun i => dec (z (rhs p (f (atPair i).1,g (atPair i).2)))) := by
  intro zs hit
  have a := (K.build (lhs (lhs p))).inside
  have b := (K.build (rhs (lhs p))).inside
  have apart := separate (lhs p) a b
  have away := separate p (includeBoth (lhs p) a b) Set.Subset.rfl
  obtain ⟨xs,ys,ok,yes,rfl,_⟩ := (TreeModel.joinNode_evalPhys_eq_some (fun _ _ => true) n n
    le_rfl _ _ apart (rhs p) away dec low z zs).mp hit
  exact ((left xs ok).pairs (right ys yes) le lim).map _

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
end
