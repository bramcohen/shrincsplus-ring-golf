import ReaderLinkAtomDecode2752
import ReaderLinkSelected2752
import ReaderLinkedLeafRecordSource2752
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.Images
open ShrincsGolfCandidate.S2795.Wire


namespace AtomStep
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.Digest (Place)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (load read_query six_answer repeat_header)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame msg frame_eq)


open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open _root_.Alias29.Images.FieldTree (hiMaskOf)

open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri Opp taggedInputs)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)

variable {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    {j : PaidCell D p l} {v : Ans}


def Stores (R : Records) (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (r : PaidCell D p l → Option Ans) :=
  ∀ (f : Fin 1024) (n : Fin 8) (k : PaidCell D p l) (x : Ans), r k = some x →
    k.val.val = (Atom.first f n).query (load (taggedInputs (layerNumber l) p t)) (layerNumber l) p →
    R.first (layerNumber l).val (upperDigits p (layerNumber l).castSucc) f.val n.val =
      some k.val.val ∧ R.W k.val.val = x

theorem first_at_slot {R : Records} (stores : Stores R p l t r)
    (record : paidHit p l t c r b) (reply : r j = some v)
    (P : Packet) (eq : j.val.val = P.query) :
    R.slot P = some P.query ∧ v = R.W P.query := by
  obtain ⟨f,n,lay,tree,idx,num,packet⟩ := decode_first record reply P eq
  obtain ⟨slot,ans⟩ := stores f n j v reply (eq.trans packet)
  rw [lay,tree,idx,num,eq] at slot
  rw [eq] at ans
  exact ⟨slot,ans.symm⟩

theorem repeat_at_slot {R : Records} (stores : Stores R p l t r)
    (record : paidHit p l t c r b) (reply : r j = some v)
    (P : Packet) (a : Ans) (eq : j.val.val = P.repeatQuery a) :
    ∃ q, R.slot P = some q ∧ step q (R.W q) = some (P.repeatQuery a) := by
  obtain ⟨f,n,k,x,lay,tree,idx,num,cell,hit,go⟩ := decode_repeat record reply P a eq
  obtain ⟨slot,ans⟩ := stores f n k x hit cell
  rw [lay,tree,idx,num] at slot
  exact ⟨k.val.val,slot,by rw [ans,go]⟩

open _root_.Alias29.Contest (extend)

open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase paidLeafFirst stored_top stored_suffix)
open _root_.Uniform2752.Reuse.Mask.LogRows (top suffix Cylinders)
open Short2755.Primary.RootGame.FitsCert (Tail)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

variable (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
  (y : D → Ans) (R : Records) (fields : R.first = paidLeafFirst hb input y)
  (words : R.W = extend D ∅ y)

include fields words in
theorem stores_top (d : Fin 412) (t : Tri 2) (c : Fin (newCT 3))
    (r : PaidCell D (0,0,0,d) .ht2 → Option Ans) (b : Opp 2)
    (tag : (top hb (paidBase hb input)).tag hb d y = some (d,t,c))
    (ok : paidHit (0,0,0,d) .ht2 t c r b)
    (matchR : Cylinders.matchesBlock r (fun j => y j.val)) :
    Stores R (0,0,0,d) .ht2 t r := by
  intro f n k x hit cell
  obtain ⟨slot,ans⟩ := stored_top hb input y d t c r b tag ok matchR f n k x hit cell
  rw [fields,words]
  refine ⟨slot,?_⟩
  simp only [extend,dif_pos k.val.property]
  exact ans

include fields words in
theorem stores_suffix (s : Tail) (t : Tri 1) (c : Fin (newCT 2))
    (r : PaidCell D (0,0,s) .ht1 → Option Ans) (b : Opp 1)
    (tag : (suffix hb (paidBase hb input)).tag hb s y = some (s,t,c))
    (ok : paidHit (0,0,s) .ht1 t c r b)
    (matchR : Cylinders.matchesBlock r (fun j => y j.val)) :
    Stores R (0,0,s) .ht1 t r := by
  intro f n k x hit cell
  obtain ⟨slot,ans⟩ := stored_suffix hb input y s t c r b tag ok matchR f n k x hit cell
  rw [fields,words]
  refine ⟨slot,?_⟩
  simp only [extend,dif_pos k.val.property]
  exact ans

#print axioms first_at_slot
#print axioms repeat_at_slot
#print axioms stores_top
#print axioms stores_suffix
end AtomStep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
