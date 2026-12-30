import SignRouteOfferStep

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Signer.Scan.Attached (Layer lower)
open Signer.Scan.Attached.Route (row depth)
open Signer.Scan.Attached.Route.LowerCall (Trail Again)
open Signer.Scan.Stores.UpperOffer (Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def pick (p : Place) (l : Layer) (n : ℕ) (q : Word × Word) :=
  if Lower.bit (lower l) (row p l) n = 0 then q.1 else q.2

def cells (q : Word × Word) := Lower.Cell q.1 ∧ Lower.Cell q.2

inductive Linked (p : Place) (l : Layer) (s : MachineState) : ℕ → Word × Word → Prop where
  | tip {q} (ok : cells q) : Linked p l s 0 q
  | join {q n} (ok : cells q) (high : 0xc0000 ≤ (pick p l (n+1) q).toNat)
      (rest : Linked p l s n (Lower.children s (pick p l (n+1) q))) :
      Linked p l s (n+1) q

variable {p : Place} {l : Layer} {s t : MachineState} {q : Word × Word} {n : ℕ}

theorem cells.pick_ok (ok : cells q) (p : Place) (l : Layer) (n : ℕ) :
    Lower.Cell (pick p l n q) := by
  unfold pick
  split
  · exact ok.1
  · exact ok.2

theorem Linked.unpack (a : Linked p l s n q) :
    ∃ ps : Lower.Pairs, ps n = q ∧ (∀ i, i ≤ n → cells (ps i)) ∧
      ∀ i, i < n → 0xc0000 ≤ (pick p l (i+1) (ps (i+1))).toNat ∧
        Lower.children s (pick p l (i+1) (ps (i+1))) = ps i := by
  induction a with
  | tip ok => exact ⟨fun _ => _,rfl,fun _ _ => ok,by intro i hi; omega⟩
  | @join q n ok high _ ih =>
    obtain ⟨ps,top,valid,edge⟩ := ih
    let f := fun i : ℕ => if i = n+1 then q else ps i
    have old (i : ℕ) (hi : i ≤ n) : f i = ps i := if_neg (by omega)
    have last : f (n+1) = q := if_pos rfl
    refine ⟨f,last,?_,?_⟩
    · intro i hi
      by_cases eq : i = n+1
      · rw [eq,last]
        exact ok
      rw [old i (by omega)]
      exact valid i (by omega)
    · intro i hi
      rw [old i (by omega)]
      by_cases eq : i = n
      · rw [eq,last,top]
        exact ⟨high,rfl⟩
      rw [old (i+1) (by omega)]
      exact edge i (by omega)

theorem Linked.path (a : Linked p l s (depth p l) (s.getReg .x17,s.getReg .x18)) :
    ∃ ps, Trail p l ps s := by
  obtain ⟨ps,top,valid,edge⟩ := a.unpack
  refine ⟨ps,congrArg Prod.fst top.symm,congrArg Prod.snd top.symm,
    ⟨?_,?_,fun i hi => (edge i hi).2⟩,fun i hi => (edge i hi).1⟩
  · exact fun i hi => (valid i hi).pick_ok p l i
  · intro i hi
    unfold Lower.sibling
    split
    · exact (valid i hi).2
    · exact (valid i hi).1

theorem Linked.frame (a : Linked p l s n q)
    (keep : ∀ x : Word, Lower.Cell x → 0xc0000 ≤ x.toNat →
      t.getMem (x+16) = s.getMem (x+16)) : Linked p l t n q := by
  induction a with
  | tip ok => exact .tip ok
  | @join q n ok high _ ih =>
    refine .join ok high ?_
    unfold Lower.children
    rw [keep _ (ok.pick_ok p l (n+1)) high]
    exact ih

theorem Linked.resume {h : Hash} (a : Linked p l s n q) (go : Again h l s t) :
    Linked p l t n q := by
  apply a.frame
  intro x cell high
  unfold Lower.Cell at cell
  have lo : 0xc0000 ≤ (x+16).toNat := by
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  apply go.done.frame
  · unfold Away Stores.UpperOffer.Outside Unchanged
    refine ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),?_⟩
    intro eq
    rw [eq] at lo
    exact absurd lo (by decide)
  · intro eq
    rw [eq] at lo
    exact absurd lo (by decide)

#print axioms Linked.unpack
#print axioms Linked.path
#print axioms Linked.frame
#print axioms Linked.resume
end Alias29.U2752.LogHeap.Meter
