import Uniform2752JoinContinue
import Uniform2752JoinRecover

/-! The first scan addresses the original slots directly. A later
replay can append slots but leaves every first index unchanged. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinPairs Uniform2752.JoinPartner
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value pack agree)
open Uniform2752.JoinStore
open JoinRecover (Child PairAt)
open TopSeek
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

local instance pickEq : DecidableEq Body := Classical.typeDecidableEq _

def list (c : Child) := c.first.map c.value
def test (l r : Child) (m : Nat) := atPair (list l) (list r) (agree m)
def body (l r : Child) := atPair (list l) (list r) pack

def Labels (s : MachineState) (m : Nat) (c : Child) (n : Nat) :=
  ∀ i, i < n → ∀ h : i < c.first.length, ∀ p : Word, p.toNat = c.start+32*i →
    (label s p).toNat = (c.value c.first[i]).val % 2^120 % m

variable {l r c : Child} {i j a m n d : Nat} {s : MachineState} {x y : Word}

theorem ref (c : Child) (i : Nat) (hi : i < c.first.length) :
    c.ref c.first[i] = c.start+32*i := by
  have nd := List.Nodup.of_map _ c.safe.first
  exact congrArg (fun k => c.start+32*k) (first_ref c.first c.batch nd i hi)

theorem get (c : Child) (i : Nat) (hi : i < c.first.length) :
    (list c)[i]?.getD default = c.value c.first[i] := by
  simp [list,List.getElem?_eq_getElem hi]

theorem physical (hi : i < l.first.length) (hj : j < r.first.length)
    (p : x.toNat = l.start+32*i) (q : y.toNat = r.start+32*j) :
    PairAt l r (body l r (i,j)) x y := by
  refine ⟨l.first[i],List.mem_append_left _ (List.getElem_mem hi),
    r.first[j],List.mem_append_left _ (List.getElem_mem hj),?_,?_,?_⟩
  · simp only [body,atPair,get l i hi,get r j hj]
  · rw [ref l i hi];exact p
  · rw [ref r j hj];exact q

theorem checked (left : Labels s m l n) (right : Labels s m r d)
    (hi : i < l.first.length) (hj : j < r.first.length)
    (il : i < n) (jr : j < d)
    (p : x.toNat = l.start+32*i) (q : y.toNat = r.start+32*j) :
    test l r m (i,j) = true ↔ label s x = label s y := by
  simp only [test,atPair,get l i hi,get r j hj,agree,decide_eq_true_eq,
    ← BitVec.toNat_inj,left i il hi x p,right j jr hj y q]

/-- The count in the lazy case is the number of children delivered so
far. Only existing slots need labels during replay. -/
structure Row (s : MachineState) (l r : Child) (m a : Nat) : Prop where
  fields : JoinRange.Fields s l.first.length r.first.length a
  drawn : (startAt s .x9).toNat = if a%2 = 0 then l.start else r.start
  other : (startAt s .x8).toNat = if a%2 = 0 then r.start else l.start
  left : Labels s m l ((a+2)/2)
  right : Labels s m r ((a+1)/2)

#print axioms physical
#print axioms checked
end
end Alias29.U2752.JoinPick
