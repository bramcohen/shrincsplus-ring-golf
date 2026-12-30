import ReaderOwnerRows2752

/-! Transfer a successful whole layer under any global tip witness.
See ReaderOwnerLayer2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipValue joinValue joinHeader)
open Alias29.U2752.Signer.Scan.Stores.Menu (High)
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy (sameTag)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (Installed childLayout rowTag selectByte)
open Alias29.U2752.SignerLog (Keys)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open Uniform2754.Calls (halves)
open Uniform2754.Calls.Wire (rootCount)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {Q : Type} {p : Place} {f : Hash} {s : MachineState} {L : Inputs}
    {e : Atom ↪ Q} {z : Q → Ans} {h : Height} {i d k j : ℕ}

def Covers (h : Height) (L : Inputs) (e : Atom ↪ Q) (z : Q → Ans) (k j : ℕ) : Prop :=
  ∀ o : Fin 64, j*2^k ≤ o.val → o.val < (j+1)*2^k →
    ∃ xs, TipAtOk L (ownerWidth h) o e z xs

theorem coversJoin (left : Covers h L e z k (2*j)) (right : Covers h L e z k (2*j+1)) :
    Covers h L e z (k+1) j := by
  intro o lo hi
  by_cases cut : o.val < (2*j+1)*2^k
  · apply left o _ cut
    rw [Nat.pow_succ] at lo
    convert lo using 1
    ring
  · apply right o (by omega)
    rw [Nat.pow_succ] at hi
    convert hi using 1
    ring

def Transfers (a : Access p f s L e z) (h : Height) (X : OwnerLayer d k) : Prop :=
  ∀ j (hj : j < 2^d) (xs : List Label), X.evaluate j hj e z = some xs →
    Covers h L e z k j ∧ ∀ tips : Installed.TipUnique h f s,
      ((a.data tips).rows (2^d+j)).evalPhys f = some xs

theorem transferLeaves (a : Access p f s L e z) (h : Height) :
    Transfers a h (leaves L (ownerWidth h) h.value.toNat (by cases h <;> decide)) := by
  intro j hj xs ok
  have bound : h.count ≤ 64 := by cases h <;> decide
  change j < h.count at hj
  let u : Fin 64 := ⟨j,by omega⟩
  have live : TipAtOk L (ownerWidth h) u e z xs := ok
  refine ⟨?_,fun tips => a.leaf tips (o := u) hj live⟩
  intro o lo hi
  simp only [pow_zero,Nat.mul_one] at lo hi
  have same : o = u := Fin.ext (show o.val = j by omega)
  exact ⟨xs,same.symm ▸ live⟩

def oldAt (h : Height) (i : ℕ) :=
  min (if i < 4 then 9667 else threshold h i) ((childLayout h).cap i)

def Schedule (h : Height) (d b old cap : ℕ) : Prop :=
  ∀ j : Fin (2^d), let i := 2^d+j.val;
    2 ≤ i ∧ i < h.count ∧ rowTag h i = 2^b ∧ oldAt h i = old ∧ (childLayout h).cap i = cap

theorem transferStep {a : Access p f s L e z} {X : OwnerLayer (d+1) k}
    (prev : Transfers a h X) (height : d+(k+1) = h.value.toNat)
    (dk : d ≤ 5) (kk : k < 5) {b old cap : ℕ} (bits : b ≤ 120) (le : old ≤ cap)
    (schedule : Schedule h d b old cap) :
    Transfers a h (X.step dk kk b bits old cap le) := by
  intro j hj xs ok
  have bound : (2:ℕ)^d ≤ 32 := Nat.pow_le_pow_right (by decide) dk
  have lt : j < 32 := hj.trans_le bound
  rw [step_eval X dk kk b bits old cap le j hj lt] at ok
  obtain ⟨ys,ws,yl,wr⟩ := children ok
  obtain ⟨lc,leval⟩ := prev (2*j) (by rw [Nat.pow_succ]; omega) ys yl
  obtain ⟨rc,reval⟩ := prev (2*j+1) (by rw [Nat.pow_succ]; omega) ws wr
  refine ⟨coversJoin lc rc,?_⟩
  intro tips
  obtain ⟨lo,hi,tag,prior,size⟩ := schedule ⟨j,hj⟩
  change (a.data tips).old (2^d+j) = old at prior
  have l : 2*(2^d+j) = 2^(d+1)+2*j := by rw [Nat.pow_succ]; omega
  rw [physicalJoin (a.data tips) lo hi,prior,size,tag,a.merge height hj kk lt,l]
  have r' : 2^(d+1)+2*j+1 = 2^(d+1)+(2*j+1) := by omega
  rw [r',leval tips,reval tips]
  rw [yl,wr] at ok
  exact ok

#print axioms coversJoin
#print axioms transferLeaves
#print axioms transferStep
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
end
