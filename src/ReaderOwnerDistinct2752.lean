import ReaderOwnerIndexed2752
import SignLogCapChildTipDistinct2752

/-! Transfer indexed tips to physical lists and distinct pairs. See ReaderOwnerIndexed2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (quarterValue halfValue tipValue)
open Alias29.U2752.Signer (MenuChain MenuMiss)
open Alias29.U2752.Signer.Scan.Stores.Menu (High Rom)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (selectByte)
open Alias29.U2752.SignerLog (Keys)
open Alias29.Shortage (Ans)
open Alias29.U2752 (legacy2752)
open Uniform2752.Digest (Place)
open Uniform2754.Calls (Width halves)
open Uniform2754.Calls.Wire (tickets rootCount rootTickets)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Alias29.U2752.Signer.Scan.Stores.Owner (Height capacity)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (Installed caps rowCap childLayout)

def ownerWidth : Height → Width
  | .four => .w16
  | .five => .w32
  | .six => .w64

theorem tipCapacity (h : Height) {j : ℕ} (lo : h.count ≤ j) (hi : j < 2*h.count) :
    (childLayout h).cap j = rootCount (ownerWidth h) := by
  change rowCap (caps h) 1 j = _
  cases h
  · change 16 ≤ j at lo
    change j < 32 at hi
    change rowCap [0,12250,2640,1250,616] 1 j = 616
    simp only [rowCap] <;> split_ifs <;> omega
  · change 32 ≤ j at lo
    change j < 64 at hi
    change rowCap [0,12250,2640,1250,162,274] 1 j = 274
    simp only [rowCap] <;> split_ifs <;> omega
  · change 64 ≤ j at lo
    change j < 128 at hi
    change rowCap [0,12250,2640,1250,162,77,211] 1 j = 211
    simp only [rowCap] <;> split_ifs <;> omega

variable {Q : Type} {p : Place} {f : Hash} {s : MachineState} {L : Inputs}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {e : Atom ↪ Q} {z : Q → Ans} {h : Height}

def TipAtOk (L : Inputs) (w : Width) (o : Fin 64) (e : Atom ↪ Q)
    (z : Q → Ans) (xs : List Label) : Prop :=
  ((tip (halves w) (rootCount w)).build
    ((tipAt L o.val o.isLt).run.trans e)).tree.evalPhys z = some xs

theorem orderedTip (read : ReadsAtoms p f (z ∘ e)) (pos : (s.getMem 4320).toNat = Keys.pos p)
    (loads : LoadsAt s L) (high : High (initialState legacy2752 .sign input) s)
    {w : Width} {o : Fin 64} {xs : List Label} (ok : TipAtOk L w o e z xs) :
    xs = List.ofFn (fun k : Fin (rootCount w) =>
      tipValue f s o.val (selectByte s k.val 0) (selectByte s k.val 1)) := by
  rw [(numberedTip L w o e z ok).2]
  apply congrArg List.ofFn
  funext k
  exact (selectedRead read pos loads high w o k).symm

theorem tipInjective (read : ReadsAtoms p f (z ∘ e)) (pos : (s.getMem 4320).toNat = Keys.pos p)
    (loads : LoadsAt s L) (high : High (initialState legacy2752 .sign input) s)
    {j : ℕ} (lo : h.count ≤ j) (hi : j < 2*h.count)
    {o : Fin 64} (owner : o.val = j-h.count) {xs : List Label}
    (ok : TipAtOk L (ownerWidth h) o e z xs) :
    Function.Injective (fun k : Fin ((childLayout h).cap j) => Installed.halves h f s j k.val) := by
  rw [tipCapacity h lo hi]
  intro i k eq
  have l := selectedRep read pos loads high (ownerWidth h) o i
  have r := selectedRep read pos loads high (ownerWidth h) o k
  apply (numberedTip L (ownerWidth h) o e z ok).1
  change Installed.halves h f s j i.val = Installed.halves h f s j k.val at eq
  unfold Installed.halves at eq
  rw [← owner,Prod.mk.injEq] at eq
  rw [eq.1,eq.2] at l
  exact Prod.ext (l.1.unique r.1) (l.2.unique r.2)

theorem tipDistinct (read : ReadsAtoms p f (z ∘ e)) (pos : (s.getMem 4320).toNat = Keys.pos p)
    (loads : LoadsAt s L) (high : High (initialState legacy2752 .sign input) s)
    (tips : ∀ o : Fin 64, o.val < h.count → ∃ xs, TipAtOk L (ownerWidth h) o e z xs) :
    Installed.TipUnique h f s := by
  apply Installed.tipUnique_iff.mpr
  intro j lo hi
  have bound : h.count ≤ 64 := by cases h <;> decide
  let o : Fin 64 := ⟨j-h.count,by omega⟩
  obtain ⟨xs,ok⟩ := tips o (show j-h.count < h.count by omega)
  exact tipInjective read pos loads high lo hi (o := o) rfl ok

#print axioms tipCapacity
#print axioms orderedTip
#print axioms tipInjective
#print axioms tipDistinct
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
