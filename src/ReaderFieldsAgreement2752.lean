import ReaderFieldsRetained2752
import ReaderFieldsPanel2752

/-! A sufficient observation test for the common panel of R9aFields2752. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (same_bytes)
open Uniform2754.Compiler.Tape.ReaderService (CallArgs Panel)
open SignerLog.CapIssue.Writer (returned)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open PathWire.Selected (numeric render Opp)
open OwnerFinish (Reads Ranges)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

namespace OwnerFinish.Reads

def savedSlot (n : ℕ) : Prop :=
  n = 1 ∨ (4 ≤ n ∧ n < 48) ∨ (69 ≤ n ∧ n < 91) ∨
    (91 ≤ n ∧ n < 112) ∨ (112 ≤ n ∧ n < 134)

structure Agree (u v : Reads) : Prop where
  salt : u.salt = v.salt
  saved : ∀ n, savedSlot n → u.saved n = v.saved n
  left : u.left = v.left
  right : u.right = v.right
  bank : ∀ j, u.bank j = v.bank j
  nonce : ∀ j, u.nonce j = v.nonce j
  ring : u.ring = v.ring
  root : u.root = v.root
  leaf : ∀ j, u.leaf j = v.leaf j

theorem Agree.values {u v : Reads} (h : u.Agree v) (n : ℕ) (hn : n < 144) :
    u.array n = v.array n := by
  unfold array
  rw [h.salt,h.left,h.right,funext h.bank,funext h.nonce,h.ring,h.root,funext h.leaf]
  split_ifs <;> first | rfl | exact h.saved n (by unfold savedSlot; omega)

theorem Agree.packed {u v : Reads} (h : u.Agree v)
    {o p : Opp} (ho : ∀ j, o.val j = p.val j) (k : Fin 4)
    {z : Bytes 2752} (ok : render k v.array p = some z) :
    render k u.array o = render k v.array p := by
  have op : o = p := by
    have e := funext ho
    cases o
    cases p
    cases e
    rfl
  subst o
  by_cases hv : Ranges v.array
  · obtain ⟨w,out,eq⟩ := numeric hv h.values k p
    rw [out,same_bytes eq]
    unfold render
    rw [dif_pos hv]
  · rw [render,dif_neg hv] at ok
    contradiction

end OwnerFinish.Reads

theorem install_of_reads {J K : Type} (c : J → CallArgs K)
    (T : J → MachineState) (base : Panel SignerLog.sub.sizes K)
    (k : J → Fin 4) (v : J → Reads) (o : J → Opp)
    (bind : ∀ j, render (k j) (v j).array (o j) = returned (T j))
    (agree : ∀ j l, c j = c l →
      k j = k l ∧ (v j).Agree (v l) ∧ ∀ n, (o j).val n = (o l).val n) :
    ∀ j, (c j).call (CallArgs.install c T base) = returned (T j) := by
  refine CallArgs.installed c T base ?_
  intro j l e
  obtain ⟨same,h,ho⟩ := agree j l e
  rw [← bind j,← bind l,same]
  exact h.packed ho (k l) (bind l)

#print axioms OwnerFinish.Reads.Agree.values
#print axioms OwnerFinish.Reads.Agree.packed
#print axioms install_of_reads
end Alias29.U2752.Signer.Scan
end
