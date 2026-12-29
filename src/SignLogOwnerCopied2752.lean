import SignSaltMenus
import SignRingSeekHead
import SignLogOwnerOpening2752

/-! Transfer the fixed packer triples from just the three copied
lanes of each row. See SignLogOwnerSlots2752.md. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open PackValue (addr triple)
open Row2 (Lane)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def FixedHead (s t : MachineState) : Prop :=
  ∀ i, i < 48 → i ≠ 2 → i ≠ 3 → triple t.mem i = triple s.mem i

variable {s t u v : MachineState}

private theorem lanes {i : ℕ} (eq : ∀ x, Lane x →
    t.getMem (addr i + x) = s.getMem (addr i + x)) :
    triple t.mem i = triple s.mem i := by
  have low := eq 0#64 (.inl rfl)
  rw [BitVec.add_zero] at low
  change (t.getMem (addr i + 16) ++ (t.getMem (addr i + 8) ++ t.getMem (addr i))) =
    (s.getMem (addr i + 16) ++ (s.getMem (addr i + 8) ++ s.getMem (addr i)))
  rw [eq 16 (.inr (.inr rfl)),eq 8 (.inr (.inl rfl)),low]

theorem CopyFields.fixed (left : CopyFields s u) (right : CopyFields t v)
    (salt : triple t.mem 0 = triple s.mem 0)
    (guard : ∀ x, Lane x → v.getMem (8192 + x) = u.getMem (8192 + x))
    (siblings : ∀ j, j < 44 → ∀ x, Lane x →
      v.getMem (Row2.src 8288 j + x) = u.getMem (Row2.src 8288 j + x)) :
    FixedHead s t := by
  intro i hi two three
  by_cases first : i = 0
  · subst i
    exact salt
  apply lanes
  intro x hx
  by_cases next : i = 1
  · subst i
    exact (right.1 x hx).trans ((guard x hx).trans (left.1 x hx).symm)
  let j := i-4
  have lim : j < 44 := by unfold j; omega
  have atSibling : addr i = Row2.dst .siblings j := by
    rw [addr,Row2.dst,Row2.word,show 0x70000+24*i = 0x70060+24*j by unfold j; omega]
  rw [atSibling,right.2 j lim x hx,left.2 j lim x hx,siblings j lim x hx]

theorem FixedHead.move (eq : FixedHead s t) (l : OwnerInputs s u) (r : OwnerInputs t v) :
    FixedHead u v := by
  have unchanged {a b : MachineState} (f : OwnerInputs a b) (i : ℕ) (hi : i < 48) :
      triple b.mem i = triple a.mem i := by
    apply lanes
    intro x hx
    have pos : (addr i).toNat = 0x70000 + 24*i := by
      rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have lim : x.toNat ≤ 16 := by rcases hx with rfl|rfl|rfl <;> decide
    apply f
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  intro i hi two three
  exact (unchanged r i hi).trans ((eq i hi two three).trans (unchanged l i hi).symm)

#print axioms lanes
#print axioms CopyFields.fixed
#print axioms FixedHead.move
end Alias29.U2752.Signer.Scan.Attached.Route
