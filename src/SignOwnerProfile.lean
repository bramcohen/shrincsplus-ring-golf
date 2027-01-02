import SignOwnerCodec
import SignPathCursor

/-! The four candidate profiles determine the number of path
slots already occupied when control returns from the owner tree. -/
namespace Alias29.U2752.Signer.Scan.OwnerCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open HT3 (word)
open OwnerPath (Height height)
open Lower (Pairs)
open PathWire (owner ownerStart)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {s : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k} {l : Height} {r : Nat} {p : Pairs}

theorem profile (entry : Returned (owner k) r (ownerStart k) p s)
    (ready : Reveal.Opening.Ready (tip r p s))
    (prof : s.getMem 0x1900 = word k.val) (typed : fields (owner k) r p s = Wire.fields sig) :
    ∃ t c, c ≤ 676*height (owner k)+80889 ∧ readBuffer t 80 2752 = Wire.pack sig ∧
      Wire.unpack k (readBuffer t 80 2752) = some sig ∧
      ∀ (h : Hash) (fuel : Nat),
        evalWithAnswerFn h (Riscv.execute image (fuel+(676*height (owner k)+80889)) s) =
          ⟨.success,t,c,0⟩ :=
  run entry (PathWire.total k) ready prof typed

theorem wrongHeight (entry : Returned l r (ownerStart k) p s) (wrong : l ≠ owner k) :
    ∃ t c, c ≤ 676*height l+13 ∧
      (∃ u, OwnerPath.Output l r (ownerStart k) p s u ∧ t.mem = u.mem) ∧
      ∀ (h : Hash) (fuel : Nat),
        evalWithAnswerFn h (Riscv.execute image (fuel+(676*height l+13)) s) =
          ⟨.failure,t,c,0⟩ := by
  apply mismatch entry
  intro count
  obtain ⟨_,_,_,_,_,_,out⟩ := entry.opening
  exact wrong ((PathWire.cursor_iff out).mp ((out.matches entry.size).mpr count))

end Alias29.U2752.Signer.Scan.OwnerCodec
