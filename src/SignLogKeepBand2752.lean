import SignLogLowerFrame2752

/-!
Where the kept words of the lower frame lie: a copy of `PathWindow.away` (SignLogPathCut2752)
under a new name, for modules that should not import the path-cut chain. No hypotheses.
-/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
set_option autoImplicit false

theorem keep_band {x : Word} (w : Attached.Route.Keep retryExtra x) :
    x ≠ 0x18f8 ∧ (x.toNat < 0x70000 ∨ x.toNat = 0x70010 ∨
      (0x70c90 ≤ x.toNat ∧ x.toNat < 0x710e0) ∨ 0xff6000 ≤ x.toNat) := by
  rcases w with (d|d)|d|(((d|d)|(rfl|rfl)|pack)|⟨i,hi,rfl⟩)|c|e
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · exact ⟨by rintro rfl; exact absurd d (by decide),.inr (.inr (.inr d))⟩
  · unfold Bitmap.Region at d
    exact ⟨by rintro rfl; exact absurd d (by decide),.inl (by omega)⟩
  · exact ⟨by rintro rfl; exact absurd d (by decide),.inl (by omega)⟩
  · exact ⟨by rintro rfl; exact absurd d (by decide),.inr (.inr (.inr (by omega)))⟩
  · decide
  · decide
  · have range := pack.bounds
    exact ⟨by rintro rfl; exact absurd range (by decide),by omega⟩
  · have band := region_band (q := BitVec.ofNat 64 (0x58200 + 8*i))
      (.inr (.inr ⟨i,hi,rfl⟩))
    exact ⟨by intro e; rw [e] at band; exact absurd band (by decide),.inl band.2⟩
  · simp only [Attached.Route.Counter,List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases e with d|d|rfl
    · exact ⟨by rintro rfl; exact absurd d (by decide),.inl (by omega)⟩
    · exact ⟨by rintro rfl; exact absurd d (by decide),.inl (by omega)⟩
    · decide

end Alias29.U2752.SignerLog.Scan.PathWindow
