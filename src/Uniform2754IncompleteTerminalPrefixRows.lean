import Uniform2754IncompleteTerminalTargetPrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {bs t : List Bool} {w M : ℕ} {S U K : Finset (Fin n)}

theorem prefixRows {e : Shape n} {I : List ℕ} (len : bs.length = 44-B)
    (hw : B ≤ w) (stop : w+4 ≤ 44) (small : ∀ i ∈ I, i < 4)
    (h : coveredRows B (bs ++ t) w U e I S) : coveredRows B bs w U e I S := by
  induction I generalizing S with
  | nil => exact h
  | cons i I ih =>
    have l := small i (by simp)
    rw [coveredRows] at h ⊢
    obtain ⟨v,z,a,b,c,d⟩ := h
    rw [prefixLayouts len (by omega : B ≤ w+i) (by omega)] at c
    exact ⟨v,z,a,b,c,ih (fun j hj => small j (List.mem_cons_of_mem _ hj)) d⟩

theorem Entry.prefix {e : Entry n} {paid : Bool}
    (len : bs.length = 44-B) (hw : B ≤ w) (stop : w+4 ≤ 44)
    (h : e.valid B (bs ++ t) w paid K S U) : e.valid B bs w paid K S U :=
  ⟨h.arrivals,h.repairs,h.mem,h.off,h.mask,h.state,prefixRows len hw stop
    (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1) h.rows⟩

theorem Ledger.Valid.prefix {c : Ledger n} (branch : B = 36 ∨ B = 40)
    (len : bs.length = 44-B) (h : c.Valid B (bs ++ t) S U) : c.Valid B bs S U := by
  refine ⟨?_,h.pay,Entry.prefix len (by omega) (by decide) h.two,h.clean⟩
  intro eq
  obtain ⟨one,rest⟩ := h.one eq
  subst B
  exact ⟨Entry.prefix len le_rfl (by decide) one,rest⟩

theorem splitTarget (hi : B ≤ 44) (r : Ticket) :
    readBits r B (46-B) = readBits r B (44-B) ++ readBits r 44 2 := by
  have e := splitRead r B (44-B) 2
  rw [show 44-B+2=46-B by omega,show B+(44-B)=44 by omega] at e
  exact e

#print axioms Ledger.Valid.prefix
#print axioms splitTarget
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
