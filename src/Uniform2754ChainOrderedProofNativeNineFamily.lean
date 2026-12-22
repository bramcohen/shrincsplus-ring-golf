import Uniform2754ChainPrefixProofIndexFinish
import Uniform2754ChainOrderedProofNativeAfter
import Uniform2754ChainOrderedProofNativePaged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option Elab.async false

structure TerminalRow (n : ℕ) (p : Fin 44) where
  inputs : PartialPage
  checked : ∀ u, Checks inputs (selectedSheet (if n < 20 then 4 else 3) p (blockAt p) (p.val%4) u n)

variable {n : ℕ} {p : Fin 44}

def TerminalRow.ofBatches {S : Sheet}
    (h : ∀ u, S = selectedSheet (if n < 20 then 4 else 3) p (blockAt p) (p.val%4) u n)
    (F : List (Memo.Frame (Memo.fineCheck S)))
    (G : List (Memo.Frame (Memo.poolCheck S))) : TerminalRow n p where
  inputs := fromRows (Memo.concat F) (Memo.concat G)
  checked u := by
    rw [← h u]
    exact fromRowsOK _ _ (Memo.concatOK F) (Memo.concatOK G)

theorem TerminalRow.roundedPrice (r : TerminalRow n p) (u : ℕ) :
    Checks (allowRounded n r.inputs)
      (rounded n r.inputs (selectedSheet (if n < 20 then 4 else 3) p (blockAt p) (p.val%4) u n)) :=
  allowRoundedOK n (r.checked u)

structure NineFamily (n : ℕ) where
  r32 : TerminalRow n 32
  r33 : TerminalRow n 33
  r34 : TerminalRow n 34
  r36 : TerminalRow n 36
  r37 : TerminalRow n 37
  r38 : TerminalRow n 38
  r40 : TerminalRow n 40
  r41 : TerminalRow n 41
  r42 : TerminalRow n 42

namespace NineFamily
variable (Y : NineFamily n)
def terminals (p : Fin 44) : PartialPage :=
  if p.val=32 then Y.r32.inputs else
  if p.val=33 then Y.r33.inputs else
  if p.val=34 then Y.r34.inputs else
  if p.val=36 then Y.r36.inputs else
  if p.val=37 then Y.r37.inputs else
  if p.val=38 then Y.r38.inputs else
  if p.val=40 then Y.r40.inputs else
  if p.val=41 then Y.r41.inputs else
  if p.val=42 then Y.r42.inputs else
  fromRows [] []

theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (Y.terminals p) (selectedSheet (if n < 20 then 4 else 3) p (blockAt p) (p.val%4) u n) := by
  rw [←twelveSet,List.mem_toFinset] at hp
  simp only [allTwelve,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Y.r32.checked u
  · exact Y.r33.checked u
  · exact Y.r34.checked u
  · exact (h rfl).elim
  · exact Y.r36.checked u
  · exact Y.r37.checked u
  · exact Y.r38.checked u
  · exact (h rfl).elim
  · exact Y.r40.checked u
  · exact Y.r41.checked u
  · exact Y.r42.checked u
  · exact (h rfl).elim

theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (allowRounded n (Y.terminals p))
      (rounded n (Y.terminals p) (selectedSheet (if n < 20 then 4 else 3) p (blockAt p) (p.val%4) u n)) :=
  allowRoundedOK n (Y.terminalPrices u p hp h)
#print axioms roundedPrices
end NineFamily
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
