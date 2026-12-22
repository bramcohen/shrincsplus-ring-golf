import Uniform2754ChainFootprintUniversalPages
import Uniform2754ChainOrderedProofNativeAfterSheet

/-! Supply a checked invoice table. The pooled part of selectedSheet is
    independent of the cut used for detailed keys. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.UniversalPages
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 64000

variable {n : ℕ} {p : Fin 44} {H : Contract.Caps n p}

def cached (P : Contract.Pool H) (b : Fin 11) :=
  priced n b (Contract.chargePool P)

theorem cached_entries (P : Contract.Pool H) (b : Fin 11) (u : ℕ)
    (hn : n ≤ 28) (hb : 5 ≤ b.val)
    (L : List (Frame (poolCheck (cached P b))))
    (bounds : ∀ x ∈ concat L, x.2.1+x.2.2.1 ≤ n) :
    ∀ x ∈ concat L, (Census.readySheet p b 3 u n).other x.1 x.2.1 x.2.2.1 = x.2.2.2 :=
  entries n p b u (Contract.chargePool P) (Contract.chargePoolEq P) hn hb L bounds

theorem selected_entries (P : Contract.Pool H) (d : ℕ) (b : Fin 11) (u : ℕ)
    (hn : n ≤ 28) (hb : 5 ≤ b.val)
    (L : List (Frame (poolCheck (cached P b))))
    (bounds : ∀ x ∈ concat L, x.2.1+x.2.2.1 ≤ n) :
    ∀ x ∈ concat L, (Census.selectedSheet d p b 3 u n).other x.1 x.2.1 x.2.2.1 = x.2.2.2 :=
  cached_entries P b u hn hb L bounds

theorem checked (P : Contract.Pool H) (b : Fin 11) (u : ℕ)
    (hn : n ≤ 28) (hb : 5 ≤ b.val)
    (L : List (Frame (poolCheck (cached P b))))
    (bounds : ∀ x ∈ concat L, x.2.1+x.2.2.1 ≤ n) :
    Sparse.Checks (Sparse.fromRows [] (concat L)) (Census.readySheet p b 3 u n) :=
  Sparse.fromRowsOK [] _ (by simp) (cached_entries P b u hn hb L bounds)

theorem selected (P : Contract.Pool H) (d : ℕ) (b : Fin 11) (u : ℕ)
    (hn : n ≤ 28) (hb : 5 ≤ b.val)
    (L : List (Frame (poolCheck (cached P b))))
    (bounds : ∀ x ∈ concat L, x.2.1+x.2.2.1 ≤ n) :
    Sparse.Checks (Sparse.fromRows [] (concat L)) (Census.selectedSheet d p b 3 u n) :=
  Sparse.fromRowsOK [] _ (by simp) (selected_entries P d b u hn hb L bounds)

#print axioms checked
#print axioms selected
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.UniversalPages
