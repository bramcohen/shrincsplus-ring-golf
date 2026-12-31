import RootHelpers
import RootLedger
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
def radix : (n : ℕ) → (a : Fin n → ℕ) →
    ((i : Fin n) → Fin (a i)) ≃ Fin (∏ i, a i)
 | 0, a => (Equiv.ofUnique _ (Fin 1)).trans (finCongr (by simp))
 | n+1, a =>
   ((Fin.consEquiv (fun i => Fin (a i))).symm.trans
     (Equiv.prodCongr (Equiv.refl _) (radix n (fun i => a i.succ)))).trans
    (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ a).symm))
def order (U : ℕ) : Equiv.Perm (Fin 15) :=
 if U = 16 then Equiv.swap 1 2 else (Equiv.swap 0 2).trans
  ((Equiv.swap 1 3).trans (Equiv.swap 0 1))
def route (U : ℕ) : ((r : Fin 15) → Fin (2 ^ roundL r)) ≃ Fin (2^46) :=
 ((Equiv.piCongrLeft (fun r : Fin 15 => Fin (2^roundL r)) (order U)).symm.trans
   (radix 15 (fun i => 2^roundL (order U i)))).trans
  (finCongr (by
    rw [Equiv.prod_comp (order U) (fun i : Fin 15 => 2^roundL i)]
    decide +kernel))
def packet (U : ℕ) : Choice ≃ Packet :=
 let fields := Equiv.prodCongr (Equiv.refl (Fin 64))
  (Equiv.prodCongr (route U) (finFunctionFinEquiv : Words ≃ Fin (255^15)))
 let top : Fin 64 × Fin (2^46) ≃ Fin (2^52) :=
  finProdFinEquiv.trans (finCongr (show 64*2^46 = 2^52 by decide))
 ((choiceEquiv.trans fields).trans (Equiv.prodAssoc _ _ _).symm).trans
  (Equiv.prodCongr top (Equiv.refl _))
def unpack (U : ℕ) (x : Draw) := (packet U).symm x.1
theorem sample (U : ℕ) (f : Choice → ℚ) :
  umean Draw (fun x => f (unpack U x)) = umean Choice f := by
 let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
 exact (projected (fun x => f ((packet U).symm x))).trans (average (packet U).symm f)
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput
