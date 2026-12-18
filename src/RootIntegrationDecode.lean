import RootHelpers
import RootLedger
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

-- Physical order from the most significant end of the 46-bit field.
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

theorem schedule (U : ℕ) (i : Fin 15) : (order U i).val = RootPrice.code U i := by
  by_cases h : U = 16
  · subst U; revert i; decide +kernel
  · have e : RootPrice.code U i = RootPrice.code 32 i := by
      match i with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨n+4,_⟩ => simp [RootPrice.code,h]
    rw [e,show order U = order 32 by simp [order,h]]
    clear e; revert i; decide +kernel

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

def draws (U q : ℕ) : (Fin q → Draw) ≃ (Fin q → Choice) × (Fin q → Fiber) :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Packet) (fun _ => Fiber)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (packet U).symm) (Equiv.refl _))

theorem helpers (U q : ℕ) (f : (Fin q → Choice) → ℚ) :
    umean (Fin q → Draw) (fun H => f (fun i => unpack U (H i))) =
      umean (Fin q → Choice) f := by
  let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
  exact (average (draws U q) (fun h => f h.1)).trans (projected f)

#print axioms schedule
#print axioms helpers
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput
