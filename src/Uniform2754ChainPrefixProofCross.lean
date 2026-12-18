import Uniform2754ChainPrefixProofRanks
import Uniform2754ChainPrefixProofChain
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Phys
open Cut
variable {k : Fin 3} {b : Fin 11} {c : ℕ} {P : Occurrence}

theorem cost (hc : c<4) (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (Y : Core k → Bill (Fin n)) (U : Coin → Bill (Fin n)) (L : Local (Fin n))
    (o : ∀ z, Ranked k z b.val (resample k n (4*b.val+c) P z) (Y z))
    (proj : ∀ z : Core k, ∀ d i g, Unique b.val g → Y z i g ≤ U (takeChanges (z.2,d)) i g)
    (fresh : Fresh b.val U) (exit : ∀ i j g, Unique b.val g → avg (fun x => U x i g) ≤ L i j g)
    (Q : ℕ → Scalar) (rows : GridRows (Event.width k) n b Q)
    (last : ∀ i j g w, Tracks b.val g w → L i j g ≤ Q b.val i j w) :
    occurrenceCost P k n ≤ Load.unitCap k * starting (Event.width k) n false (Q 0) := by
  let u := Event.width k
  let R : Quotes (Fin n) := fun a => run u b L (b.val-a)
  have eq : b.val=(4*b.val+c)/4 := by omega
  have t : Table u b.val U R := by
    refine ⟨fresh,?_,?_⟩
    · intro i j g p
      simp only [R,Nat.sub_self,run]
      exact exit i j g p
    intro a h i j g _
    unfold R
    rw [show b.val-a=b.val-(a+1)+1 by omega,run,show b.val-(b.val-(a+1)+1)=a by omega]
  refine (assembleRanks k n b.val (4*b.val+c) (by omega) eq P (resamplePoint eq P hp)
    o proj t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  have z := firstPrice (widthOK k) Q rows L last false
  simpa only [normalized,numerator,R,Nat.sub_zero,u] using z

#print axioms cost
end Mixed.Phys
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
