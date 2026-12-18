import Uniform2754ChainPrefixProofCross
import Uniform2754ChainOrderedProofNative
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


open Cut
namespace Mixed.Phys
variable {k : Fin 3} {b : Fin 11} {c : ℕ} {P : Occurrence}

theorem nativeCost (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (V : (Fin n → Status) → ℚ) (nn : ∀ g,0 ≤ V g)
    (pay : Native.Paid k n b c P V)
    (Q : ℕ → Scalar) (rows : GridRows (Event.width k) n b Q)
    (last : ∀ i j g w, Tracks b.val g w →
      Native.last b c (Event.width k) V i j g ≤ Q b.val i j w) :
    occurrenceCost P k n ≤ Load.unitCap k * starting (Event.width k) n false (Q 0) := by
  refine cost hc hp (fun z => Native.partialBill c z b V)
    (Native.exitBill b c (Event.width k) V) (Native.last b c (Event.width k) V)
    ?_ (fun z d i g _ => (Native.stencilEq z d i g).le) (Native.stencilFresh _) ?_ Q rows last
  · intro z
    exact ⟨resamplePos P z, Native.partialBillPos nn z, Native.conditioned hn hc hp nn pay z⟩
  intro i j g _
  exact (Native.stencilMean _ i g).le

#print axioms nativeCost
end Mixed.Phys
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
