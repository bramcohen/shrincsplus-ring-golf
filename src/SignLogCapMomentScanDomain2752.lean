import SignAdaptiveMoment2752
import SignLogCapMomentFreshInstalled2752

/-! FreshScanDomain2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace FreshCut

open scoped BigOperators
variable (sk : SecretKey)

def withScans (D : Finset Query) : Finset Query :=
  D ∪ univ.biUnion fun m : Message =>
    (univ : Finset SaltWire.Salt).image (SaltWire.message (zM sk m))

theorem scan_mem (D : Finset Query) (m : Message)
    (i : ℕ) (g : withScans sk D → BitVec 256) :
    scanQuery sub sk i ((m,g) : Sample (withScans sk D)) ∈ withScans sk D := by
  let x : Sample (withScans sk D) := (m,g)
  obtain ⟨salt,eq⟩ := index_mem_message (entryOf sub sk x) (hashOf x) i
  exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨m,mem_univ _,
    mem_image.mpr ⟨salt,mem_univ _,eq⟩⟩))

def baseDomain : Finset Query :=
  footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ∪
    univ.biUnion fun m : Message =>
      footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _)

abbrev scanDomain := withScans sk (baseDomain sk)

theorem tree_cover :
    footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ⊆ scanDomain sk :=
  fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inl h)))

theorem sign_cover (m : Message) :
    footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ scanDomain sk :=
  fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inr
    (mem_biUnion.mpr ⟨m,mem_univ _,h⟩))))

#print axioms scan_mem
#print axioms tree_cover
#print axioms sign_cover

end FreshCut
end
end Alias29.U2752.LogCap.Price
