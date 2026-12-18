import Uniform2754ImagesCacheRead
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (merkleNodeOf)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
variable (h g : Table) (w : Width) (p : Position) (o : Fin 64) (x : Base × Base)
def ownerKey (l r : List Label) (k : Fin (rootCount w)) : Packet :=
  let y : Root := ⟨p,o,fetch l (rootTickets w k).1,fetch r (rootTickets w k).2⟩
  ⟨y.packet,y.bound⟩
def ownerKeys (t : ℕ) :=
  let a := extensions (HSize w) t
  let l := halfCache h w p (sub o 0) x.1 ((a+1)/2)
  let r := halfCache h w p (sub o 1) x.2 (a/2)
  ((List.finRange (rootCount w)).take t).map (ownerKey w p o l r)

theorem ownerStable (t : ℕ) (e : ∀ k ∈ leafTrace h w p o x t,h k = g k) :
    ownerKeys h w p o x t = ownerKeys g w p o x t := by
  let a := extensions (HSize w) t
  have l := sideReads h g w p (sub o 0) x.1 ((a+1)/2)
    (fun k hk => e k (List.mem_append_left _ hk))
  have r := sideReads h g w p (sub o 1) x.2 (a/2)
    (fun k hk => e k (List.mem_append_right _ hk))
  dsimp only [ownerKeys]
  rw [l,r]
theorem ownerExact (t : ℕ) :
    (ownerKeys h w p o x t).map (merkleNodeOf ∘ h) =
      (labels (actualRoot h w p o x)).take t := by
  rw [← leafExact]
  dsimp only [ownerKeys,leafRun]
  rw [List.map_map]
  rfl
#print axioms ownerStable
#print axioms ownerExact
end
end Uniform2754.Calls.Wire.Opening
