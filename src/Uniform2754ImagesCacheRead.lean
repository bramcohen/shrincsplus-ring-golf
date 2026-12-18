import Uniform2754ImagesCacheTrace
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
variable (h g : Table) (w : Width) (p : Position)
theorem sideReads (i : Fin 128) (x : Base) (t : ℕ)
    (e : ∀ k ∈ sideTrace h w p i x t,h k = g k) :
    halfCache h w p i x t = halfCache g w p i x t := by
  let a := extensions 5 t
  have eq (b : Bool) (j : ℕ) (u : ∀ k ∈ addresses h j (quarterSites p i x b),h k = g k) :
      cache j (buildQuarter h p i x b) = cache j (buildQuarter g p i x b) :=
    addressRead h g j (quarterSites p i x b) u
  have l := eq false ((a+1)/2) (fun k hk => e k (List.mem_append_left _ (List.mem_append_left _ hk)))
  have r := eq true (a/2) (fun k hk => e k (List.mem_append_left _ (List.mem_append_right _ hk)))
  dsimp only [halfCache]
  rw [←l,←r]
  exact addressRead h g t (halfSites w p i _ _) (fun k hk => e k (List.mem_append_right _ hk))
variable (o : Fin 64) (x : Base × Base)
def leafTrace (t : ℕ) :=
  let a := extensions (HSize w) t
  sideTrace h w p (sub o 0) x.1 ((a+1)/2) ++ sideTrace h w p (sub o 1) x.2 (a/2)
theorem leafTraceLen (t : ℕ) :
    (leafTrace h w p o x t).length = under w t := by
  dsimp only [leafTrace]
  rw [List.length_append,sideTraceLen,sideTraceLen]
  exact leafMeter h w p o x t
#print axioms sideReads
#print axioms leafTraceLen
end
end Uniform2754.Calls.Wire.Opening
