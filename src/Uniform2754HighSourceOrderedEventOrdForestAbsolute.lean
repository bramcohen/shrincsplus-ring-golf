import Uniform2754HighSourceOrderedEventOrdForestEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

variable (path : ℕ → Site) (hp : ∀ s, path (s+1) = step (path s) ((rows h).bits s))

def absolute (t : ℕ) :=
  background param.q (rowR param.u param.z) (Frow (ForestMass.weight param))
    (fullRoots path b) (rowA param) (rowB param) 46 t

include hp in
theorem absolute_bound (i : Fin 31) (z : Site) :
    0 ≤ absolute h path (i.val+11) z *
      (1+(rowB param (i.val+11) : ℝ)) * (kapF i.succ : ℝ) ∧
    absolute h path (i.val+11) z *
      (1+(rowB param (i.val+11) : ℝ)) * (kapF i.succ : ℝ) ≤
        (env h i (cc z - cc (path (i.val+11))) : ℝ) := by
  unfold absolute
  rw [background_eq param path b hp (by omega),rowB_eq param (by omega)]
  simpa only [off,cc,mul_sub] using orphan_envelope h i (off path (i.val+11) z)

include hp in
theorem absolute_background (i : Fin 31) :
    Date.Local.Background (kapF i.succ)
      (fun c => env h i (c - cc (path (i.val+11))))
      (kapF i.succ : ℝ) (1+(rowB param (i.val+11) : ℝ)) (absolute h path (i.val+11)) :=
  ⟨by unfold kapF; positivity, le_rfl,
    fun z => (absolute_bound h path hp i z).1, fun z => (absolute_bound h path hp i z).2⟩

theorem root_pair (i : Fin 31) :
    (kids (fullRoots path b (i.val+10))).image cc ⊆
      Date.pair (2*cc (rt path b (i.val+9))-2) := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨y,hy,j,rfl⟩ := (mem_kids _ _).mp hz
  rw [fullRoots,if_pos (by omega),Finset.mem_singleton] at hy
  rw [hy,cc_step]
  simp only [Date.pair,Finset.mem_insert,Finset.mem_singleton]
  cases j
  · right
    simp
  · left
    simp

#print axioms absolute_background
#print axioms root_pair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
