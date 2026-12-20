import Uniform2754HighSourceOrderedEventOrdRecurMet

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset Date Date.Recur
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem Date.Recur.path_eq (i : Fin 31) (hill : Bool) (x t : C) :
    envelope i (path i hill) x t = envelope i hill x t := by
  by_cases hi : i = 0
  · simp [path,hi]
  have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
  funext c
  simp [envelope,Input.env,Input.bg,hn]

/-- The two numerical sweeps and the cyclic layout provide every local
certificate. Only the actual forest background and the geometric inputs
remain to be supplied for a date. -/
theorem Date.Recur.plan_exists (i : Fin 31) (hill : Bool) (x t : C) (hf : Aligned x t) :
    Nonempty (Date.Local.Plan (kapF i.castSucc) (kapF i.succ) (envelope i hill x t) x t) := by
  rw [← path_eq i hill x t]
  refine ⟨⟨?_,arcs hf,?_⟩⟩
  · intro busy
    cases busy
    · exact Input.Layout.miss x t (miss_cases i hill false) rfl hf
    · exact Input.Layout.miss x t (miss_cases i hill true) rfl hf
  · intro pick
    apply Classical.choice
    obtain ⟨n,hn,d,hd⟩ := Input.Layout.choose_layout x t hf pick i (path i hill)
    exact ⟨d.met x t (meet_cases i hill hn) pick hd⟩

theorem sliceStep_K0_envelope (i : Fin 31) (hill : Bool) (p t : C)
    {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site}
    (h : Date.Local.Background (kapF i.succ) (Date.Recur.envelope i hill (2*p-2) t) kapt B orph)
    (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t) :
    SliceStep 6 (kapF i.castSucc:ℝ) kapt 6 (↑(8628/100000 : ℚ)) B
      (window (p+1023) 4) (window (t+1023) 4) orph rootKid curRS nxtRS :=
  sliceStep_K0_local (zero_le_one.trans (kapF_ge_one i.castSucc)) h p t hR hf
    (Classical.choice (Date.Recur.plan_exists i hill _ _ hf))

#print axioms Date.Recur.plan_exists
#print axioms sliceStep_K0_envelope
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
