import Alias29PinEndRate
import Alias29PinEndLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paired Finset PhysicalRanks Cover
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
variable {H X : Type} {p : X → Path} {S : Finset X} {M : ℚ} {w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status} {x : X} {r : Run}
theorem endAge (old : Paired.History p key w S 9 M g) (hx : x ∈ S)
    (runs : Models8 (p x) w r) (toll : r.toll=1) : oldEnough (36+r.first8) g := by
  obtain ⟨_,l,v⟩ := Run.span8 runs.1 (by rintro rfl;contradiction)
  have d := Run.arriving8 runs.1 toll
  rw [←runs.2 _ (l.trans_le v)] at d
  have e := (arrivalEq (p x) w (36+r.first8)).mp d
  cases g with
  | pending => trivial
  | centered =>
    exact (noCenterAlias ((old.1 _ hx).mpr rfl) (by omega : r.first8 ≤ 9) (usedAlias _ _ e)).elim
  | released a i rad m =>
    obtain ⟨_,ha,hi,ok,k,_⟩ := old.2
    have h := k _ hx
    have q : Demand (p x) w (36+r.first8) := Or.inl e
    rw [show 36+r.first8=4*a+i+1+(36+r.first8-(4*a+i+1)) by omega] at q
    have b := ageDemand h q
    have z := ok.1
    change 4*a+i+1+8 ≤ 36+r.first8
    omega
theorem markAge {a : H → Path} {c : H → Column} {b : Column} {R : Ranks H} {l : Rows H}
    (e : exactRows (fun j => completePath (a j) (c j)) (completePath w b) R l)
    (s : Slot l) (old : Paired.History p key w S 9 M g) (hx : x ∈ S)
    (xy : p x=a (item l s).key) : oldEnough (min (stamped w l s).1 44) g := by
  have dark := (e.free s).1 0 (by decide)
  change slot _ _ 36 0=.silent at dark
  rw [extSlot _ _ _ _ (by decide)] at dark
  cases g with
  | pending => trivial
  | centered =>
    have z := (old.1 _ hx).mpr rfl
    rw [xy] at z
    have f := (sameCenter _ w 36 0).mpr z
    rw [dark] at f
    contradiction
  | released d i rad m =>
    obtain ⟨_,hd,hi,ok,k,_⟩ := old.2
    have rel := k _ hx
    rw [xy] at rel
    have rel' : Released (completePath (a (item l s).key) (c (item l s).key))
        (completePath w b) (4*d+i+1) rad := by
      unfold Released
      rw [unchangedSite _ _ (by omega),unchangedSite _ _ (by omega)]
      exact rel
    have z := halfSmall (e.active s) (List.get_mem _ s.2)
    have y := limits (i:=36+s.1.val) (j:=(item l s).i) (x:=(item l s).x)
      (rev:= !(completePath w b).dir (36+s.1.val)) (by omega) rel' z.2.1
    have hr := ok.1
    have h := y.1 (by omega)
    change 4*d+i+1+8 ≤ min (36+s.1.val+1+(item l s).i) 44
    omega
#print axioms endAge
#print axioms markAge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
