import Alias29ContactsPairFinal
import Alias29ContactsPairSim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
section
variable {H : Type} [Fintype H] [DecidableEq H]
  (w : Path) (g : H → Status) (π : H → Site → ℚ)
  (bound : ∀ j, Bounds (w.site 44) (π j) (g j).live.toNat (g j).guardRate)

def mixed (l : H → Option Bool) (j : H) (s : Site) := endMass w (π j) s (l j)
def filled (j : H) := fill (w.site 44) (g j).live.toNat (g j).guardRate

include bound in
theorem replace (l : H → Option Bool) :
    endTotal w π l ≤ moment (w.site 44) (mixed w (filled w g) l) 1 := by
  have e : endTotal w π l = moment (w.site 44) (mixed w π l) 1 := (momentEq (w.site 44) (mixed w π l) 1).symm
  rw [e]
  apply Masks.replacement
  · intro _;norm_num [PhysicalRanks.uniform]
  · intro h i
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold mixed;cases l h
    · exact (bound h).pos _
    rw [endMass];split <;> norm_num
  · intro h i
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold mixed;cases l h
    · exact fillPositive (bound h) _
    rw [endMass];split <;> norm_num
  · intro h
    unfold draws
    rw [drawSum,drawSum]
    unfold mixed
    cases l h
    · exact (bound h).total.trans (fillSum ..).symm
    rfl
  · intro h i t hit
    have supp : Support ((i.1.val : ℤ)-(w.site 44).val) := touchSupport (affectsTouch hit)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold mixed
    cases l h
    · simp only [endMass,filled]
      by_cases eq : i.1=w.site 44
      · rw [eq,fillCenter]; exact (bound h).center
      rw [(fillFlat (w.site 44) _ _).2 _ eq supp]
      exact (bound h).other _ (loc eq supp)
    exact le_rfl

def fixedAvoid (d o : Bool) (t : Column) (m : Masks.Mask) : ℚ :=
  1 - (Masks.hitsAt realize (fun x => Masks.avoids x (realize 0 t) m)
    (pairSite 0 d o) : ℚ) / 1020

theorem moved (x : Site) (d o : Bool) : pairSite x d o = x + pairSite 0 d o := by
  apply Fin.ext
  cases d <;> cases o <;> simp [pairSite,Fin.val_add]

theorem exactAvoid (x : Site) (d o : Bool) (t : Column) (m : Masks.Mask) :
    (∑ j : Site × Column, Masks.perColumn (fun s => if s = pairSite x d o then 1 else 0) j *
      Masks.silent (realize j.1 j.2) (realize x t) m) = fixedAvoid d o t m := by
  rw [Fintype.sum_prod_type]
  simp_rw [Masks.silentEq,Masks.singleSite realize _ (fun a => Masks.avoids a (realize x t) m)]
  rw [sum_eq_single (pairSite x d o)]
  · simp only [if_true,one_mul,cardColumn,Nat.cast_ofNat,fixedAvoid]
    rw [moved]
    have e : Masks.hitsAt realize (fun a => Masks.avoids a (realize x t) m) (x+pairSite 0 d o) =
        Masks.hitsAt realize (fun a => Masks.avoids a (realize 0 t) m) (pairSite 0 d o) := by
      unfold Masks.hitsAt;congr 1
      refine filter_congr (fun i _ => not_congr ?_)
      exact avoidsAdd x (realize (pairSite 0 d o) i) t m
    rw [e]
  · intro y _ h; simp [h]
  simp

#print axioms replace
#print axioms exactAvoid
end

variable {H : Type} [Fintype H] [DecidableEq H]
  (w : Path) (g : H → Status) (l : H → Option Bool)
def discount (d : Bool) (t : Column) (m : Masks.Mask) (q : Status) : Option Bool → ℚ
  | none => PhysicalRanks.price (oneKey t m) q.live.toNat q.guardRate
  | some o => fixedAvoid d o t m

def mixedCost (d : Bool) :=
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    ∏ j, discount d t m (g j) (l j)

theorem mixedExact :
    moment (w.site 44) (mixed w (filled w g) l) 1 = mixedCost g l (w.dir 43) := by
  unfold moment
  simp only [pow_one]
  rw [Masks.firstMoment]
  unfold mixedCost
  refine sum_congr rfl fun t _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => congrArg _ ?_
  apply prod_congr rfl
  intro j _
  unfold draws decode mixed
  cases l j with
  | none =>
    simp only [endMass,discount,filled]
    rw [←onePrice (w.site 44)]
    have e := Masks.one realize (fun _ _ => rfl) (realize (w.site 44) t) m
      (fill (w.site 44) (g j).live.toNat (g j).guardRate) (g j).guardRate (fillFlat ..)
    simpa only [show (realize (w.site 44) t).x=w.site 44 from rfl,fillCenter] using e
  | some o =>
    exact exactAvoid (w.site 44) (w.dir 43) o t m

theorem validFilled (j : H) :
    Bounds (w.site 44) (filled w g j) (g j).live.toNat (g j).guardRate := by
  have h := validGuard (g j)
  have n := (g j).guardPos
  have c : (0:ℚ)≤(g j).live.toNat := Nat.cast_nonneg _
  refine ⟨?_,fillSum ..,(fillCenter ..).le,?_,h⟩
  · intro s;unfold filled fill;split_ifs <;> linarith
  intro s hs
  have v := regionEnd (w.site 44)
  have a : s ≠ w.site 44 := by rintro rfl;exact v.1 hs
  have b : s ≠ w.site 44+1 := by rintro rfl;exact v.2 hs
  simp [filled,fill,a,b,hs]

def signPath (d : Bool) : Path :=
  ⟨Nat.rec (motive:=fun _ => Site) 0 (fun _ x => step x d),fun _ => d,fun _ => rfl⟩

theorem mixedPositive (d : Bool) : 0 ≤ mixedCost g l d := by
  change 0 ≤ mixedCost g l ((signPath d).dir 43)
  rw [←mixedExact,momentEq]
  apply sum_nonneg
  intro e _
  apply mul_nonneg _ (momentPositive ..)
  apply prod_nonneg
  intro j _
  unfold mixed
  cases l j
  · exact (validFilled (signPath d) g j).pos _
  rw [endMass];split <;> norm_num

def roleFee (d : Bool) :=
  (∏ j, endRate (g j) (l j)) * mixedCost g l d

def finalFee (d : Bool) : Local H := fun incoming seen g =>
  if incoming then ∑ e : Bool ↪ H, roleFee g (lastRole e) d
  else if seen then roleFee g (fun _ => none) d else 0

theorem finiteGuard (u : ℕ) (mark : Marks H) (ok : safe mark) :
    Valid u mark finalFee := by
  have nz (g : H → Status) (l : H → Option Bool) :
      0 ≤ ∏ j, endRate (g j) (l j) := by
    apply prod_nonneg
    intro j _
    cases l j
    · exact zero_le_one
    exact Status.pairPos _
  refine ⟨ok,?_,?_⟩
  · intro d i j a
    unfold finalFee
    split_ifs
    · exact sum_nonneg fun _ _ => mul_nonneg (nz ..) (mixedPositive ..)
    · exact mul_nonneg (nz ..) (mixedPositive ..)
    exact le_rfl
  intro a i j s π b
  have h (l : H → Option Bool) : lastDue a s π l ≤ roleFee s l (a.dir 43) := by
    rw [lastDue,roleFee,←mixedExact]
    exact mul_le_mul_of_nonneg_left (replace a s π b l) (nz ..)
  unfold due finalFee
  split_ifs
  · exact sum_le_sum fun _ _ => h _
  · exact h _
  exact le_rfl

#print axioms finiteGuard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
