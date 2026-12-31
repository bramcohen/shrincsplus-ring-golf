import Uniform2752InteriorJointEnds
import Uniform2752InteriorBandPhysicalDate

/-! JointCodes2752. Every change key names a unique day. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
noncomputable section

def Slot (c : Case) (t d : ℕ) : Prop :=
  c.2.2 < t ∧ t ≤ c.2.2+6 ∧ (d = t-c.2.2 ∨ d = t-c.2.2+6)

def Future (c : Case) (b d : ℕ) : Prop := ∃ t, 4*b ≤ t ∧ Slot c t d
def CleanAt (c : Case) (b : ℕ) (Z : QChanges) : Prop :=
  (Z.map Prod.fst).Nodup ∧ ∀ d ∈ Z.map Prod.fst, Future c b d

variable {c : Case} {b d : ℕ} {Z : QChanges}

theorem sameDay {s t : ℕ} (hs : Slot c s d) (ht : Slot c t d) : s = t := by
  unfold Slot at *
  omega

theorem emitKeys (c : Case) (b : ℕ) (x : Flag) (l : ℕ) :
    ((emit c b x l).map Prod.fst).Nodup ∧
    ∀ d ∈ (emit c b x l).map Prod.fst, Slot c (4*b+l) d := by
  unfold emit
  dsimp only
  split
  · rename_i h
    have days : 4*b+l ≤ c.2.2+6 := by split at h <;> omega
    cases x.forced l <;> simp [Slot,h.1,days] <;> omega
  · simp

theorem positionKeys (c : Case) (b : ℕ) (x : Flag) (ls : List ℕ) (nd : ls.Nodup) :
    ((ls.flatMap (emit c b x)).map Prod.fst).Nodup ∧
    ∀ d ∈ (ls.flatMap (emit c b x)).map Prod.fst, ∃ l ∈ ls, Slot c (4*b+l) d := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨hn,hs⟩ := ih tail
    obtain ⟨en,es⟩ := emitKeys c b x l
    rw [List.flatMap_cons,List.map_append]
    constructor
    · refine List.nodup_append.mpr ⟨en,hn,?_⟩
      intro d hd e he eq
      subst e
      obtain ⟨j,hj,sj⟩ := hs d he
      have := sameDay (es d hd) sj
      exact miss ((show j = l by omega) ▸ hj)
    · intro d hd
      rcases List.mem_append.mp hd with left|right
      · exact ⟨l,List.mem_cons_self,es d left⟩
      obtain ⟨j,hj,sj⟩ := hs d right
      exact ⟨j,List.mem_cons_of_mem _ hj,sj⟩

theorem localKeys (c : Case) (a : Data) (b : ℕ) (fi : FlagIn)
    (hf : fi ∈ (matrixBlock c a b).flags) :
    (fi.locals.map Prod.fst).Nodup ∧
      ∀ d ∈ fi.locals.map Prod.fst, ∃ l < 4, Slot c (4*b+l) d := by
  unfold matrixBlock Uniform2752InteriorBandMatrix.toBlock block at hf
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hf
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
  simpa only [flagSrc,List.map_map,Function.comp_def,List.mem_range] using
    positionKeys c b x (List.range 4) List.nodup_range

private theorem missed (Z : QChanges) (d : ℕ)
    (h : Z.find? (fun p => p.1 == d) = none) : d ∉ Z.map Prod.fst := by
  induction Z with
  | nil => simp
  | cons p Z ih =>
    by_cases e : p.1 = d
    · simp [List.find?_cons,e] at h
    have tail : Z.find? (fun p => p.1 == d) = none := by simpa [List.find?_cons,e] using h
    simp [Ne.symm e,ih tail]

theorem cleanAdd (clean : CleanAt c b Z) (hd : Future c b d) (f : ℕ) (v : QVec) :
    CleanAt c b (qaddChange Z d f v) := by
  unfold qaddChange
  split
  · have eq : (Z.map fun p => if p.1 == d then (p.1,p.2 ++ [(f,v)]) else p).map Prod.fst =
        Z.map Prod.fst := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply]
      split <;> rfl
    unfold CleanAt
    rw [eq]
    exact clean
  rename_i h
  unfold CleanAt
  rw [List.map_append,List.map_singleton]
  constructor
  · refine List.nodup_append.mpr ⟨clean.1,List.nodup_singleton _,?_⟩
    intro x hx y hy e
    rw [List.mem_singleton.mp hy] at e
    change x = d at e
    exact missed Z d h (e ▸ hx)
  · intro x hx
    rcases List.mem_append.mp hx with old|new
    · exact clean.2 x old
    rw [List.mem_singleton.mp new]
    exact hd

theorem cleanFold (f : ℕ) (xs : List (ℕ × QVec)) (clean : CleanAt c b Z)
    (ok : ∀ d ∈ xs.map Prod.fst, Future c b d) :
    CleanAt c b (xs.foldl (fun z p => qaddChange z p.1 f p.2) Z) := by
  induction xs generalizing Z with
  | nil => exact clean
  | cons x xs ih =>
    exact ih (cleanAdd clean (ok x.1 (by simp)) f x.2)
      (fun d hd => ok d (by simp [hd]))

theorem cleanFlags (r : FlagStepFn) (fs : List FlagIn) (a : QFlags × QChanges)
    (clean : CleanAt c b a.2)
    (ok : ∀ fi ∈ fs, ∀ d ∈ (r fi).2.map Prod.fst, Future c b d) :
    CleanAt c b (fs.foldl (appendFlag r) a).2 := by
  induction fs generalizing a with
  | nil => exact clean
  | cons fi fs ih =>
    rw [List.foldl_cons]
    apply ih
    · exact cleanFold _ _ clean (ok fi List.mem_cons_self)
    · exact fun x hx => ok x (List.mem_cons_of_mem _ hx)

theorem cleanBlock (den front : ℕ) (a : Data) (st : QFlags × QChanges)
    (ok : CleanAt c (b+1) st.2) :
    CleanAt c b (qblockStep den front st (matrixBlock c a b)).2 := by
  let B := matrixBlock c a b
  refine cleanFlags (flagResult den front st B) B.flags ([],[]) (by simp [CleanAt]) ?_
  intro fi hf d hd
  unfold flagResult qflagStep at hd
  dsimp only at hd
  split at hd
  · simp at hd
  · simp only [List.map_map,List.map_append,Function.comp_def,List.mem_append] at hd
    rcases hd with left|right
    · obtain ⟨t,ht,hs⟩ := ok.2 d left
      exact ⟨t,by omega,hs⟩
    · obtain ⟨l,_,hs⟩ := (localKeys c a b fi hf).2 d right
      exact ⟨4*b+l,by omega,hs⟩

theorem stateCodes (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (b : ℕ) (hb : b ≤ 11) :
    CleanAt c b (((inputs k q c a).stateAt b).2) := by
  by_cases endB : b = 11
  · subst b
    change CleanAt c 11 []
    simp [CleanAt]
  have lt : b < 11 := by omega
  have atB := atBlock k q c a (10-b) (by omega)
  rw [show 10-(10-b) = b by omega] at atB
  rw [Inputs.state_step _ lt atB]
  exact cleanBlock _ _ a _ (stateCodes k q c a (b+1) (by omega))
termination_by 11-b
decreasing_by omega

theorem uniqueCodes (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (b : ℕ) (hb : b < 11)
    (fi : FlagIn) (hf : fi ∈ (matrixBlock c a b).flags) :
    ((alternatives (inputs k q c a) b fi).map Prod.fst).Nodup := by
  obtain ⟨hn,hs⟩ := stateCodes k q c a (b+1) (by omega)
  obtain ⟨ln,ls⟩ := localKeys c a b fi hf
  simp only [alternatives,changes,List.map_cons,List.map_append,List.map_map,
    Function.comp_def,List.nodup_cons]
  constructor
  · intro mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨t,_,ht⟩ := hs 0 h
      unfold Slot at ht
      omega
    · obtain ⟨l,_,hl⟩ := ls 0 h
      unfold Slot at hl
      omega
  · refine List.nodup_append.mpr ⟨hn,ln,?_⟩
    intro x hx y hy e
    subst y
    obtain ⟨t,ht,st⟩ := hs x hx
    obtain ⟨l,hl,sl⟩ := ls x hy
    have := sameDay st sl
    omega

#print axioms stateCodes
#print axioms uniqueCodes
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
