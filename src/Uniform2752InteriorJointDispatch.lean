import Uniform2752InteriorJointCarry
import Uniform2752InteriorJointCounts
import Uniform2752InteriorJointSievePrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000

section
abbrev Src (p : Inputs) (b : ℕ) :=
  ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2

def opMode (j b d : ℕ) := if nextCode j b d = 0 then d else 0

theorem sourceMode (k : Fin 3) (q : ℕ) (c : Case) (a : Dated.Data)
    (b : ℕ) (hb : b < 11) (fi : FlagIn) (hf : fi ∈ (Dated.matrixBlock c a b).flags)
    {d : ℕ} {op : Op} {W : QFlags}
    (src : Src (Dated.inputs k q c a) b fi d op W) :
    (opMode c.2.2 b d,op) ∈ (0,fi.plain)::fi.locals ∧
      (d = 0 → op = fi.plain ∧ W = ((Dated.inputs k q c a).stateAt (b+1)).1) := by
  cases src with
  | plain => simp [opMode,nextZero]
  | @old d W h =>
    obtain ⟨_,ok⟩ := Dated.stateCodes k q c a (b+1) (by omega)
    obtain ⟨t,ht,slot⟩ := ok d (List.mem_map_of_mem h)
    have nz : d ≠ 0 := by unfold Dated.Slot at slot; omega
    rw [opMode,nextCode,decode slot,if_pos ht,if_neg nz]
    exact ⟨List.mem_cons_self,fun e => (nz e).elim⟩
  | @localOp d op h =>
    obtain ⟨l,hl,slot⟩ := (Dated.localKeys c a b fi hf).2 d (List.mem_map_of_mem h)
    have nz : d ≠ 0 := by unfold Dated.Slot at slot; omega
    rw [opMode,nextCode,decode slot,if_neg (by omega),if_pos rfl]
    exact ⟨List.mem_cons_of_mem _ h,fun e => (nz e).elim⟩

variable {k : Fin 3} {q : ℕ}

structure RowCost (S : Source k q) (c : Case) (phys : PhysicalRow)
    (b : ℕ) (s : State) (d : ℕ) (v : State → ℚ) : Prop where
  pos : ∀ x, 0 ≤ v x
  live : ∀ x, v x ≠ 0 → EdgeLive (supported S.family c) b s x
  paid : ∀ j m, (sidePair addr b rightBit v (mark b s) j m).Below
    (phys b (addr b s).flag (opMode c.2.2 b d) (index b s.2.2.1.val) j m)

theorem modeStep {S : Source k q} {c : Case} {phys : PhysicalRow}
    {b : ℕ} {s : State} {d : ℕ} {v : State → ℚ} {a : Dated.Data}
    (hb : b < 11) (fi : FlagIn) (hf : fi ∈ (Dated.matrixBlock c a b).flags)
    (ad : (addr b s).flag = fi.f) {op : Op} {W : QFlags}
    (src : Src (Dated.inputs k q c a) b fi d op W)
    (row : RowCost S c phys b s d v)
    (dest : ∀ x, v x ≠ 0 → (addr (b+1) x).change = nextCode c.2.2 b d) :
    Nonempty (PhysicalStep phys (Dated.inputs k q c a) addr b s.2.2.1.val fi op W v
      (mark b s)) := by
  refine edgeStep S c ad (sourceMode k q c a b hb fi hf src).1 row.pos ?_ row.live ?_
  · rw [← ad]
    exact row.paid
  · intro x hx
    rw [dest x hx]
    exact sourceRead k q c a b hb fi hf src

theorem ordinaryDate {S : Source k q} {c : Case} {phys : PhysicalRow}
    {b : ℕ} {s : State} {v : State → ℚ} {a : Dated.Data} {H : ℕ → ℕ → ℕ → ℚ}
    {g : Program State} (marks : g.mark b s = mark b s)
    (hb : b < 11) (ord : b ≠ c.2.2/4)
    (nd : ((Dated.matrixBlock c a b).flags.map FlagIn.f).Nodup)
    (fi : FlagIn) (hf : fi ∈ (Dated.matrixBlock c a b).flags)
    (ad : (addr b s).flag = fi.f) {op : Op} {W : QFlags}
    (src : Src (Dated.inputs k q c a) b fi (addr b s).change op W)
    (row : RowCost S c phys b s (addr b s).change v)
    (up : ∀ x, g.w b s x ≤ scale b s.2.2.1.val * v x) :
    PhysicalDate phys H (Dated.inputs k q c a) g addr b s := by
  have atB := Dated.atBlock k q c a (10-b) (by omega)
  rw [show 10-(10-b) = b by omega] at atB
  obtain ⟨step⟩ := modeStep hb fi hf ad src row
    (fun x hx => ordinaryCode S c b s x (row.live x hx) ord)
  rw [← marks] at step
  refine PhysicalDate.ordinary ?_ atB nd hf ?_ (Dated.uniqueCodes k q c a b hb fi hf) src
    (sourceMode k q c a b hb fi hf src).2 step up
  · rw [← ad]
    simp [addr,show b ≠ 11 by omega]
  · change decide (b = c.2.2/4) = false
    exact decide_eq_false ord
end

variable {k : Fin 3} {q : ℕ}

def Dispatch (S : Source k q) (c : Case) (a : Dated.Data) (m : ℕ → Dated.Menu)
    (phys : PhysicalRow) (g : Program State) (b : ℕ) (s : State) : Prop :=
  let A := Dated.fill q c a m
  let p := Dated.inputs k q c A
  let n := s.2.2.1.val
  let d := (addr b s).change
  (∀ y, g.w b s y = 0) ∨
    ∀ fi ∈ (Dated.matrixBlock c A b).flags, (addr b s).flag = fi.f →
      if b = c.2.2/4 then
        ∃ v : ℕ → State → ℚ,
          (∀ e ∈ (alternatives p b fi).map Prod.fst, RowCost S c phys b s e (v e) ∧
            ∀ y, v e y ≠ 0 → (addr (b+1) y).change = nextCode c.2.2 b e) ∧
          ∀ y, g.w b s y ≤ scale b n * mixture (alternatives p b fi)
            (Dated.sieveRate q (m fi.f) n) (fun dv => v dv.1) y
      else
        d ∈ (alternatives p b fi).map Prod.fst ∧
          ∃ v : State → ℚ, RowCost S c phys b s d v ∧ ∀ y, g.w b s y ≤ scale b n * v y

theorem dispatchDate (S : Source k q) (c : Case) (a : Dated.Data) (m : ℕ → Dated.Menu)
    (phys : PhysicalRow) (g : Program State) (b : ℕ) (s x : State)
    (hb : b < 11) (live : EdgeLive (supported S.family c) b s x)
    (shape : (a.flags b).map Dated.Flag.f = labels b) (marks : g.mark b s = mark b s)
    (h : Dispatch S c a m phys g b s) :
    PhysicalDate phys (Dated.quote (Dated.tariff q m (c.2.2/4)))
      (Dated.inputs k q c (Dated.fill q c a m)) g addr b s := by
  rcases h with dead|active
  · exact .inactive dead
  have key := (edgeFlags S c b s x live).1
  rw [← shape,← Dated.filledLabels q c a m b] at key
  obtain ⟨fi,hf,label⟩ := List.mem_map.mp key
  have test := active fi hf label.symm
  by_cases first : b = c.2.2/4
  · rw [if_pos first] at test
    obtain ⟨v,rows,up⟩ := test
    have atS : addr b s = ⟨0,fi.f,s.2.2.1.val⟩ := by
      rw [label,← firstCode S c b s x live first]
      simp [addr,show b ≠ 11 by omega]
    have nd : ((a.flags b).map Dated.Flag.f).Nodup := by rw [shape]; exact labelsNodup b
    have n := (edgeCounts S c b s x live).1
    rw [← first]
    refine Dated.sieveFirst k q c a m b _ first hb phys g addr s fi (fun dv => v dv.1)
      atS n nd hf ?_ up
    intro e op W src
    have mem : e ∈ (alternatives (Dated.inputs k q c (Dated.fill q c a m)) b fi).map Prod.fst :=
      List.mem_map.mpr ⟨_,src.entry,rfl⟩
    obtain ⟨row,dest⟩ := rows e mem
    rw [marks]
    exact modeStep hb fi hf label.symm src row dest
  · rw [if_neg first] at test
    obtain ⟨hit,v,row,up⟩ := test
    obtain ⟨⟨d,z⟩,mem,eq⟩ := List.mem_map.mp hit
    change d = (addr b s).change at eq
    subst d
    obtain ⟨op,W,src,_⟩ := source_of_change mem
    refine ordinaryDate marks hb first ?_ fi hf label.symm src row up
    rw [Dated.filledLabels,shape]
    exact labelsNodup b

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
