import Uniform2752InteriorJointCodes
import Uniform2752InteriorJointEdges

/-! JointCarry2752. Retain the code exactly up to its destination block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Dated Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
noncomputable section

variable {k : Fin 3} {q : ℕ}

def codeDay (j d : ℕ) := j + if d ≤ 6 then d else d-6
def nextCode (j b d : ℕ) := if 4*(b+1) ≤ codeDay j d then d else 0

theorem nextZero (j b : ℕ) : nextCode j b 0 = 0 := by simp [nextCode]

theorem decode {c : Case} {d t : ℕ} (h : Dated.Slot c t d) : codeDay c.2.2 d = t := by
  unfold Dated.Slot at h
  unfold codeDay
  split <;> omega

theorem descNext (y : Desc k q) (b : ℕ) (ord : b ≠ y.date.val/4) :
    (change y (b+1)).val = nextCode y.date.val b (change y b).val := by
  unfold change
  dsimp only
  by_cases low : b < y.date.val/4
  · rw [if_neg (by omega : ¬y.date.val/4 < b+1),if_neg (by omega : ¬y.date.val/4 < b)]
    exact (nextZero _ _).symm
  rw [if_pos (by omega : y.date.val/4 < b+1),if_pos (by omega : y.date.val/4 < b)]
  cases h : y.compulsoryArr with
  | none =>
    try simp only
    split_ifs <;> simp only [nextCode,codeDay,Fin.val_zero] <;> split_ifs <;> omega
  | some p =>
    obtain ⟨t,i⟩ := p
    try simp only
    split_ifs <;> simp only [nextCode,codeDay,Fin.val_zero] <;> split_ifs <;> omega

theorem edgeCodes (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) :
    ∃ y : Desc k q, c.2.2 = y.date.val ∧ (addr b s).change = (change y b).val ∧
      (addr (b+1) x).change = (change y (b+1)).val := by
  obtain ⟨t,ht,i,rfl,rfl,rfl⟩ := live
  have ok : ¬ (i.val+1 = 11 ∧ ¬goodEnd (t.2 i)) := by
    rintro ⟨h,bad⟩
    have eq : i.succ = Fin.last 11 := Fin.ext h
    have hit := terminal_good S.bounds ht
    rw [← eq,vert,Fin.cons_succ] at hit
    exact bad hit
  obtain ⟨y,hy,_⟩ := ht
  obtain ⟨member,eq⟩ := mem_filter.mp hy
  have date : c.2.2 = y.date.val := (mem_filter.mp member).2.2.1
  subst t
  refine ⟨y,date,?_,?_⟩
  · unfold addr
    rw [if_neg (by omega)]
    exact congrArg Fin.val (trace_vertex y c i.castSucc).1
  · unfold addr
    rw [if_neg ok]
    rfl

theorem ordinaryCode (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) (ord : b ≠ c.2.2/4) :
    (addr (b+1) x).change = nextCode c.2.2 b (addr b s).change := by
  obtain ⟨y,date,hs,hx⟩ := edgeCodes S c b s x live
  rw [hx,hs,date]
  exact descNext y b (by omega)

theorem firstCode (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) (fst : b = c.2.2/4) :
    (addr b s).change = 0 := by
  obtain ⟨y,date,hs,_⟩ := edgeCodes S c b s x live
  rw [hs]
  simp [change,show ¬y.date.val/4 < b by omega]

private theorem readCarried (Z : QChanges) (nd : (Z.map Prod.fst).Nodup)
    {d : ℕ} {W : QFlags} (mem : (d,W) ∈ Z) : carried Z d = W := by
  induction Z with
  | nil => simp at mem
  | cons p Z ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [carried]
    have ne : p.1 ≠ d := fun e => nd.1 (e.symm ▸ List.mem_map_of_mem mem)
    simpa [carried,List.find?_cons,ne] using ih nd.2 mem

theorem sourceRead (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (b : ℕ) (hb : b < 11)
    (fi : FlagIn) (hf : fi ∈ (matrixBlock c a b).flags) {d : ℕ} {op : Op} {W : QFlags}
    (src : ChangeSource ((inputs k q c a).stateAt (b+1)).1
      ((inputs k q c a).stateAt (b+1)).2 fi d op W) :
    (inputs k q c a).flagsAt (b+1) (nextCode c.2.2 b d) = W := by
  cases src with
  | plain => simp [Inputs.flagsAt,nextZero]
  | @old d W h =>
    obtain ⟨nd,ok⟩ := stateCodes k q c a (b+1) (by omega)
    obtain ⟨t,ht,slot⟩ := ok d (List.mem_map_of_mem h)
    have nz : d ≠ 0 := by unfold Dated.Slot at slot; omega
    rw [nextCode,decode slot,if_pos ht,Inputs.flagsAt,if_neg nz]
    exact readCarried _ nd h
  | @localOp d op h =>
    obtain ⟨l,hl,slot⟩ := (localKeys c a b fi hf).2 d (List.mem_map_of_mem h)
    rw [nextCode,decode slot,if_neg (by omega),Inputs.flagsAt,if_pos rfl]

#print axioms ordinaryCode
#print axioms firstCode
#print axioms sourceRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
