import Uniform2752InteriorJointFloor

/-! JointEdges2752. Supported edges determine flag labels and side. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ}

def enter (t : Trace11) (i : Fin 11) := vert t.1 t.2 i.castSucc

def EdgeLive (L : Trace11 → Prop) (b : ℕ) (s x : State) : Prop :=
  ∃ t, L t ∧ ∃ i : Fin 11, i.val = b ∧ enter t i = s ∧ t.2 i = x

def labels (b : ℕ) : List ℕ :=
  if b ≤ 9 then List.range (2 ^ min 3 b) else [0,2,4,6]

theorem labelsNodup (b : ℕ) : (labels b).Nodup := by
  unfold labels
  split
  · exact List.nodup_range
  · decide

def rightBit (x : State) := decide (x.2.1.val % 2 = 1)

theorem sideSmall (x : Desc k q) (b : ℕ) : sideBit x b ≤ 1 := by
  unfold sideBit
  split
  · dsimp only
    split <;> decide
  · decide

private theorem nextFlag (x : Desc k q) (b : ℕ) :
    (flag x (b+1)).val = (2*(flag x b).val + sideBit x b)%8 := rfl

theorem labelAt (x : Desc k q) (b : ℕ) (hb : b < 11) : (flag x b).val ∈ labels b := by
  unfold labels
  split
  · rw [List.mem_range]
    by_cases h : b < 3
    · have h0 := sideSmall x 0
      have h1 := sideSmall x 1
      interval_cases b <;> simp only [nextFlag,show (flag x 0).val = 0 from rfl] <;>
        norm_num <;> omega
    · rw [min_eq_left (by omega : 3 ≤ b)]
      exact (flag x b).isLt
  · have e : b = 10 := by omega
    subst b
    rw [quiet_flag x 9 (by decide)]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private theorem nextAddr (S : Source k q) (c : Case) (t : Trace11)
    (live : supported S.family c t) (i : Fin 11) :
    (addr (i.val+1) (t.2 i)).flag = (t.2 i).2.1.val := by
  have ok : ¬ (i.val+1 = 11 ∧ ¬goodEnd (t.2 i)) := by
    rintro ⟨h,bad⟩
    have eq : i.succ = Fin.last 11 := Fin.ext h
    have hit := terminal_good S.bounds live
    rw [← eq,vert,Fin.cons_succ] at hit
    exact bad hit
  unfold addr
  rw [if_neg ok]

theorem edgeFlags (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) :
    (addr b s).flag ∈ labels b ∧
    (addr (b+1) x).flag = (2*(addr b s).flag + (rightBit x).toNat)%8 := by
  obtain ⟨t,ht,i,rfl,rfl,rfl⟩ := live
  rw [nextAddr S c t ht i]
  obtain ⟨y,hy,_⟩ := ht
  have eq : trace c y = t := (mem_filter.mp hy).2
  subst t
  have e : (addr i.val (enter (trace c y) i)).flag = (flag y i.val).val := by
    unfold addr
    rw [if_neg (by omega)]
    exact congrArg Fin.val (trace_vertex y c i.castSucc).2.1
  rw [e]
  refine ⟨labelAt y _ i.isLt,?_⟩
  change (flag y (i.val+1)).val =
    (2*(flag y i.val).val + (decide ((flag y (i.val+1)).val % 2 = 1)).toNat)%8
  rw [nextFlag]
  have small := sideSmall y i.val
  by_cases bit : (2*(flag y i.val).val + sideBit y i.val)%8%2 = 1
  · rw [decide_eq_true bit,Bool.toNat_true]
    omega
  · rw [decide_eq_false bit,Bool.toNat_false]
    omega

def edgeRows (L : Trace11 → Prop) (w : Weight) : Weight := fun b s x =>
  if EdgeLive L b s x then w b s x else 0

theorem edgeQuote {S : Source k q} {c : Case} {u : Trace11} {g : ℕ → ℚ} {w : Weight}
    {L : Trace11 → Prop} (live : L u) (paid : ScalarQuote S c u g w) :
    ScalarQuote S c u g (edgeRows L w) := by
  have eq : rowPrice k q u g (edgeRows L w) = rowPrice k q u g w := by
    funext i
    exact if_pos (show EdgeLive L i.val (enter u i) (u.2 i) from ⟨u,live,i,rfl,rfl,rfl⟩)
  unfold ScalarQuote
  rw [eq]
  exact paid

theorem edgeDate {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ} {p : Inputs}
    {n : ℕ} {G : ℕ → ℕ → ℚ} {w : Weight} (L : Trace11 → Prop) {j : Fin 11}
    {b : ℕ} {s : State} (nn : ∀ x, 0 ≤ w b s x)
    (date : PhysicalDate phys H p (scaled (program n q G w) j handoff) addr b s) :
    PhysicalDate phys H p (scaled (program n q G (edgeRows L w)) j handoff) addr b s := by
  refine lowerDate ?_ rfl date
  intro x
  have pos : 0 ≤ (if b = j.val then handoff else 1) := by
    split <;> norm_num [handoff]
  simp only [scaled,program,edgeRows]
  by_cases h : EdgeLive L b s x
  · rw [if_pos h]
    exact ⟨div_nonneg (nn x) pos,le_rfl⟩
  · rw [if_neg h,zero_div]
    exact ⟨le_rfl,div_nonneg (nn x) pos⟩

theorem edgeStep (S : Source k q) (c : Case) {phys : PhysicalRow} {p : Inputs}
    {b n : ℕ} {fi : FlagIn} {op : Op} {W : QFlags} {s : State} {v : State → ℚ}
    {mode : ℕ} (ad : (addr b s).flag = fi.f)
    (stored : (mode,op) ∈ (0,fi.plain)::fi.locals) (nn : ∀ x, 0 ≤ v x)
    (cost : ∀ j m, (sidePair addr b rightBit v (mark b s) j m).Below
      (phys b fi.f mode (index b n) j m))
    (hit : ∀ x, v x ≠ 0 → EdgeLive (supported S.family c) b s x)
    (link : ∀ x, v x ≠ 0 → p.flagsAt (b+1) (addr (b+1) x).change = W) :
    Nonempty (PhysicalStep phys p addr b n fi op W v (mark b s)) := by
  refine ⟨⟨mode,stored,rightBit,nn,cost,fun x hx => ⟨link x hx,?_⟩⟩⟩
  rw [← ad]
  exact (edgeFlags S c b s x (hit x hx)).2

#print axioms edgeFlags
#print axioms edgeQuote
#print axioms edgeDate
#print axioms edgeStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
