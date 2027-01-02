import Uniform2754OrdinaryHistoryProbeSwap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


section
def through (x : Site) (v : Bits 4) : ℕ → Site
  | 0 => x
  | n+1 => step (through x v n) (if h : n<4 then v ⟨n,h⟩ else false)

variable (k : Fin 3) (i : Fin 11) (c : Core k) (r : Ticket) (D : Finset Atom)

theorem throughEq (n : ℕ) (hn : n ≤ 4) :
    (routeOf k c).site (4*i.val+n) =
    through ((routeOf k c).site (4*i.val)) (letter k i c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,Path.follows,ih (by omega),through,dif_pos (by omega : n<4)]
    exact congrArg (step _) (letterDir k i c ⟨n,by omega⟩)

def transferRate (x : Site) (v : Bits 4) :=
  avg fun z : Fin (radix i.val) => Masks.ind (∀ d : Fin 4, let t := 4*i.val+d.val
    safeTurn k r D t (through x v d.val) (v d) (digitAt _ z t))

theorem rateAt :
    clearRate k r D (routeOf k c) i =
    transferRate k i r D ((routeOf k c).site (4*i.val)) (letter k i c) := by
  apply congrArg avg
  funext z
  apply congrArg Masks.ind
  apply propext
  apply forall_congr'
  intro d
  dsimp only
  rw [letterDir k i c d,throughEq k i c d.val (by omega)]

theorem older (v : Bits 4) {a : Fin 11} (ha : a.val < i.val) :
    clearRate k r D (routeOf k (redraw k i c v)) a = clearRate k r D (routeOf k c) a := by
  rw [rateAt,rateAt,redrawPos _ _ _ _ _ (by omega)]
  have e : letter k a (redraw k i c v) = letter k a c := by
    funext d
    rw [←letterDir,←letterDir,redrawPast _ _ _ _ _ (by omega)]
  rw [e]

def via (F : Site → ℚ) (x : Site) :=
  avg fun v : Bits 4 => transferRate k i r D x v * F (through x v 4)
end

section
variable (k : Fin 3) (r : Ticket) (D : Finset Atom)
def beforeWords (n : ℕ) := univ.filter fun b : Fin 11 => b.val < n
def pastWords (n : ℕ) (c : Core k) :=
  ∏ b ∈ beforeWords n,clearRate k r D (routeOf k c) b

def partialCost (n : ℕ) (F : Site → ℚ) :=
  avg fun c : Core k => pastWords k r D n c * F ((routeOf k c).site (4*n))

theorem peel (i : Fin 11) (F : Site → ℚ) :
    partialCost k r D (i.val+1) F = partialCost k r D i.val (via k i r D F) := by
  unfold partialCost
  rw [refresh k i]
  apply congrArg avg
  funext c
  rw [via,←avgTimes]
  apply congrArg avg
  funext v
  have e : beforeWords (i.val+1) = insert i (beforeWords i.val) := by
    ext a
    simp only [beforeWords,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  have h : pastWords k r D i.val (redraw k i c v) = pastWords k r D i.val c :=
    prod_congr rfl (fun a ha => older k i c r D v (mem_filter.mp ha).2)
  have g : pastWords k r D (i.val+1) (redraw k i c v) =
      clearRate k r D (routeOf k (redraw k i c v)) i * pastWords k r D i.val c := by
    rw [←h,pastWords,pastWords,e,prod_insert (by simp [beforeWords])]
  rw [g,rateAt,show 4*(i.val+1)=4*i.val+4 by omega,throughEq k i _ 4 le_rfl,
    recover,redrawPos _ _ _ _ _ le_rfl]
  ring

def tableStep : ℕ → Site → ℚ
  | 0 => clearEnd k r D
  | n+1 => via k ⟨10-n,by omega⟩ r D (tableStep n)

theorem backwards (n : ℕ) (hn : n ≤ 11) :
    partialCost k r D (11-n) (tableStep k r D n) = corePrice k r D := by
  induction n with
  | zero =>
    have h : beforeWords 11 = univ := by ext a;simp [beforeWords]
    simp only [partialCost,pastWords,Nat.sub_zero,h,tableStep,corePrice]
    <;> rfl
  | succ n ih =>
    rw [tableStep,show 11-(n+1)=10-n by omega,←peel k r D ⟨10-n,by omega⟩]
    have e : (⟨10-n,by omega⟩:Fin 11).val+1=11-n := by dsimp;omega
    rw [e]
    exact ih (by omega)

def startVertex (k : Fin 3) (x : Fin (Event.width k)) : Site :=
  ⟨x.val,lt_of_lt_of_le x.isLt ((Event.limits k).2.trans (by decide))⟩

theorem dpPrice : corePrice k r D =
    avg (fun x => tableStep k r D 11 (startVertex k x)) := by
  rw [←backwards k r D 11 le_rfl,partialCost,avgProd]
  apply congrArg avg
  funext x
  change avg (fun y : Bits 44 => pastWords k r D 0 (x,y) * tableStep k r D 11 (startVertex k x)) = _
  simp [pastWords,beforeWords,avgConst]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

def branches (i : ℕ) :=
  univ.image fun x : Bits (45-i) => Probe.later i (List.ofFn x)

theorem onBranches (i : ℕ) (ys : List Bool) (e : ys.length=45-i) :
    Probe.later i ys ∈ branches i := by
  unfold branches
  rw [←e]
  exact mem_image.mpr ⟨ys.get,mem_univ _,by simp⟩

def probes (j : ℕ) (b : Bool) :=
  ((range j).biUnion fun i => univ.image (Probe.early i)) ∪
  ((Ico j 44).biUnion branches) ∪ univ.image Probe.last ∪
  (if b then {Probe.early j false} else ∅)

theorem allProbes (j : ℕ) (b : Bool) (q : Probe) : q ∈ probes j b ↔ selected j b q := by
  unfold probes selected
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · left
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
          obtain ⟨_,_,rfl⟩ := mem_image.mp h
          exact mem_range.mp hi
        obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
        obtain ⟨_,_,rfl⟩ := mem_image.mp h
        exact ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2,List.length_ofFn⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact trivial
    split at h
    · exact Or.inr ⟨by assumption,mem_singleton.mp h⟩
    simp at h
  rintro (h|⟨rfl,rfl⟩)
  · apply mem_union_left
    cases q with
    | early i u =>
      exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨i,mem_range.mpr h,mem_image.mpr ⟨u,mem_univ u,rfl⟩⟩))
    | later i ys =>
      exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨h.1,h.2.1⟩,onBranches i ys h.2.2⟩))
    | last i => exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)
    | cover => exact False.elim h
  simp

def completeScreen (j : ℕ) : Screen j := ⟨probes j, fun b q h => (allProbes j b q).mp h⟩

#print axioms allProbes

variable (k : Fin 3) (j : ℕ) (r : Ticket)
theorem fullProjection (hj : j<44) (n : ℕ) (x : Claims) :
    billFrom k j r x n = probeProjected k j r (probes j) n x := by
  induction n generalizing x with
  | zero =>
    rw [billFrom,atZero,splitLoss _ _ hj]
    apply sum_congr rfl
    intro b _
    have e : ((probes j b).filter fun q => ¬x q) = ∅ ↔ ∀ q,selected j b q → x q := by
      constructor
      · intro f q h
        by_contra no
        have a : q ∈ ((probes j b).filter fun q => ¬x q) := mem_filter.mpr
          ⟨(allProbes j b q).mpr h,no⟩
        simp [f] at a
      intro f
      apply eq_empty_of_forall_notMem
      intro q h
      exact (mem_filter.mp h).2 (f q ((allProbes _ _ _).mp (mem_filter.mp h).1))
    rw [unpaid,probeSweep]
    by_cases h : x (.early j b) <;> simp [Masks.ind,h,firstLoss,e]
  | succ n ih =>
    rw [billStep]
    simp_rw [ih]
    unfold probeProjected
    rw [avgSeries]
    exact sum_congr rfl fun b _ => (advance _ _ _ _ _ _ _).symm
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
