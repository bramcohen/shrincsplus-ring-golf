import Uniform2754OrdinaryHistoryProbeRimIndependent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
section
section
section
section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcmatchProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}



variable {b d : Bool}

theorem together (start : a.site 36=w.site 36) (lo : 36≤t) (hi : t≤45)
    (h : Geometry.reaches (w.site 36).val (t-36) x.val)
    (e : Pair (a.site t) (step x b)) : a.site t=x := by
  by_contra ne
  have f : frontier w (t-36) (a.site (36+(t-36))) := by
    rw [Nat.add_sub_of_le lo]
    exact ⟨_,h,(alternate ne e).2⟩
  exact noCenter f (by omega) start

theorem childTogether (start : a.site 36=w.site 36) (lo : 36≤t) (hi : t≤45)
    (e : step (a.site t) b=step (w.site t) d) : a.site t=w.site t ∧ b=d := by
  have u := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at u
  have z := together start lo hi u (b:=d) (e ▸ pairStep _ _)
  rw [z] at e
  exact ⟨z,stepChoice e⟩

theorem aligned (start : a.site 36=w.site 36) (lo : 36≤t) (hi : t≤46) :
    a.site t=w.site t ↔ ∀ i,36 ≤ i → i < t → a.dir i=w.dir i := by
  induction lo with
  | refl =>
    exact ⟨fun _ i g h => False.elim (by omega), fun _ => start⟩
  | @step t ht ih =>
    rw [Path.follows,Path.follows]
    constructor
    · intro e i g h
      obtain ⟨p,q⟩ := childTogether start ht (by omega) e
      by_cases m : i=t
      · exact m ▸ q
      exact (ih (by omega)).mp p i g (by omega)
    intro e
    rw [e t ht (by omega),(ih (by omega)).mpr (fun i g h => e i g (by omega))]
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcdirectProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {j : J} {c : PhysicalRanks.Column}

omit [Fintype J] in
theorem directIff (start : a.site 36=w.site 36) (lo : 36≤t) (hi : t<44)
    {ys : List Bool} (len : ys.length=45-t) :
    serves w ranks a c j (.later t ys) ↔
      (∀ i,36 ≤ i → i < t → a.dir i=w.dir i) ∧
      (a.dir t≠w.dir t ∨ ranks.goal t≤ranks.helper j t) := by
  rw [←aligned start lo (by omega)]
  constructor
  · intro h
    rcases centerDirect ranks start h with ⟨_,m⟩|⟨_,m,k⟩
    · change a.site (t+1)=step (w.site t) (!(w.dir t)) at m
      rw [Path.follows] at m
      obtain ⟨p,q⟩ := childTogether start lo (by omega) m
      exact ⟨p,Or.inl (by rw [q];simp)⟩
    change step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t)) at m
    exact ⟨(childTogether start lo (by omega) m).1,Or.inr k⟩
  rintro ⟨h,k⟩
  refine ⟨lo,hi,len,Or.inl ?_⟩
  by_cases e : a.dir t=w.dir t
  · right
    refine ⟨(),?_,k.resolve_left (not_not.mpr e)⟩
    change step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t))
    rw [h,e]
  left
  refine ⟨(),?_⟩
  change a.site (t+1)=step (w.site t) (!(w.dir t))
  have l : a.dir t= !(w.dir t) := by cases p : a.dir t <;> cases q : w.dir t <;> simp_all
  rw [Path.follows,h,l]
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcGuardProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

omit [Fintype J] in
theorem guardAt {j : J} {c : PhysicalRanks.Column} {i : Fin 4}
    (start : a.site 36=w.site 36) (h : serves w ranks a c j (.last i)) :
    a.site 44=w.site 44 := by
  have cross {b d : Bool} (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) d)) :
      a.site 44=w.site 44 := by
    have u := tapeReach w.site w.dir w.follows 36 (44-36)
    have v := branchStep (w:=w) (t:=44) (b:=b) (by decide) u
    rw [←a.follows] at p
    have q := together start (t:=45) (by decide) (by decide) v p
    rw [a.follows] at q
    exact (childTogether start (by decide) (by decide) q).1
  have last {b d e : Bool} (p : step (step (a.site 44) (a.dir 44)) e =
      step (step (w.site 44) b) d) := cross (b:=b) (d:=d) (p ▸ pairStep _ _)
  have side {b d : Bool} (p : step (a.site 44) b = step (w.site 44) d) :=
    (childTogether start (by decide) (by decide) p).1
  rw [serves] at h
  unfold Masks.supplies at h
  split at h
  · rcases h with h|⟨h,_⟩ <;> exact last h
  split at h
  · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact last h
  rcases h with (h|⟨h,_⟩)|h
  · exact side h
  · exact side h
  exact cross h
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcRouteProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def turn (b : Center.Word) (t : ℕ) : Bool :=
  if h : t-36 < 8 then b ⟨t-36,h⟩ else false

theorem wordExists (b : Center.Word) (w : Path) :
    ∃ a : Path,a.site 36=w.site 36 ∧ tailBits a 0=b := by
  obtain ⟨a,g,k⟩ := routeExist (turn b) 36 (w.site 36)
  refine ⟨a,k,?_⟩
  funext i
  simp [tailBits,g,turn,i.isLt]

theorem turnEq {b : Center.Word} (c : PhysicalRanks.Column) (h : tailBits a 0=b)
    (lo : 36 ≤ t) (hi : t < 44) : (completePath a c).dir t = turn b t := by
  have e := congrFun h (⟨t-36,by omega⟩ : Fin (8-0))
  simp only [tailBits,Nat.add_zero,Nat.add_sub_of_le lo] at e
  simp only [completePath,if_pos hi,turn,dif_pos (show t-36 < 8 by omega),e]

def along (b : Center.Word) (w : Path) (t : ℕ) : Prop :=
  ∀ i,36 ≤ i → i < t → turn b i=w.dir i

theorem alongEq {b : Center.Word} (c : PhysicalRanks.Column) (h : tailBits a 0=b)
    (hi : t ≤ 44) :
    (∀ i,36 ≤ i → i < t → (completePath a c).dir i=w.dir i) ↔ along b w t := by
  apply forall_congr'
  intro i
  refine forall_congr' fun z => forall_congr' fun u => ?_
  rw [turnEq c h z (by omega)]
end

section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcRespondProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def reacts (w : Path) (b : Center.Word) (d : Draw J) : Probe → Prop
  | .later t _ => along b w t ∧ (turn b t≠w.dir t ∨ ranks.goal t≤ranks.helper d.2 t)
  | .last i => along b w 44 ∧ Masks.supplies
      ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ (endAt w ranks.last) i
  | _ => False

omit [Fintype J] in
theorem acts {b : Center.Word} (d : Draw J) (start : a.site 36=w.site 36)
    (bits : tailBits a 0=b) {q : Probe} (h : required q) :
    serves w ranks (completePath a d.1) d.1 d.2 q ↔ reacts ranks w b d q := by
  have e : (completePath a d.1).site 36=w.site 36 := by
    rw [unchangedSite _ _ (by decide : 36 ≤ 44),start]
  cases q with
  | early | cover => exact False.elim h
  | later t ys =>
    rw [directIff ranks e h.1 h.2.1 h.2.2,alongEq d.1 bits h.2.1.le,turnEq d.1 bits h.1 h.2.1]
    rfl
  | last i =>
    have eq := (aligned e (t:=44) (by decide) (by decide)).trans (alongEq d.1 bits le_rfl)
    have p (g : (completePath a d.1).site 44=w.site 44) :
        endAt (completePath a d.1) (ranks.column d.1) =
        ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ := by
      unfold endAt
      rw [g]
      rfl
    constructor
    · intro h
      have g := guardAt ranks e h
      rw [serves,p g] at h
      exact ⟨eq.mp g,h⟩
    rintro ⟨u,g⟩
    rw [serves,p (eq.mpr u)]
    exact g
end

section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcHushProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

omit [Fintype J] in
theorem responds (w : Path) (b : Center.Word) (d : Draw J) (q : Probe) :
    q ∈ Center.bright ranks Seam.Tree.full w b d.1 d.2 ↔ required q ∧ reacts ranks w b d q := by
  rw [Center.bright,mem_filter,fullNeed]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨a,start,bits,k⟩
    exact (acts ranks d start bits h).mp k
  intro k
  obtain ⟨a,start,bits⟩ := wordExists b w
  exact ⟨a,start,bits,(acts ranks d start bits h).mpr k⟩

def quiet (w : Path) (e : Key) (d : Draw J) :=
  (univ : Finset Center.Word).filter fun b =>
    ∀ q ∈ tags e.2 36 e.1.program, ¬ (required q ∧ reacts ranks w b d q)

omit [Fintype J] in
theorem hushEq (w : Path) (e : Key) (d : Draw J) :
    hush ranks w e d = ((quiet ranks w e d).card : ℚ) := by
  simp only [hush,Center.silentWords,quiet,responds ranks w _ d]

theorem meanEq (w : Path) (e : Key) :
    mean v ranks w e = ∑ d : Draw J,(v d.2/1020)*(quiet ranks w e d).card := by
  simp only [mean,hushEq]
end

section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcFirstProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem eventual (b : Center.Word) (w : Path) :
    ∃ t : ℕ,36 ≤ t ∧ (t=44 ∨ turn b t≠w.dir t) :=
  ⟨44,by decide,Or.inl rfl⟩

def firstOff (b : Center.Word) (w : Path) := Nat.find (eventual b w)

variable {b : Center.Word}

theorem firstSpec (b : Center.Word) (w : Path) :
    36 ≤ firstOff b w ∧ firstOff b w ≤ 44 ∧
      (firstOff b w=44 ∨ turn b (firstOff b w) ≠ w.dir (firstOff b w)) := by
  have h := Nat.find_spec (eventual b w)
  exact ⟨h.1,Nat.find_min' (eventual b w) ⟨by decide,Or.inl rfl⟩,h.2⟩

theorem alongIff (hi : t ≤ 44) : along b w t ↔ t ≤ firstOff b w := by
  constructor
  · intro e
    have h := firstSpec b w
    by_contra! g
    exact (h.2.2.resolve_left (by omega)) (e _ h.1 g)
  intro e i u k
  by_contra n
  have m : firstOff b w ≤ i := Nat.find_min' (eventual b w) ⟨u,Or.inr n⟩
  omega

theorem firstIff (lo : 36 ≤ t) (hi : t ≤ 44) :
    firstOff b w=t ↔ along b w t ∧ (t=44 ∨ turn b t≠w.dir t) := by
  rw [alongIff hi]
  constructor
  · rintro rfl
    exact ⟨le_rfl,(firstSpec b w).2.2⟩
  exact fun h => Nat.le_antisymm (Nat.find_min' (eventual b w) ⟨lo,h.2⟩) h.1
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcPrefixProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def bitMenu (w : Path) (t : ℕ) (i : Fin 8) : Finset Bool :=
  if 36+i.val < t then {w.dir (36+i.val)}
  else if 36+i.val = t then {!(w.dir (36+i.val))}
  else univ

theorem turnIndex (b : Center.Word) (i : Fin 8) : turn b (36+i.val)=b i := by
  simp [turn,i.isLt]

theorem firstSet (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) :
    (univ.filter (fun b => firstOff b w=t)) = Fintype.piFinset (bitMenu w t) := by
  ext b
  simp only [mem_filter,mem_univ,true_and,firstIff lo hi,Fintype.mem_piFinset]
  constructor
  · rintro ⟨p,q⟩ i
    unfold bitMenu
    split
    · rename_i h
      rw [mem_singleton,←turnIndex b i]
      exact p _ (by omega) h
    split
    · rename_i h
      rw [mem_singleton,←turnIndex b i,h]
      have d := q.resolve_left (by omega)
      revert d
      cases turn b t <;> cases w.dir t <;> decide
    exact mem_univ _
  intro h
  constructor
  · intro i u v
    have k := h ⟨i-36,by omega⟩
    simp only [bitMenu,Nat.add_sub_of_le u,if_pos v,mem_singleton] at k
    rw [turn,dif_pos (by omega : i-36 < 8)]
    exact k
  by_cases eq : t=44
  · exact Or.inl eq
  right
  have k := h ⟨t-36,by omega⟩
  simp only [bitMenu,Nat.add_sub_of_le lo,lt_self_iff_false,if_false,if_true,mem_singleton] at k
  rw [turn,dif_pos (by omega : t-36 < 8),k]
  simp
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
