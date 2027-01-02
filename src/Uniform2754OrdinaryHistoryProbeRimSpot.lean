import Uniform2754OrdinaryHistoryProbeRimPrefix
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
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcCountProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem firstCount (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) :
    (univ.filter (fun b => firstOff b w=t)).card = 2^(43-t) := by
  rw [firstSet w lo hi,Fintype.card_piFinset]
  have h (i : Fin 8) : (bitMenu w t i).card = if t < 36+i.val then 2 else 1 := by
    unfold bitMenu
    split
    · rw [card_singleton,if_neg (by omega)]
    split
    · rw [card_singleton,if_neg (by omega)]
    rw [if_pos (by omega)]
    decide
  simp_rw [h]
  interval_cases t <;> decide
#print axioms firstCount

def respondAt (w : Path) (d : Draw J) (u : ℕ) : Probe → Prop
  | .later t _ => t ≤ u ∧ (u=t ∨ ranks.goal t≤ranks.helper d.2 t)
  | .last i => 44 ≤ u ∧ Masks.supplies
      ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ (endAt w ranks.last) i
  | _ => False

omit [Fintype J] in
theorem byFirst (w : Path) (b : Center.Word) (d : Draw J) {q : Probe} (h : required q) :
    reacts ranks w b d q ↔ respondAt ranks w d (firstOff b w) q := by
  cases q with
  | early | cover => exact False.elim h
  | last i => rw [reacts,respondAt,alongIff le_rfl]
  | later t ys =>
    rw [reacts,respondAt,alongIff h.2.1.le]
    refine and_congr_right fun u => or_congr ?_ Iff.rfl
    rw [firstIff h.1 h.2.1.le,alongIff h.2.1.le]
    simp only [u,true_and,ne_of_lt h.2.1,false_or]

def allowed (w : Path) (e : Key) (d : Draw J) (u : ℕ) :=
  ∀ q ∈ tags e.2 36 e.1.program, ¬ (required q ∧ respondAt ranks w d u q)

omit [Fintype J] in
theorem quietIff (w : Path) (b : Center.Word) (e : Key) (d : Draw J) :
    b ∈ quiet ranks w e d ↔ allowed ranks w e d (firstOff b w) := by
  simp only [quiet,mem_filter,mem_univ,true_and,allowed]
  apply forall_congr'
  intro q
  exact forall_congr' fun _ => not_congr (and_congr_right (byFirst ranks w b d))
#print axioms quietIff

omit [Fintype J] in
theorem quietCount (w : Path) (e : Key) (d : Draw J) :
    (quiet ranks w e d).card =
      ∑ t ∈ Icc 36 44,if allowed ranks w e d t then 2^(43-t) else 0 := by
  let f := fun b => firstOff b w
  have h : ∀ b ∈ (univ : Finset Center.Word), f b ∈ Icc 36 44 :=
    fun b _ => mem_Icc.mpr ⟨(firstSpec b w).1,(firstSpec b w).2.1⟩
  have a : (quiet ranks w e d).card = ∑ b,if allowed ranks w e d (f b) then 1 else 0 := by
    simp [f,←quietIff,←sum_filter,filter_mem_eq_inter]
  rw [a,←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro t ht
  have p := mem_Icc.mp ht
  calc
    _ = ∑ _b ∈ univ.filter (fun b => f b=t),if allowed ranks w e d t then 1 else 0 := by
      apply sum_congr rfl
      intro b hb
      rw [(mem_filter.mp hb).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show (univ.filter (fun b => f b=t)).card = 2^(43-t)
        from firstCount w p.1 p.2]
      split <;> simp
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcFrontProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {b d : Bool} {s : ℕ}
theorem afterFront (f : frontier w n (a.site (36+n))) (lo : 36+n < t) (hi : t ≤ 45)
    (h : Geometry.reaches (w.site 36).val (t-36) x.val)
    (e : Pair (a.site t) (step x b)) : a.site t=x := by
  by_contra ne
  have y : frontier w (t-36) (a.site (36+(t-36))) := by
    rw [Nat.add_sub_of_le (show 36 ≤ t by omega)]
    exact ⟨_,h,(alternate ne e).2⟩
  have := unique f y (by omega) (by omega)
  omega

theorem postChild (f : frontier w n (a.site (36+n))) (lo : 36+n < t) (hi : t ≤ 45)
    (e : step (a.site t) b=step (w.site t) d) : a.site t=w.site t ∧ b=d := by
  have u := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le (show 36 ≤ t by omega)] at u
  have z := afterFront f lo hi u (b:=d) (e ▸ pairStep _ _)
  rw [z] at e
  exact ⟨z,stepChoice e⟩

theorem postSite (f : frontier w n (a.site (36+n))) (lo : 36+n+1 ≤ t) (hi : t ≤ 46) :
    a.site t=w.site t ↔ a.site (36+n+1)=w.site (36+n+1) ∧
      ∀ i,36+n < i → i < t → a.dir i=w.dir i := by
  induction lo with
  | refl => exact ⟨fun p => ⟨p,fun i u k => False.elim (by omega)⟩,fun h => h.1⟩
  | @step t ht ih =>
    rw [Path.follows,Path.follows]
    constructor
    · intro e
      obtain ⟨p,q⟩ := postChild f ht (by omega) e
      obtain ⟨g,u⟩ := (ih (by omega)).mp p
      refine ⟨g,fun i j h => ?_⟩
      by_cases m : i=t
      · exact m ▸ q
      exact u i j (by omega)
    rintro ⟨g,e⟩
    rw [e t ht (by omega),(ih (by omega)).mpr ⟨g,fun i u k => e i u (by omega)⟩]
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcPostDirectProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {j : J} {c : PhysicalRanks.Column}

omit [Fintype J] in
theorem postDirect (f : frontier w n (a.site (36+n))) (lo : 36+n < t) (hi : t<44)
    {ys : List Bool} (len : ys.length=45-t) :
    serves w ranks a c j (.later t ys) ↔
      a.site t=w.site t ∧
      (a.dir t≠w.dir t ∨ ranks.goal t≤ranks.helper j t) := by
  have l : 36 ≤ t := by omega
  constructor
  · intro h
    have p : Direct (unitTape a) w (fun _ => ranks.helper j) ranks.goal t := by
      rcases h.2.2.2 with p|p
      · exact p
      exact (serveHit (u:=ranks.helper j) (v:=ranks.goal) f (by omega) l hi len p).resolve_right (fun k => by omega)
    rcases p with ⟨_,m⟩|⟨_,m,k⟩
    · change a.site (t+1)=step (w.site t) (!(w.dir t)) at m
      rw [Path.follows] at m
      obtain ⟨p,q⟩ := postChild f lo (by omega) m
      exact ⟨p,Or.inl (by rw [q];simp)⟩
    change step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t)) at m
    exact ⟨(postChild f lo (by omega) m).1,Or.inr k⟩
  rintro ⟨h,k⟩
  refine ⟨l,hi,len,Or.inl ?_⟩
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
omit [Fintype J] in
theorem postGuard {j : J} {c : PhysicalRanks.Column} {i : Fin 4}
    (f : frontier w n (a.site (36+n))) (lo : 36+n < 44) (h : serves w ranks a c j (.last i)) :
    a.site 44=w.site 44 := by
  have cross {b d : Bool} (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) d)) :
      a.site 44=w.site 44 := by
    have u := tapeReach w.site w.dir w.follows 36 (44-36)
    have v := branchStep (w:=w) (t:=44) (b:=b) (by decide) u
    rw [←a.follows] at p
    have q := afterFront f (t:=45) (by omega) (by decide) v p
    rw [a.follows] at q
    exact (postChild f lo (by decide) q).1
  have last {b d e : Bool} (p : step (step (a.site 44) (a.dir 44)) e =
      step (step (w.site 44) b) d) := cross (b:=b) (d:=d) (p ▸ pairStep _ _)
  have side {b d : Bool} (p : step (a.site 44) b = step (w.site 44) d) :=
    (postChild f lo (by decide) p).1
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

section
section
section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcIngressProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem entry (x : Site) (b d e : Bool) :
    step (incoming x b) d=step x e ↔ b=e ∧ d= !b := by
  rw [Fin.ext_iff]
  cases b <;> cases d <;> cases e <;> simp [incoming,step] <;> omega

theorem toTarget {b : Bool} (e : a.site t=incoming (w.site t) b) :
    a.site (t+1)=w.site (t+1) ↔ b=w.dir t ∧ a.dir t= !b := by
  rw [a.follows,w.follows,e,entry]

omit [Fintype J] in
theorem atEntry {j : J} {c : PhysicalRanks.Column} {b : Bool}
    (f : frontier w n (a.site (36+n))) (time : t=36+n) (hi : t<44)
    (e : a.site t=incoming (w.site t) b)
    {ys : List Bool} (len : ys.length=45-t) :
    serves w ranks a c j (.later t ys) ↔
      b= !(w.dir t) ∧ (a.dir t= !b ∨ ranks.goal t ≤ ranks.helper j t) := by
  have lo : 36 ≤ t := by omega
  have u : serves w ranks a c j (.later t ys) ↔
      Direct (unitTape a) w (fun _ => ranks.helper j) ranks.goal t := by
    refine ⟨fun p => ?_,fun p => ⟨lo,hi,len,Or.inl p⟩⟩
    rcases p.2.2.2 with g|g
    · exact g
    exact (serveHit (u:=ranks.helper j) (v:=ranks.goal) f (by omega) lo hi len g).resolve_right (fun k => by omega)
  rw [u]
  have z : Direct (unitTape a) w (fun _ => ranks.helper j) ranks.goal t ↔
      a.site (t+1)=step (w.site t) (!(w.dir t)) ∨
      (step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t)) ∧ ranks.goal t≤ranks.helper j t) :=
    ⟨fun p => p.imp (fun h => h.choose_spec) (fun h => h.choose_spec),
      fun p => p.imp (fun h => ⟨(),h⟩) (fun h => ⟨(),h⟩)⟩
  rw [z,a.follows,e,entry,entry]
  cases b <;> cases a.dir t <;> cases w.dir t <;> simp
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcPathProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def moving (w : Path) (t : ℕ) (b : Bool) (dir : ℕ → Bool) (s : ℕ) :=
  (b=w.dir t ∧ dir t= !b) ∧ ∀ i,t < i → i < s → dir i=w.dir i

def atPoint (w : Path) (t : ℕ) (b : Bool) (dir : ℕ → Bool) (d : Draw J) : Probe → Prop
  | .later s _ => if t=s then
        b= !(w.dir t) ∧ (dir t= !b ∨ ranks.goal t ≤ ranks.helper d.2 t)
      else moving w t b dir s ∧ (dir s≠w.dir s ∨ ranks.goal s ≤ ranks.helper d.2 s)
  | .last i => moving w t b dir 44 ∧ Masks.supplies
      ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ (endAt w ranks.last) i
  | _ => False

theorem movingEq {s : ℕ} {b : Bool} (f : frontier w n (a.site (36+n)))
    (time : t=36+n) (e : a.site t=incoming (w.site t) b) (lo : t < s) (hi : s ≤ 44)
    {dir : ℕ → Bool} (g : ∀ i,t ≤ i → i < 44 → a.dir i=dir i) :
    a.site s=w.site s ↔ moving w t b dir s := by
  subst t
  rw [postSite f lo (by omega),toTarget e,moving,g _ le_rfl (by omega)]
  refine and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun p => forall_congr' fun q => ?_
  rw [g i p.le (by omega)]

omit [Fintype J] in
theorem pointIff {b : Bool} (d : Draw J) (f : frontier w n (a.site (36+n)))
    (time : t=36+n) (hi : t < 44) (e : a.site t=incoming (w.site t) b)
    {dir : ℕ → Bool} (g : ∀ i,t ≤ i → i < 44 → a.dir i=dir i)
    (p : a.dir 44=d.1.1) (z : a.dir 45=d.1.2.1)
    {q : Probe} (h : required q) (r : future t q) :
    serves w ranks a d.1 d.2 q ↔ atPoint ranks w t b dir d q := by
  cases q with
  | early | cover => exact False.elim h
  | later s ys =>
    change t ≤ s at r
    rw [atPoint]
    split
    · rename_i l
      subst s
      rw [atEntry ranks f time hi e h.2.2,g _ le_rfl hi]
    · rw [postDirect ranks f (by omega) h.2.1 h.2.2,
        movingEq f time e (by omega) h.2.1.le g,g _ r h.2.1]
  | last i =>
    have eq := movingEq f time e hi le_rfl g
    have k (u : a.site 44=w.site 44) : endAt a (ranks.column d.1) =
        ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ := by rw [endAt,u,p,z]
    constructor
    · intro y
      have u := postGuard ranks f (by omega) y
      rw [serves,k u] at y
      exact ⟨eq.mp u,y⟩
    rintro ⟨u,y⟩
    rw [serves,k (eq.mpr u)]
    exact y
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcPaidProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def readDir (u : StampKey w) (z : Pattern u.val) (i : ℕ) :=
  if h : i-stamp u < 8-u.val.1.val then z.2 ⟨i-stamp u,h⟩ else false

theorem patternDir (z : Pattern u.val) (h : report (entire w) a z.1=some ⟨u,z⟩)
    (lo : stamp u ≤ i) (hi : i < 44) :
    (completePath a z.1).dir i=readDir u z i := by
  unfold stamp at lo
  have g : tailBits a u.val.1.val=z.2 := (active h).2.2
  have k := congrFun g (⟨i-(36+u.val.1.val),by omega⟩ : Fin (8-u.val.1.val))
  simp only [tailBits,Nat.add_sub_of_le lo] at k
  rw [readDir,dif_pos (show i-stamp u < 8-u.val.1.val by unfold stamp;omega)]
  simp only [completePath,if_pos hi]
  exact k

omit [Fintype J] in
theorem recordedPoint {b : Bool} (hi : stamp u < 44)
    (p : pt u=incoming (w.site (stamp u)) b) (z : Pattern u.val) (j : J)
    {q : Probe} (g : future (stamp u) q) :
    q ∈ recorded w ranks Seam.Tree.full (some ⟨u,z⟩,j) ↔
      required q ∧ atPoint ranks w (stamp u) b (readDir u z) (z.1,j) q := by
  by_cases h : required q
  · obtain ⟨a,k,f⟩ := reportExist u z
    have seen := present f
    have e : (completePath a z.1).site (stamp u)=pt u := seen.2
    have v : frontier w u.val.1.val ((completePath a z.1).site (36+u.val.1.val)) := by
      rw [←show stamp u=36+u.val.1.val from rfl,e]
      exact seen.1
    rw [←f,exactRecord k ((fullNeed _).mpr h),and_iff_right h]
    exact pointIff ranks (z.1,j) v rfl hi (e.trans p) (fun i => patternDir (i:=i) z f) rfl rfl h g
  simp only [recorded,mem_filter,fullNeed,h,false_and]
#print axioms recordedPoint
def returnSite (u : StampKey w) (c : PhysicalRanks.Column) :=
  if stamp u=44 then pt u else (previous (pt u) c.1).choose

def atGuard (w : Path) (u : StampKey w) (c : PhysicalRanks.Column) : Probe → Prop
  | .last i => Masks.supplies ⟨returnSite u c,c.1,c.2.1,ranks.column c⟩ (endAt w ranks.last) i
  | _ => False

theorem returnEq (lo : 44 ≤ stamp u) (z : Pattern u.val)
    (h : report (entire w) a z.1=some ⟨u,z⟩) :
    (completePath a z.1).site 44=returnSite u z.1 := by
  have g : (completePath a z.1).site (stamp u)=pt u := (present h).2
  rw [returnSite]
  split
  · rename_i e
    rwa [e] at g
  have p := stampLimit u
  have r : stamp u=44+1 := by omega
  rw [r,Path.follows] at g
  apply singleStep (b:=z.1.1)
  exact g.trans (previous (pt u) z.1.1).choose_spec.symm

omit [Fintype J] in
theorem recordedGuard (lo : 44 ≤ stamp u) (z : Pattern u.val) (j : J)
    {q : Probe} (g : future 44 q) :
    q ∈ recorded w ranks Seam.Tree.full (some ⟨u,z⟩,j) ↔ atGuard ranks w u z.1 q := by
  by_cases h : required q
  · obtain ⟨a,k,f⟩ := reportExist u z
    rw [←f,exactRecord k ((fullNeed _).mpr h)]
    cases q with
    | early | cover => exact False.elim h
    | later t ys => exact False.elim ((Nat.not_le_of_lt h.2.1) g)
    | last i =>
      rw [serves,endAt,returnEq lo z f]
      rfl
  simp only [recorded,mem_filter,fullNeed,h,false_and]
  cases q with
  | last => exact False.elim (h trivial)
  | _ => simp [atGuard]
end

section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcPayProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def which (u : StampKey w) := decide (pt u=incoming (w.site (stamp u)) true)

theorem identify (h : u ∈ primaryAt w t) :
    pt u=incoming (w.site (stamp u)) (which u) := by
  obtain ⟨d,e⟩ := mem_filter.mp h
  obtain ⟨_,k,m,g⟩ := liveMark.mp d
  rw [e,Nat.sub_self] at m g
  have y : pt u=incoming (w.site t) true ∨ pt u=incoming (w.site t) false := by
    simp only [pow_zero] at m
    interval_cases k
    · right
      rw [g]
      apply Fin.ext
      simp [mark,incoming]
    left
    rw [g]
    apply Fin.ext
    simp [mark,incoming] <;> omega
  rw [which,e]
  by_cases p : pt u=incoming (w.site t) true
  · rw [decide_eq_true p]
    exact p
  rw [decide_eq_false p]
  exact y.resolve_left p

def localTest (u : StampKey w) (z : Pattern u.val) (j : J) (q : Probe) :=
  if stamp u < 44 then
    required q ∧ atPoint ranks w (stamp u) (which u) (readDir u z) (z.1,j) q
  else atGuard ranks w u z.1 q

def localFee (u : StampKey w) (Q : Finset Probe) :=
  ∑ z : Pattern u.val,∑ j,if ∀ q ∈ Q,¬ localTest ranks u z j q then 0
    else v j / (2^(8-u.val.1.val) * 1020)

theorem feeEq (h : u ∈ primaryAt w t ∨ t=44 ∧ u ∈ activeAt w 44)
    (f : ∀ q ∈ Q,future t q) :
    Center.occupancy v Seam.Tree.full w ranks Q u = localFee v ranks u Q := by
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro j _
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun q => forall_congr' fun k => not_congr ?_
  rw [localTest]
  split
  · rename_i a
    rcases h with h|⟨_,h⟩
    · exact recordedPoint ranks a (identify h) z j (by rw [(mem_filter.mp h).2];exact f q k)
    exact False.elim (a.not_ge (liveMark.mp h).1)
  rename_i a
  apply recordedGuard ranks (le_of_not_gt a)
  have g : 44 ≤ t := by
    rcases h with h|h
    · rw [←(mem_filter.mp h).2];omega
    omega
  have p := f q k
  cases q <;> simp only [future] at p ⊢ <;> first | exact p | omega
end

section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcFinalProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem tagDate {B : Finset Probe} (guard : ∀ q ∈ B,∀ s,future s q)
    (L : List Label) (t : ℕ) : ∀ q ∈ tags B t L,future t q := by
  induction L generalizing t with
  | nil => exact fun q h => guard q h t
  | cons p L ih =>
    intro q h
    rw [tags,mem_union] at h
    rcases h with h|h
    · rw [badge] at h
      split at h
      · rw [mem_singleton] at h
        subst q
        exact Nat.le_refl _
      exact False.elim (notMem_empty _ h)
    have g := ih (t+1) q h
    cases q <;> simp only [future] at g ⊢ <;> first | exact g | omega

def localBill (w : Path) (t : ℕ) (U : Span) (Q : Finset Probe) (u : StampKey w) :=
  if flagged U (w.site t) (stamp u-t) (pt u) then 1 else localFee v ranks u Q

def compute (w : Path) (B : Finset Probe) (V : Span) : ℕ → List Label → ℚ
  | t,[] => ∑ u ∈ activeAt w t,localBill v ranks w t V B u
  | t,p::L =>
    (∑ u ∈ primaryAt w t,localBill v ranks w t (unpack p) (tags B t (p::L)) u) +
      compute w B V (t+1) L

theorem computeEq (w : Path) {B : Finset Probe} (guard : ∀ q ∈ B,∀ s,future s q)
    (V : Span) (L : List Label) (time : t+L.length=44) :
    readOut v ranks w B V t L = compute v ranks w B V t L := by
  induction L generalizing t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at time
    subst t
    rw [readOut,compute]
    apply sum_congr rfl
    intro u hu
    rw [billed,localBill,feeEq v ranks (Or.inr ⟨rfl,hu⟩) (fun q h => guard q h 44)]
  | cons p L ih =>
    rw [readOut,compute,ih (t:=t+1) (by simp only [List.length_cons] at time;omega)]
    apply congrArg (fun z : ℚ => z + _)
    apply sum_congr rfl
    intro u hu
    rw [billed,localBill,feeEq v ranks (Or.inl hu) (tagDate guard (p::L) t)]

theorem compiledLength (w : Path) (X : ℕ → Leaves) (t n : ℕ) (U : Span) :
    (compile w X t n U).program.length=n := by
  induction n generalizing t U with
  | zero => rfl
  | succ n ih => simp only [compile,List.length_cons,ih]
end

section
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcFinalCheckProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def centerCount (w : Path) (e : Key) : ℚ :=
  ∑ d : Draw J,(v d.2/1020)*
    ((∑ t ∈ Icc 36 44,if allowed ranks w e d t then 2^(43-t) else 0 : ℕ) : ℚ)

def measure (w : Path) (e : Key) :=
  compute v ranks w e.2 e.1.last 36 e.1.program + e.1.count

def localValue (r : ℚ) (w : Path) (n k : ℕ) (e : Key) :=
  centerCount v ranks w e ^ n * (1-r*measure v ranks w e)^k

theorem ticketValue (r : ℚ) (w : Path) (n k : ℕ) (D : Finset Probe) :
    meanRate v ranks r w n k (ticket w D) =
      localValue v ranks r w n k (ticket w D) := by
  have h : mean v ranks w (ticket w D) = centerCount v ranks w (ticket w D) := by
    simp only [meanEq,quietCount,centerCount]
  rw [meanRate,localValue,h,measure,continuation]
  have l : 36+(ticket w D).1.program.length=44 := by
    rw [ticket,compiledLength]
  have p : ∀ q ∈ (ticket w D).2,∀ s,future s q := endOnly D
  rw [computeEq v ranks w p _ _ l]
  ring

theorem compact (r : ℚ) (w : Path) (n k : ℕ) (S : Finset Probe) :
    paired w S (meanRate v ranks r w n k) = paired w S (localValue v ranks r w n k) := by
  rw [←pairs,←pairs]
  exact sum_congr rfl fun D _ => congrArg (fun u : ℚ => (-1:ℚ)^D.card * u)
    (ticketValue v ranks r w n k D)
end

variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcSpotProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def spot (w : Path) (lo : 36 ≤ t) (hi : t+n ≤ 45) (j : Fin (2^n+1)) : StampKey w :=
  ⟨(⟨t+n-36,by omega⟩,mark (w.site t) n j.val),
    mem_filter.mpr ⟨mem_univ _,targetMark w lo (Nat.le_of_lt_succ j.isLt)⟩⟩

theorem spotTime (w : Path) (lo : 36 ≤ t) (hi : t+n ≤ 45) (j : Fin (2^n+1)) :
    stamp (spot w lo hi j)=t+n := by
  simp only [stamp,spot]
  omega

theorem spotSite (w : Path) (lo : 36 ≤ t) (hi : t+n ≤ 45) (j : Fin (2^n+1)) :
    pt (spot w lo hi j)=mark (w.site t) n j.val := rfl

theorem sumLayer (w : Path) (lo : 36 ≤ t) (hi : t+n ≤ 45) (g : StampKey w → ℚ) :
    (∑ u ∈ activeAt w t with stamp u=t+n,g u) =
    ∑ j : Fin (2^n+1),g (spot w lo hi j) := by
  symm
  apply sum_bij (fun j _ => spot w lo hi j)
  · intro j _
    rw [mem_filter,liveMark,spotTime,insideFrame,Nat.add_sub_cancel_left]
    exact ⟨⟨by omega,j.val,Nat.le_of_lt_succ j.isLt,rfl⟩,rfl⟩
  · intro i _ j _ e
    apply Fin.ext
    exact distinct (n:=n) (x:=w.site t) (by omega) (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) (congrArg pt e)
  · intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    obtain ⟨_,j,h,k⟩ := liveMark.mp a
    rw [b,Nat.add_sub_cancel_left] at h k
    exact ⟨⟨j,Nat.lt_succ_of_le h⟩,mem_univ _,stampEq _ _ ((spotTime w lo hi _).trans b.symm) k.symm⟩
  exact fun _ _ => rfl

theorem sumGuard (w : Path) (g : StampKey w → ℚ) :
    (∑ u ∈ activeAt w 44,g u) =
    (∑ j : Fin 2,g (spot (t:=44) (n:=0) w (by decide) (by decide) j)) +
    (∑ j : Fin 3,g (spot (t:=44) (n:=1) w (by decide) (by decide) j)) := by
  have e := sum_filter_add_sum_filter_not (activeAt w 44) (fun u => stamp u=44) g
  have z : ((activeAt w 44).filter fun u => ¬stamp u=44) =
      ((activeAt w 44).filter fun u => stamp u=44+1) := by
    ext u
    rw [mem_filter,mem_filter]
    refine and_congr_right fun h => ?_
    have k := (liveMark.mp h).1
    have q := stampLimit u
    omega
  rw [z] at e
  exact e.symm.trans (congrArg₂ (·+·)
    (sumLayer (t:=44) (n:=0) w (by decide) (by decide) g)
    (sumLayer (t:=44) (n:=1) w (by decide) (by decide) g))
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
