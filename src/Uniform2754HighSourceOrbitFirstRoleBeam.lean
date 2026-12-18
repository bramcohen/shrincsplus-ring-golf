import Uniform2754HighSourceOrbitFirstRoleSilence
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
open Paths
variable {B t : ℕ} {s : Site} {v : Role} {bs : List Bool} {u w : Rank}

theorem pilot (e : firstContact k B r x v) :
    tracks k ((Event.path k r).site B) B v x := ⟨e.1.1.2.1,e.1.2⟩

def sibling (B : ℕ) (bs : List Bool) (t : ℕ) :=
  step (loc B (origin bs) t) (!(turnAt B (origin bs) t))

theorem brother (d : B ≤ t) (h : t<46) (p : bs=readBits r B (46-B)) :
    sibling B bs t=normal ((Event.path k r).site B) B (t+1) (Sibling (Event.path k r) t) := by
  subst bs
  have a := targetTracks k r (B:=B) (by omega)
  have e : B+(origin (readBits r B (46-B))).lag ≤ t := d
  rw [sibling,a.pos e h.le,a.dir e h,Sibling,normalStep _ d]

def digit (u : Rank) := Paths.ordinary (splitRanks u).1
theorem laterDigit (a : sameLate (B/4) x.2 u) (h : B ≤ t) :
    digit u t=Event.digits x t := by
  unfold digit Event.digits Paths.ordinary
  split
  next e => rw [a.2 ⟨t/4,e⟩ (Nat.div_le_div_right h)]
  rfl

def directTest (B : ℕ) (bs : List Bool) (v : Role) (u w : Rank) (t : ℕ) :=
  B+v.lag≤t ∧ (loc B v (t+1)=sibling B bs t ∨
    (step (loc B v t) (!(turnAt B v t))=sibling B bs t ∧ digit u t≤digit w t))

theorem directTestEq (e : firstContact k B r x v) (d : B ≤ t) (h : t<44)
    (p : bs=readBits r B (46-B)) (a : sameLate (B/4) r.2 u) (b : sameLate (B/4) x.2 w) :
    directTest B bs v u w t ↔ directBit k r x t := by
  by_cases l : B+v.lag≤t
  · rw [directTest,and_iff_right l,brother (k:=k) d (by omega) p,(pilot e).pos (t:=t+1) (by omega) (by omega),
      (pilot e).pos l (by omega),(pilot e).dir l (by omega),←normalStep _ d,
      normalEq,normalEq,laterDigit a d,laterDigit b d]
    constructor
    · rintro (y|⟨y,z⟩)
      · exact Or.inl ⟨(),y⟩
      exact Or.inr ⟨(),y,z⟩
    rintro (⟨_,y⟩|⟨_,y,z⟩)
    · exact Or.inl y
    exact Or.inr ⟨y,z⟩
  exact iff_of_false (fun g => l g.1) (fun y => l (directBound e d (by omega) y))

def tailTest (B : ℕ) (v : Role) : List Bool → ℕ → Site → Prop
  | [],_,_ => False
  | b::ys,t,s => (B+v.lag≤t ∧ Pair (loc B v t) (step s b)) ∨ tailTest B v ys (t+1) (step s b)

theorem tailTestEq (e : firstContact k B r x v) (ys : List Bool) (l : B≤t)
    (h : t+ys.length≤46)
    (p : Geometry.reaches ((Event.path k r).site B).val (t-B) s.val) :
    tailTest B v ys t (normal ((Event.path k r).site B) B t s) ↔
    branchHit (solo k x) () ys t s := by
  induction ys generalizing t s with
  | nil => rfl
  | cons b ys ih =>
    rw [List.length_cons] at h
    rw [tailTest,branchHit,←normalStep _ l]
    refine or_congr ?_ (ih (by omega) (by omega) (next l p))
    change _ ↔ Pair ((Event.path k x).site t) (step s b)
    by_cases y : B+v.lag≤t
    · rw [and_iff_right y,(pilot e).pos y (by omega),normalPair _ l]
    exact iff_of_false (fun g => y g.1) (fun z => y (pairBound e l (by omega) p z))

theorem siblingTail (e : firstContact k B r x v) (ys : List Bool) (l : B≤t)
    (h : t<44) (len : ys.length=45-t) (p : bs=readBits r B (46-B)) :
    tailTest B v ys (t+1) (sibling B bs t) ↔
    branchHit (solo k x) () ys (t+1) (Sibling (Event.path k r) t) := by
  rw [brother (k:=k) l (by omega) p]
  exact tailTestEq e ys (by omega) (by omega) (next l (primaryReach _ _ l))
#print axioms directTestEq
#print axioms siblingTail
end AnyCut
end Suffix
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
open Paths
variable {B : ℕ} {v : Role} {bs : List Bool} {u w : Rank}

def column (u : Rank) := PhysicalRanks.word (PhysicalRanks.rankEquiv.symm (splitRanks u).2).1
def guardSide (B : ℕ) (bs : List Bool) (v : Role) (u w : Rank) :=
  B+v.lag≤44 ∧ (loc B v 45=sibling B bs 44 ∨
    (step (loc B v 44) (!(turnAt B v 44))=sibling B bs 44 ∧ (column u).a≤(column w).a))

def guardLeaf (B : ℕ) (v : Role) (b : Bool) :=
  step (loc B v 45) (if b then !(turnAt B v 45) else turnAt B v 45)

def guardCheck (B : ℕ) (bs : List Bool) (v : Role) (u w : Rank) (i : Fin 4) :=
  if i=0 then guardLeaf B v false=sibling B bs 45 ∨
    (guardLeaf B v true=sibling B bs 45 ∧ (column u).b≤(column w).b)
  else if i=1 then (guardLeaf B v false=loc B (origin bs) 46 ∧ (column u).c≤(column w).c) ∨
    (guardLeaf B v true=loc B (origin bs) 46 ∧ (column w).b=13 ∧ (column u).c=0)
  else guardSide B bs v u w ∨ Pair (loc B v 45) (step (sibling B bs 44) (decide (i=3)))

theorem columnEq (a : sameLate (B/4) x.2 w) : column w=Event.last x := by
  rw [column,Event.last,a.1]

theorem guardSideEq (e : firstContact k B r x v) (l : B≤44)
    (p : bs=readBits r B (46-B)) (a : sameLate (B/4) r.2 u) (b : sameLate (B/4) x.2 w) :
    guardSide B bs v u w ↔ GuardR (Event.terminal k x) (Event.terminal k r) := by
  by_cases t : B+v.lag≤44
  · rw [guardSide,and_iff_right t,brother (k:=k) l (by decide) p,
      (pilot e).pos (t:=45) (by omega) (by decide),(pilot e).pos t (by decide),
      (pilot e).dir t (by decide),←normalStep _ l,normalEq,normalEq,columnEq a,columnEq b,
      show (Event.path k x).site 45=step ((Event.path k x).site 44) ((Event.path k x).dir 44)
        from (Event.path k x).follows 44]
    rfl
  exact iff_of_false (fun g => t g.1) (fun z => t (guardBound e l z))

theorem midEq (e : firstContact k B r x v) :
    loc B v 45=normal ((Event.path k r).site B) B 45 (Event.terminal k x).mid := by
  rw [(pilot e).pos e.1.1.1 (by decide),
    show (Event.path k x).site 45=step ((Event.path k x).site 44) ((Event.path k x).dir 44)
      from (Event.path k x).follows 44]
  rfl

theorem leafEq (e : firstContact k B r x v) (l : B≤44) :
    guardLeaf B v false=normal ((Event.path k r).site B) B 46 (Event.terminal k x).leaf ∧
    guardLeaf B v true=normal ((Event.path k r).site B) B 46 (Event.terminal k x).sib := by
  rw [guardLeaf,guardLeaf,midEq e,(pilot e).dir e.1.1.1 (by decide),
    ←normalStep _ (B:=B) (t:=45) (by omega),←normalStep _ (B:=B) (t:=45) (by omega)]
  exact ⟨rfl,rfl⟩

theorem guardCheckEq (e : firstContact k B r x v) (l : B≤44) (i : Fin 4)
    (p : bs=readBits r B (46-B)) (a : sameLate (B/4) r.2 u) (b : sameLate (B/4) x.2 w) :
    guardCheck B bs v u w i ↔ Masks.supplies (Event.terminal k x) (Event.terminal k r) i := by
  have y : loc B (origin bs) 46 =
      normal ((Event.path k r).site B) B 46 (Event.terminal k r).leaf := by
    subst bs
    rw [(targetTracks k r (B:=B) (by omega)).pos (t:=46) (by dsimp [origin];omega) le_rfl,
      show (Event.path k r).site 46=step ((Event.path k r).site 45) ((Event.path k r).dir 45)
        from (Event.path k r).follows 45,
      show (Event.path k r).site 45=step ((Event.path k r).site 44) ((Event.path k r).dir 44)
        from (Event.path k r).follows 44]
    rfl
  rw [guardCheck,Masks.supplies]
  split
  · rw [(leafEq e l).1,(leafEq e l).2,brother (k:=k) (t:=45) (by omega) (by decide) p,
      normalEq,normalEq,columnEq a,columnEq b,Sibling,
      show (Event.path k r).site 45=step ((Event.path k r).site 44) ((Event.path k r).dir 44)
        from (Event.path k r).follows 44]
    rfl
  split
  · rw [(leafEq e l).1,(leafEq e l).2,y,normalEq,normalEq,columnEq a,columnEq b]
    rfl
  rw [guardSideEq e l p a b,midEq e,brother (k:=k) l (by decide) p,
    ←normalStep _ (B:=B) (t:=45) (by omega),normalPair _ (B:=B) (t:=45) (by omega)]
  rfl
#print axioms guardCheckEq
end AnyCut
end Suffix
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B : ℕ} {v : Role} {bs : List Bool} {u w : Rank}

def checkedAt (B : ℕ) (bs : List Bool) (v : Role) (u w : Rank) : Probe → Prop
  | .last i => guardCheck B bs v u w i
  | .later t ys => directTest B bs v u w t ∨ tailTest B v ys (t+1) (sibling B bs t)
  | _ => False

theorem checkedEq (e : firstContact k B r x v) (l : B≤44)
    (p : bs=readBits r B (46-B)) (a : sameLate (B/4) r.2 u) (b : sameLate (B/4) x.2 w)
    {q : Probe} (need : requiredAt B q) :
    checkedAt B bs v u w q ↔ probe k B r x q := by
  cases q with
  | early | cover => exact False.elim need
  | last i => exact guardCheckEq e l i p a b
  | later t ys =>
    obtain ⟨lo,h,len⟩ := need
    rw [checkedAt,directTestEq e lo h p a b,siblingTail e ys lo h len p,probe,
      and_iff_right lo,and_iff_right h,and_iff_right len]

def witness (B : ℕ) (d : DrawRanks n) (e : Shape n)
    (i : Fin n) := checkedAt B e.1 (e.2 i) d.1 (d.2 i)

def satisfied (B : ℕ) (U : Finset (Fin n)) (d : DrawRanks n) (e : Shape n) :=
  (∀ q,requiredAt B q → ∃ i∈U,witness B d e i q) ∧
  ∀ i∈U,∃ q,requiredAt B q ∧ witness B d e i q ∧
      ∀ j∈U,witness B d e j q → j=i

theorem fromShape (l : B≤44) {U : Finset (Fin n)} {d : DrawRanks n} {e : Shape n}
    (m : earliest k B U d e) : satisfied B U d e := by
  obtain ⟨x,b,h,z,r,all,_⟩ := m
  have eq (i : Fin n) (u : i∈U) (q : Probe) (w : requiredAt B q) :
      witness B d e i q ↔ probe k B x (b i) q :=
    checkedEq (all i u).2 l r z (all i u).1 w
  constructor
  · intro q w
    obtain ⟨i,u,y⟩ := h.1 q w
    exact ⟨i,u,(eq i u q w).mpr y⟩
  intro i u
  obtain ⟨q,w,a,c⟩ := h.2 i u
  exact ⟨q,w,(eq i u q w).mpr a,fun j v b => c j v ((eq j v q w).mp b)⟩

def words (m : ℕ) : Finset (List Bool) := univ.image (fun f : Fin m → Bool => List.ofFn f)
theorem wordsMem {a : List Bool} {m : ℕ} (h : a.length=m) : a∈words m := by
  subst m
  exact mem_image.mpr ⟨a.get,mem_univ _,List.ofFn_get a⟩

local instance roleEq : DecidableEq Role := Classical.typeDecidableEq _
set_option synthInstance.maxHeartbeats 140000
def frontier (B : ℕ) : Finset Role :=
  ((range 11).biUnion fun t => (range 2049).biUnion fun j =>
    (words (46-(B+t))).image fun bs => Role.mk t j bs).filter (allowed B)

theorem inFrontier (h : firstContact k B r x v) : v∈frontier B := by
  obtain ⟨t,g,a⟩ := h.1.1
  have l := lagBound h
  have z := size_mono l
  rw [show size 10=1024 by decide] at z
  have pos : 0≤v.offset ∧ v.offset≤2048 := by rcases a with y|y <;> omega
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨v.lag,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨v.offset.toNat,mem_range.mpr (by omega),
    mem_image.mpr ⟨v.bits,wordsMem (by omega),?_⟩⟩⟩,h.1.1⟩
  rw [Int.toNat_of_nonneg pos.1]

def inventory (B : ℕ) (U : Finset (Fin n)) : Finset (Shape n) :=
  words (46-B) ×ˢ Fintype.piFinset (fun i : Fin n =>
    if i∈U then frontier B else {⟨0,0,[]⟩})

theorem inInventory {U : Finset (Fin n)} {d : DrawRanks n} {e : Shape n}
    (m : earliest k B U d e) : e∈inventory B U := by
  obtain ⟨x,b,_,_,p,a,c⟩ := m
  apply mem_product.mpr
  refine ⟨wordsMem (by rw [p,(readBitsOk x B (46-B)).1]),Fintype.mem_piFinset.mpr ?_⟩
  intro i
  by_cases h : i∈U
  · rw [if_pos h]
    exact inFrontier (a i h).2
  rw [if_neg h,mem_singleton]
  exact c i h

def amount (B : ℕ) (U : Finset (Fin n)) (d : DrawRanks n) :=
  ∑ e∈(inventory B U).filter (satisfied B U d),Plan.cost U e

theorem finiteCeiling (k : Fin 3) (l : B≤44) {C : ℕ → ℚ}
    (pay : ∀ U : Finset (Fin n),avg (amount B U) ≤ C U.card * U.card.factorial) :
    Plan.firstCeiling n k B C := by
  intro U W a
  refine le_trans ?_ (pay U)
  apply avgMono
  intro d
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun e h => mem_filter.mpr ⟨inInventory (a d e h),fromShape l (a d e h)⟩
  intro e _ _
  unfold Plan.cost
  positivity
#print axioms finiteCeiling
end AnyCut
end Suffix

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
