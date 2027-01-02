import Uniform2754HighSourceExactSwap
import Uniform2754HighSourceCanonical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
section
section
variable (k : Fin 3) (x : Ticket) (i : ℕ) (g : List Cover.Tile)

def rightIndex (tr : g ∈ Cover.triples) : Fin g.length :=
  ⟨2,(by decide : ∀ r ∈ Cover.triples, 2<r.length) g tr⟩

theorem rightTile (tr : g ∈ Cover.triples) :
    (g.get (rightIndex g tr)).1≤1 ∧
    (g.get (rightIndex g tr)).2=size (g.get (rightIndex g tr)).1 := by
  simp [Cover.triples] at tr
  rcases tr with rfl|rfl|rfl <;> simp [rightIndex,size]

def placeTime (hi : i<44) (tr : g ∈ Cover.triples) : Fin 46 :=
  ⟨i+1+(g.get (rightIndex g tr)).1,by have e := (rightTile g tr).1;omega⟩

def rightSite (f : FrameOf) (j : ℕ) : Site :=
  if h : ∃ s, f.atSite j s (1024+size j) then h.choose else f.site

theorem rightSiteEq (f : FrameOf) (j : ℕ) (a : Site) (e : f.atSite j a (1024+size j)) :
    rightSite f j=a := by
  have h : ∃ s, f.atSite j s (1024+size j) := ⟨a,e⟩
  rw [rightSite,dif_pos h]
  exact samePoint h.choose_spec e

def edgeCut (hi : i<44) (tr : g ∈ Cover.triples) :=
  let r := firstFrame k x i
  pivot k x (placeTime i g hi tr) (r.turnBit false)
    (rightSite r (g.get (rightIndex g tr)).1)

def swappedQuote (hi : i<44) (n : ℕ) :=
  if tr : g ∈ Cover.triples then
    if fit : g.length≤n then
      (n.descFactorial g.length : ℚ) * probability
        (resumedSuffix (placeTime i g hi tr) (edgeCut k x i g hi tr)
          ((firstFrame k x i).turnBit false) k x i g (Fin.castLEEmb fit) (rightIndex g tr))
    else 0
  else 0

theorem fixedSwap (hi : i<44) (n : ℕ) (tr : g ∈ Cover.triples) :
    roleQuote k x i n hi g = swappedQuote k x i g hi n := by
  rw [swappedQuote,dif_pos tr,roleQuote]
  split
  next fit =>
    rw [←(roleRule k x i g hi (Fin.castLEEmb fit)).pass.total]
    apply congrArg ((n.descFactorial g.length:ℚ)* ·)
    apply swapEqual _ _ _ _ _ _ _ _ _ tr rfl
    unfold edgeCut pivot
    dsimp
    split <;> omega
  next => rfl

theorem swappedThree {n : ℕ} (hi : i<44) {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ r ∈ Cover.triples.toFinset, swappedQuote k y i r hi n) := by
  refine (canonicalThree k i hi hh lo).trans_eq ?_
  apply congrArg (fun f => Load.unitCap k * avg f)
  funext y
  exact sum_congr rfl (fun r m => fixedSwap k y i r hi n (List.mem_toFinset.mp m))
#print axioms swappedThree
end

variable (k : Fin 3) (x : Ticket) (i : ℕ)

theorem startOne :
    (firstFrame k x i).atSite 0 ((Event.path k x).site (i+1)) 1 := by
  rw [Path.follows]
  unfold firstFrame FrameOf.atSite orient Sibling Geometry.same
  cases a : (Event.path k x).dir i <;> simp [step,size] <;> omega

def virtual : ℕ → Site
  | 0 => (Event.path k x).site (i+1)
  | j+1 => step (virtual j) ((firstFrame k x i).turnBit false)

theorem virtualSite (j : ℕ) :
    (firstFrame k x i).atSite j (virtual k x i j) (size j) := by
  induction j with
  | zero => exact startOne k x i
  | succ j ih =>
    rw [virtual,size_succ]
    simpa only [Bool.toNat_false,Nat.cast_zero,add_zero] using
      (firstFrame k x i).stepSite ih false

theorem targetBand (j : ℕ) :
    ∃ z, size j ≤ z ∧ z < 2*size j ∧
    (firstFrame k x i).atSite j ((Event.path k x).site (i+1+j)) z := by
  induction j with
  | zero => exact ⟨1,by decide,by decide,startOne k x i⟩
  | succ j ih =>
    obtain ⟨z,l,r,e⟩ := ih
    let f := firstFrame k x i
    let d := (Event.path k x).dir (i+1+j)
    let c := f.turnBit d
    have a : f.turnBit c=d := by
      unfold c FrameOf.turnBit
      cases f.reverse <;> simp
    have b := bitNat c
    unfold Geometry.bit at b
    rw [size_succ,←Nat.add_assoc,Path.follows]
    refine ⟨2*z+c.toNat,by omega,by omega,?_⟩
    have g := f.stepSite e c
    rw [a] at g
    exact g

theorem apartSite (j : ℕ) (hj : j≤9) {u : Site}
    (hit : (firstFrame k x i).atSite j u (1024+size j)) :
    u≠(Event.path k x).site (i+1+j) := by
  intro e
  obtain ⟨z,l,r,p⟩ := targetBand k x i j
  rw [←e] at p
  have h : size j ≤ 512 := size_mono hj
  have g := size_pos j
  unfold FrameOf.atSite Geometry.same at p hit
  omega

theorem sharedSite (j : ℕ) {u : Site}
    (hit : (firstFrame k x i).atSite j u (1024+size j)) :
    step u ((firstFrame k x i).turnBit true) = virtual k x i (j+1) :=
  meetEdge hit (virtualSite k x i j)
#print axioms apartSite
#print axioms sharedSite
end

section
variable {k : Fin 3} {x : Ticket} {i j : ℕ} {u : Site} {t : Fin 46} {a y z : Ticket}
def walk (p : Site) (w : Ticket) (start : ℕ) : ℕ → Site
  | 0 => p
  | h+1 => step (walk p w start h) (Event.turn w (start+h))

theorem followTail {cut : ℕ} {r : Ticket} (h : holds t cut r a) (d : ℕ)
    (le : t.val+1+d ≤ 46) :
    (Event.path k a).site (t.val+1+d) =
      walk ((Event.path k a).site (t.val+1)) r (t.val+1) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,Path.follows,walk,ih (by omega)]
    exact congrArg _ (show Event.turn a (t.val+1+d)=Event.turn r (t.val+1+d) from
      (h.1 ⟨_,by omega⟩ (by change t.val < t.val+1+d;omega)).symm)

def nextSite (k : Fin 3) (x : Ticket) (i j : ℕ) (u : Site) (t : Fin 46) (y : Ticket) :=
  let out := (firstFrame k x i).turnBit false
  if (!(Event.turn y t.val))=out then step u out
  else step (virtual k x i j) (Event.turn y t.val)

theorem ownerPath {cut : ℕ} (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t cut ((firstFrame k x i).turnBit false) a y z)
    (d : ℕ) (le : t.val+1+d≤46) :
    (Event.path k a).site (t.val+1+d) =
      walk (nextSite k x i j u t y) (resume t ((firstFrame k x i).turnBit false) y z)
        (t.val+1) d := by
  unfold nextSite resume
  rw [e.2.1,Bool.not_not]
  dsimp only
  split
  next h =>
    have r := e.2.2
    rw [if_pos h] at r
    rw [followTail r d le,Path.follows,atSite]
    change walk (step u (Event.turn a t.val)) _ _ _ = _
    rw [h]
  next h =>
    obtain ⟨q,w⟩ := seamVisit hit (virtualSite k x i j) e h
    rw [e.2.1] at q
    rw [followTail w d le,Path.follows,atSite]
    change walk (step u (Event.turn a t.val)) _ _ _ = _
    rw [q]
#print axioms ownerPath
end

variable {k : Fin 3} {x : Ticket} {i j : ℕ} {u : Site} {t : Fin 46} {a y z : Ticket}
variable {out : Bool} {cut : ℕ}
theorem resumed (e : bridge t cut out a y z) :
    holds t cut (resume t out y z) a := by
  unfold resume
  rw [e.2.1,Bool.not_not]
  have v := e.2.2
  split <;> split at v <;> first | assumption | contradiction

theorem futureBit (e : bridge t cut out a y z) {d : ℕ} (lt : t.val<d) (last : d<46) :
    Event.turn (resume t out y z) d=Event.turn a d :=
  (resumed e).1 ⟨d,last⟩ lt

theorem laterRank (ts : t.val=i+1+j) (hj : j≤9)
    (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t (pivot k x t out u) out a y z)
    {d : ℕ} (lt : t.val<d)
    (sent : Sibling (Event.path k a) d=Sibling (Event.path k x) d) :
    Event.digits (resume t out y z) d=Event.digits a d := by
  have apart : u≠(Event.path k x).site t.val := ts.symm ▸ apartSite k x i j hj hit
  rw [resume,e.2.1,Bool.not_not]
  exact activeDigit k x t out u atSite apart e d lt sent

def transferredEnd (k : Fin 3) (x : Ticket) (i j : ℕ) (u : Site) (t : Fin 46)
    (y z : Ticket) : Contacts.End :=
  let r := resume t ((firstFrame k x i).turnBit false) y z
  ⟨walk (nextSite k x i j u t y) r (t.val+1) (44-(t.val+1)),
    Event.turn r 44,Event.turn r 45,Event.last r⟩

theorem guardEnd (early : t.val<44)
    (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t cut ((firstFrame k x i).turnBit false) a y z) :
    transferredEnd k x i j u t y z=Event.terminal k a := by
  have p := ownerPath atSite hit e (44-(t.val+1)) (by omega)
  rw [show t.val+1+(44-(t.val+1))=44 by omega] at p
  let r := resume t ((firstFrame k x i).turnBit false) y z
  have m : (splitRanks r.2).2=(splitRanks a.2).2 := (resumed e).2.2
  have l : Event.last r=Event.last a := by unfold Event.last;rw [m]
  change Contacts.End.mk _ (Event.turn r 44) (Event.turn r 45) (Event.last r)=_
  rw [←p,futureBit e early (by decide),futureBit e (by omega : t.val<45) (by decide),l]
  rfl
#print axioms laterRank
#print axioms guardEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
