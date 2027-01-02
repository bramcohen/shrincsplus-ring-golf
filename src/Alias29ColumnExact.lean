import Alias29ColumnPairs
import Alias29ColumnModelScan
import Alias29ColumnOffer
import Alias29ColumnFixed
import Alias29ColumnProfile
import Alias29ColumnPrepare
namespace Alias29.Shortage.Replay
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
section
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
abbrev NextOne := St → OracleComp HashSpec (Option VT × St)
variable (h : Hash) (nl nr : NextOne) (z : Sites → Ans)
def res (s : Top.Stop Sites) : Option Pair :=
  match s with
  | .found i y => some (restore z (i,y))
  | .fallback _ _ => none
def headPair (q : List (VT × VT)) := q.head?.map (Prod.map VT.val VT.val)
def active (n : ℕ) (s : Half) :=
  headPair (evalWithAnswerFn h (fillM 19 nl nr n s)).2.q

def proposed (p : Option (Sites × Top.Right)) (u : Top.Stop Sites) : Top.Stop Sites :=
  match p with | some (i,y) => .found i y | none => u
theorem commit (n : ℕ) (s : Half) (p : Option (Sites × Top.Right)) (u : Top.Stop Sites)
    (eq : p.map (restore z) = headPair s.q)
    (ih : active h nl nr n {s with q := []} = res z u) :
    active h nl nr n s = res z (proposed p u) := by
  cases s with
  | mk l r xs ys q =>
    cases q with
    | nil =>
      cases p with
      | none => exact ih
      | some v => contradiction
    | cons a q =>
      have mem : active h nl nr n ⟨l,r,xs,ys,a::q⟩ = headPair (a::q) := by
        cases n <;> simp [active,fillM,evalWithAnswerFn_pure]
      rw [mem,←show _ = headPair (a::q) from eq]
      cases p with
      | none => contradiction
      | some v => rfl
theorem pairsR (xs : List VT) (y : VT) :
    (xs.filter fun x => agree 19 x.val y.val).map (fun x => (x,y)) = pairs 19 xs [y] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split <;> rename_i e <;> simp [pairs,e] at ih ⊢ <;> exact ih
theorem pairsL (x : VT) (ys : List VT) :
    (ys.filter fun y => agree 19 x.val y.val).map (fun y => (x,y)) = pairs 19 [x] ys := by
  simp [pairs]
theorem linked (xs : List Sites) (ys : List Top.Right) (a b : List VT)
    (ea : a.map VT.val = xs.map (val z)) (eb : b.map VT.val = ys.map rval) :
    (Top.first (vis z) xs ys).map (restore z) = headPair (pairs 19 a b) := by
  rw [first_eq,headPair,←List.head?_map,map_pairs,ea,eb]
#print axioms commit
#print axioms linked
end

section
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open ShrincsGolf
variable (h : Hash) (xs : List Node)

def readSite (x : Site) : Ans := h (wireHN 3 0 x.i (x.k-1) x.n x.a x.b)
theorem here_eq (t : Tr) (k i : Nat) :
    (fun j => readSite h (here (htCtx 3 0 xs).lv (shp t) k i j)) = (orcT h (htCtx 3 0 xs) t k i).2 := by
  cases t <;> rfl

theorem below_eq (t : Tr) (k i : Nat) :
    assign (shp t) (fun j => readSite h (below (htCtx 3 0 xs).lv (shp t) k i j)) =
      (orcT h (htCtx 3 0 xs) t k i).1 := by
  induction t generalizing k i with
  | tip => exact Subsingleton.elim (α:=Unit) _ _
  | join b n l r ihl ihr =>
    apply Prod.ext
    · exact Prod.ext (ihl (k-1) (2*i)) (here_eq h xs l (k-1) (2*i))
    · exact Prod.ext (ihr (k-1) (2*i+1)) (here_eq h xs r (k-1) (2*i+1))

def physicalRead (s : Shp) :=
  assign s (fun j => readSite h (below (htCtx 3 0 xs).lv s 9 0 j))

open Final Alias29.Contest
open scoped Classical
attribute [local irreducible] siteBook
theorem asRead {D : Finset Query} (inc : siteBook ⊆ D) (v : Lower D) (x : D → Ans)
    (e : v.leaves x = (htCtx 3 0 xs).lv) :
    observe (physical inc v) x = physicalRead (table x) xs (tr 3) := by
  unfold observe physicalRead
  apply congrArg (assign _)
  funext j
  let d := wireAddress inc (v.leaves x) j
  have a : x d = table x d.val := by
    unfold table extend
    simp [d.property]
  change x d = _
  rw [a]
  change table x (below (v.leaves x) (tr 3) 9 0 j).query = _
  rw [Site.wire (addressOK (v.leaves x) j),e]
  rfl
#print axioms asRead
#print axioms below_eq
end

section
section
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
variable (h : Hash) (nl nr : NextOne) (n : Nat) (l r : St) (a b : List VT)

theorem pushL (e : a.length = b.length) :
    active h nl nr (n+1) ⟨l,r,a,b,[]⟩ =
      match evalWithAnswerFn h (nl l) with
      | (none,_) => none
      | (some v,l') => active h nl nr n ⟨l',r,(a ++ [v]),b,pairs 19 [v] b⟩ := by
  rw [active,fillM]
  simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false,if_pos e,evalWithAnswerFn_bind]
  cases e' : evalWithAnswerFn h (nl l) with
  | mk o st =>
    cases o with
    | none => simp only [evalWithAnswerFn_pure]; rfl
    | some v => simp only [pairsL]; rfl

theorem pushR (e : a.length ≠ b.length) :
    active h nl nr (n+1) ⟨l,r,a,b,[]⟩ =
      match evalWithAnswerFn h (nr r) with
      | (none,_) => none
      | (some v,r') => active h nl nr n ⟨l,r',a,(b ++ [v]),pairs 19 a [v]⟩ := by
  rw [active,fillM]
  simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false,if_neg e,evalWithAnswerFn_bind]
  cases e' : evalWithAnswerFn h (nr r) with
  | mk o st =>
    cases o with
    | none => simp only [evalWithAnswerFn_pure]; rfl
    | some v => simp only [pairsR]; rfl

theorem dead {u : Option VT} (e : u.map VT.val = none) : u = none := Option.map_eq_none_iff.mp e
theorem live {u : Option VT} {v : Node} (e : u.map VT.val = some v) :
    ∃ w, u = some w ∧ w.val = v := by
  cases u with
  | none => contradiction
  | some a => exact ⟨a,rfl,Option.some.inj e⟩
#print axioms pushL
#print axioms pushR
end

section
open ShrincsGolfCandidate.Match (prs)
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
theorem outcome (h : Hash) (c : Ctx) (n : Nat) (tl tr : Tr) (k : Nat) :
    (evalWithAnswerFn h (searchM c (.join 19 n tl tr) k)).map (Prod.map VT.val VT.val) =
      (active h (nextM c tl (k-1) 0) (nextM c tr (k-1) 1) (tl.cap+tr.cap)
        ⟨St.init tl,St.init tr,[],[],[]⟩).or
        ((prs (agree 19) (UV h c tl (k-1) 0) (UV h c tr (k-1) 1)).head?) := by
  let b := 19
  have i0 := inv_init h c (.join b n tl tr) k 0
  have e0 : ta h c b tl tr k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  obtain ⟨_, _, _, _, i0⟩ := i0
  rw [e0] at i0
  obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) 0 (tl.cap + tr.cap)
    ⟨St.init tl, St.init tr, [], [], []⟩ 0 i0 (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.le_add_right _ _)

  unfold active headPair
  rw [searchM,evalWithAnswerFn_bind]
  simp only [Nat.mul_zero,Nat.zero_add] at p2
  unfold b at p2
  generalize evalWithAnswerFn h (fillM 19 (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1)
    (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩) = y at p2 ⊢
  obtain ⟨ok, ⟨l',r',xs',ys',q'⟩⟩ := y
  rcases p2 with ⟨_,o2,_,_,_⟩ | ⟨_,o2,f1,f2,_⟩
  · obtain ⟨p,q',rfl⟩ := List.exists_cons_of_ne_nil (show q' ≠ [] from o2)
    rfl
  · change q' = [] at o2
    subst q'
    obtain ⟨_,a2,_,_⟩ := batch_spec h c tl (k-1) 0 l' f1
    obtain ⟨_,b2,_,_⟩ := batch_spec h c tr (k-1) 1 r' f2
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rw [←a2,←b2,←map_pairs,List.head?_map]
    rfl
#print axioms outcome
end

section
section
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
variable (h : Hash) (nl nr : NextOne) (z : Sites → Ans)
abbrev runOne (h : Hash) (f : NextOne) (s : St) := evalWithAnswerFn h (f s)

theorem fill_eq (n : Nat) (l r : St) (a b : List VT) (xs L : List Sites) (ys R : List Top.Right)
    (ea : a.map VT.val = xs.map (val z)) (eb : b.map VT.val = ys.map rval)
    (fl : Feeds (runOne h nl) (L.map (val z)) (xs.map (val z)) l)
    (fr : Feeds (runOne h nr) (R.map rval) (ys.map rval) r) :
    active h nl nr n ⟨l,r,a,b,[]⟩ = res z (Top.fill (vis z) n L R xs ys) := by
  induction n generalizing l r a b xs ys L R with
  | zero => rw [active,fillM,evalWithAnswerFn_pure,Top.fill]; rfl
  | succ n ih =>
    have la : a.length = xs.length := by simpa using congrArg List.length ea
    have lb : b.length = ys.length := by simpa using congrArg List.length eb
    rw [Top.fill.eq_def]
    dsimp only
    by_cases step : xs.length = ys.length
    · rw [if_pos step,pushL h nl nr n l r a b (by omega)]
      cases L with
      | nil =>
        rw [List.map_nil,Feeds] at fl
        cases eq : evalWithAnswerFn h (nl l) with
        | mk o st =>
          have eo : o = none := (congrArg Prod.fst eq).symm.trans fl
          subst o
          rfl
      | cons i is =>
        rw [List.map_cons,Feeds] at fl
        obtain ⟨reply,tail⟩ := fl
        cases eq : evalWithAnswerFn h (nl l) with
        | mk o st =>
          unfold runOne at reply tail
          rw [eq] at reply tail
          by_cases dup : xs.any ((vis z).equal i) = true
          · rw [if_pos ((twin z i xs).mp dup)] at reply
            have eo : o = none := dead reply
            subst o
            simp only [if_pos dup]; rfl
          · have clean := mt (twin z i xs).mpr dup
            rw [if_neg clean] at reply
            obtain ⟨v,ev,vv⟩ := live (u:=o) reply
            subst o
            simp only [if_neg dup]
            refine Eq.trans (commit h nl nr z n ⟨st,r,a ++ [v],b,pairs 19 [v] b⟩
              (Top.first (vis z) [i] ys) (Top.fill (vis z) n is R (xs ++ [i]) ys) ?_ ?_) ?_
            · exact linked z [i] ys [v] b (by simp [vv]) eb
            · refine ih st r (a ++ [v]) b (xs ++ [i]) is ys R (by simp [ea,vv]) eb ?_ fr
              simpa using tail clean
            · cases Top.first (vis z) [i] ys <;> rfl
    · rw [if_neg step,pushR h nl nr n l r a b (by omega)]
      cases R with
      | nil =>
        rw [List.map_nil,Feeds] at fr
        cases eq : evalWithAnswerFn h (nr r) with
        | mk o st =>
          have eo : o = none := (congrArg Prod.fst eq).symm.trans fr
          subst o
          rfl
      | cons i is =>
        rw [List.map_cons,Feeds] at fr
        obtain ⟨reply,tail⟩ := fr
        cases eq : evalWithAnswerFn h (nr r) with
        | mk o st =>
          unfold runOne at reply tail
          rw [eq] at reply tail
          by_cases dup : i ∈ ys
          · rw [if_pos (List.mem_map_of_mem (f:=rval) dup)] at reply
            have eo : o = none := dead reply
            subst o
            simp only [if_pos dup]; rfl
          · have clean : rval i ∉ ys.map rval := by
              intro bad
              obtain ⟨j,hj,e⟩ := List.mem_map.mp bad
              exact dup (rval_inj e ▸ hj)
            rw [if_neg clean] at reply
            obtain ⟨v,ev,vv⟩ := live (u:=o) reply
            subst o
            simp only [if_neg dup]
            refine Eq.trans (commit h nl nr z n ⟨l,st,a,b ++ [v],pairs 19 a [v]⟩
              (Top.first (vis z) xs [i]) (Top.fill (vis z) n L is xs (ys ++ [i])) ?_ ?_) ?_
            · exact linked z xs [i] a [v] ea (by simp [vv])
            · refine ih l st a (b ++ [v]) xs L (ys ++ [i]) is ea (by simp [eb,vv]) fl ?_
              simpa using tail clean
            · cases Top.first (vis z) xs [i] <;> rfl
#print axioms fill_eq
end

open ShrincsGolfCandidate.Match (exl luv prs)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
variable (h : Hash) (c : Ctx) (n : Nat) (tl tr : Tr) (k : Nat)
    (sp : Spacious (shp tl)) (z : Sites → Ans)
    (w : Warm (shp tl) (orcT h c tl (k-1) 0).1) (u : Warm (shp tr) (orcT h c tr (k-1) 1).1)
    (read : ∀ j ∈ exl merkleNodeOf rsd (shp tl) (orcT h c tl (k-1) 0).1,
        (orcT h c tl (k-1) 0).2 j = z ((slots sp (orcT h c tl (k-1) 0).1).index j))
    (fl : Feeds (pull h c (k-1) 0 tl) (nodeValues h c (k-1) 0 tl w) [] (St.init tl))
    (fr : Feeds (pull h c (k-1) 1 tr) (nodeValues h c (k-1) 1 tr u) [] (St.init tr))
include read fl fr in
theorem normalized :
    (evalWithAnswerFn h (searchM c (.join 19 n tl tr) k)).map (Prod.map VT.val VT.val) =
      (Top.choose (planFor sp w (orcT h c tr (k-1) 1) u (tl.cap+tr.cap)) (vis z)).map (restore z) := by
  let p := planFor sp w (orcT h c tr (k-1) 1) u (tl.cap+tr.cap)
  have el : p.left.warm.map (val z) = nodeValues h c (k-1) 0 tl w :=
    asValues sp z _ read _ w.sub
  have er : p.right.warm.map rval = nodeValues h c (k-1) 1 tr u := by
    unfold p planFor nodeValues
    simp only [List.map_map,Function.comp_def,rval_right]
  have act := fill_eq h (nextM c tl (k-1) 0) (nextM c tr (k-1) 1) z p.fuel
    (St.init tl) (St.init tr) [] [] [] p.left.warm [] p.right.warm rfl rfl
    (by rw [el];exact fl) (by rw [er];exact fr)
  rw [outcome,UV_eq,UV_eq,sameNode]
  change (active _ _ _ p.fuel ⟨_,_,[],[],[]⟩).or _ = (Top.choose p (vis z)).map _
  rw [act,Top.choose]
  cases e : Top.fill (vis z) p.fuel p.left.warm p.right.warm [] [] with
  | found i y => rfl
  | fallback xs ys =>
    have b := offered sp w (orcT h c tr (k-1) 1) u (tl.cap+tr.cap) z _ read xs ys e
    dsimp only
    rw [first_eq,← b.1,← b.2]
    rfl
#print axioms normalized
end

open ShrincsGolfCandidate.Match (Shp exl)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
def subject (t : Tr) (ok : branch t = true) (k i : Nat) (o : Orc Node Ans (shp t)) :
    Warm (shp t) o := by
  cases t with
  | tip => contradiction
  | join b n l r => exact lowerSeries b n l r k i o

theorem presented (h : Hash) (c : Ctx) (t : Tr) (ok : branch t = true) (k i : Nat) :
    Feeds (pull h c k i t) (nodeValues h c k i t (subject t ok k i (orcT h c t k i).1))
      [] (St.init t) := by
  cases t with
  | tip => contradiction
  | join b n l r => exact lowerFeed b n l r k i h c

variable (h : Hash) (c : Ctx) (n : Nat) (tl tr : Tr) (k : Nat)
    (okL : branch tl = true) (okR : branch tr = true)
    (sp : Spacious (shp tl)) (z : Sites → Ans)
    (o : Orc Node Ans (shp tl)) (g : Inp Node (shp tl) → Ans)
    (t : Orc Node Ans (shp tr) × (Inp Node (shp tr) → Ans))

theorem atLists (eq : ((o,g),t) = (orcT h c (.join 19 n tl tr) k 0).1)
    (read : ∀ j ∈ exl merkleNodeOf rsd (shp tl) o, g j = z ((slots sp o).index j)) :
    (evalWithAnswerFn h (searchM c (.join 19 n tl tr) k)).map (Prod.map VT.val VT.val) =
      (Top.choose (planFor sp (subject tl okL (k-1) 0 o) t (subject tr okR (k-1) 1 t.1)
        (tl.cap+tr.cap)) (vis z)).map (restore z) := by
  change ((o,g),t) = (orcT h c tl (k-1) 0,orcT h c tr (k-1) 1) at eq
  have eo := congrArg (fun v => v.1.1) eq
  have eg := congrArg (fun v => v.1.2) eq
  have et := congrArg Prod.snd eq
  dsimp only at eo eg et
  subst o g t
  exact normalized h c n tl tr k sp z _ _ read (presented h c tl okL _ _) (presented h c tr okR _ _)
#print axioms atLists
end

open ShrincsGolfCandidate.Match (Shp)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
variable {D : Type} [DecidableEq D]

structure Exact (s : Shp) (t : Tr) (p : Placement D (Address s)) extends Schedule s p where
  replay : ∀ (x : D → Ans) (z : Sites → Ans) (h : Hash) (xs : List Node),
    observe p (left.install x z) = physicalRead h xs s →
    (evalWithAnswerFn h (searchM (htCtx 3 0 xs) t 9)).map (Prod.map VT.val VT.val) =
      (Top.choose (plan x) (vis z)).map (restore z)

def make (s : Shp) (t : Tr) (et : shp t = s) (es : tr 3 = s) (ok : layout t = true)
    (p : Placement D (Address s)) : Exact s t p := by
  subst s
  cases t with
  | tip => contradiction
  | join b n l r =>
    have eb : b = 19 := by
      by_contra ne
      rw [layout.eq_def] at ok
      split at ok
      next heq => exact ne (Tr.join.inj heq).1
      · contradiction
    subst b
    change (branch l && branch r) = true at ok
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp ok
    let sp := spacious3 19 n (shp l) (shp r) es
    let a := Slice.prepare (l:=shp l) (r:=shp r) p sp n
      (fun x => subject l L 8 0 (Slice.low p x))
      (fun x => subject r R 8 1 (Slice.right p x).1) (fun _ => l.cap + r.cap)
    refine ⟨a,?_⟩
    intro x z h xs eq
    have same := Slice.same p sp x z
    let y := (Slice.left p sp).install x z
    change ((Slice.low p y,Slice.read p y),Slice.right p y) =
      assign (shp (.join 19 n l r)) (fun j => readSite h (below (htCtx 3 0 xs).lv (shp (.join 19 n l r)) 9 0 j)) at eq
    rw [show Slice.low p y = Slice.low p x from Slice.low_eq p same,
      show Slice.right p y = Slice.right p x from Slice.right_eq p same,below_eq h xs] at eq
    exact atLists h (htCtx 3 0 xs) n l r 9 L R sp z _ _ _ eq (Slice.reads p sp x z)
#print axioms make
end
end Alias29.Shortage.Replay
