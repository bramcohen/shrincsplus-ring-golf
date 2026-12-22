import Uniform2754CompleteDecode
import Uniform2754CompletePost
import Uniform2754CompleteTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary
variable {H : Ticket → Prop} {t d : ℕ}

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {s : ℕ}

def activeRecord (k : Fin 3) (p : Fin 44) (s : ℕ) (y : Ticket)
    (z : Ticket × Ticket) : Post.Record :=
  let a := branch k y p s z
  ⟨fun i => a.site i.val,fun i => a.dir i.val,
    fun i => Event.digits z.1 i.val,Event.last z.1⟩

theorem agreesActive (z : Ticket × Ticket)
    (start : (firstFrame k x p.val).atSite s
      ((Event.path k z.1).site (p.val+1+s)) (1024+size s)) :
    Post.Agrees k (p.val+1+s+1) z.1 (activeRecord k p s x z) := by
  constructor
  · intro i lo hi
    rw [Post.pos,dif_pos hi]
    exact linked z start lo (by omega)
  · intro i lo hi
    rw [Post.dir,dif_pos hi]
    exact linkedBit (p:=p) (g:=s) (k:=k) (x:=x) z lo hi
  · intro i _ hi
    rw [Post.rank,dif_pos hi]
    rfl
  rfl

/-- The original near ticket retains its ranks. Only the selected
continuation is read after the common child. -/
def records (i : Fin n) (p : Fin 44) (s : ℕ) (k : Fin 3) (y : Ticket)
    (w : Bucket n × Ticket) (a : Fin n) : Post.Record :=
  if a = i then activeRecord k p s y
    (recoverPair p.val (p.val+1+s) y ((firstFrame k y p.val).turnBit false) (w.1 i,w.2))
  else Post.full k (w.1 a)

theorem agreesPlaced (i : Fin n) (hi : p.val+1+s < 46) (k : Fin 3) (y : Ticket)
    (a : Bucket n) (v : Ticket)
    (start : (firstFrame k y p.val).atSite s
      ((Event.path k (a i)).site (p.val+1+s)) (1024+size s)) (q : Fin n) :
    Post.Agrees k (p.val+1+s+1) (a q) (records i p s k y (place i p s s k y a v) q) := by
  by_cases e : q = i
  · subst q
    rw [records,if_pos rfl,survivor i hi k y a v]
    exact agreesActive (a i,v) start
  rw [records,if_neg e]
  simp only [place,lt_self_iff_false,if_false,insertPair,Function.update_of_ne e]
  exact Post.onFull _

def test (i : Fin n) (p : Fin 44) (s : ℕ) (k : Fin 3) (x : Ticket)
    (w : Bucket n × Ticket) :=
  let d := stopIndex p.val s w.2
  let y := force p.val d (len s d) x
  if d < s then Reentry.Uniform2754.HighSource.suffix k n y p.val w.1
  else Post.accepts k y (p.val+1+s+1) (records i p s k y w)

theorem placedTest (i : Fin n) (hi : p.val+1+s < 44) (hd : d ≤ s)
    (a : Bucket n) (z : Ticket)
    (start : (firstFrame k x p.val).atSite s
      ((Event.path k (a i)).site (p.val+1+s)) (1024+size s)) :
    let y := force p.val d (len s d) x
    Reentry.Uniform2754.HighSource.suffix k n y p.val a →
      test i p s k x (place i p s d k y a (force p.val d (len s d) z)) := by
  intro y ok
  have high : p.val+1+s < 46 := by omega
  unfold test
  rw [placedStop i hd high]
  by_cases early : d < s
  · simp only [place,if_pos early];exact ok
  have eq : d = s := by omega
  subst d
  simp only [lt_self_iff_false,if_false]
  have q := (forcedPast k p.val s (len s s) x).1
  have mark : (firstFrame k y p.val).atSite s
      ((Event.path k (a i)).site (p.val+1+s)) (1024+size s) := by
    unfold y
    rw [pastFrame q]
    exact start
  exact Post.suffix (agreesPlaced i high k y a _ mark) (by omega) hi ok

#print axioms placedTest
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
