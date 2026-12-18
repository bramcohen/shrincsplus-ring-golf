import Uniform2754HighSourceCoarse
import Uniform2754ChainRepairGapStems
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {j : ℕ}
structure Seen (k : Fin 3) (j : ℕ) where
  owner : Fin (Event.width k)
  path : Fin (j+2) → Site
  direction : Bool
  digit : ℕ
  deriving DecidableEq

def obs (k : Fin 3) (j : ℕ) (x : Ticket) : Seen k j :=
  ⟨Event.owner k x,fun t => (Event.path k x).site t.val,Event.turn x j,Event.digits x j⟩

theorem openObs (hj : j<44) (s : Seen k j) : Exposed k (j+1) (fun x => obs k j x=s) := by
  intro a ha n x b h
  rw [←h]
  unfold obs
  congr 1
  · exact Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner x a b))
  · funext u;exact Wide.start k x a b (by omega) (by omega)
  · exact Wide.before x a b (t:=j) ha (by omega)
  unfold Event.digits
  rw [Wide.ranks]

theorem looseObs {d} (hd : j/4<d) (s : Seen k j) : loose d (fun x => obs k j x=s) := by
  intro x y h e u
  rw [←u]
  unfold obs
  have a : Event.owner k y=Event.owner k x := congrArg
    (fun v => Event.owner k (v,x.2)) h.symm
  have b : Event.turn y j=Event.turn x j := congrArg (fun v => Event.turn (v,x.2) j) h.symm
  rw [a,b,←samePath k h,←digitEq (x:=x) (y:=y) e hd]

theorem keepSite (e : obs k j x=obs k j r) (t) (l : t ≤ j+1) :
    (Event.path k x).site t=(Event.path k r).site t :=
  congrArg (fun s => s.path ⟨t,by omega⟩) e

theorem keepDir (e : obs k j x=obs k j r) :
    (Event.path k x).dir j=(Event.path k r).dir j := congrArg Seen.direction e

theorem keepFrame (e : obs k j x=obs k j r) :
    firstFrame k x j=firstFrame k r j := by
  unfold firstFrame Sibling
  rw [keepSite e _ (by omega),keepDir e]

theorem keepTrack (e : obs k j x=obs k j r) (a : Mode j) :
    track k x j a=track k r j a := by
  have same {t} (h : t≤j+1) (y : Ticket) :
      HighSource.follows k x y t=HighSource.follows k r y t := by
    unfold HighSource.follows
    exact forall_congr fun u => forall_congr fun l => by rw [keepSite e u (by omega)]
  funext y
  rcases a with _|(_|⟨u,b⟩)
  · have h : Event.owner k x=Event.owner k r := congrArg Seen.owner e
    simp only [track,h]
  · have h : Event.digits x j=Event.digits r j := congrArg Seen.digit e
    simp only [track,h,same (t:=j+1) le_rfl]
  simp only [track,same (t:=u.val) (by omega),releaseFrame,
    keepSite e (u.val+1) (by omega),keepDir e]
#print axioms keepTrack
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

