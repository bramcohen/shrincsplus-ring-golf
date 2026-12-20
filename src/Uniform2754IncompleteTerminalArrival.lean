import Uniform2754IncompleteTerminalContact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {j : ℕ} {x : Ticket} {v : Role} {bs : List Bool}

def activation (B : ℕ) (bs : List Bool) (j : ℕ) (a : Event) (tail : List Bool) : Role :=
  let y := loc B (origin bs) j
  let c := turnAt B (origin bs) j
  let p := requirement y c a
  ⟨j-B,p.1.val,p.2::tail⟩

theorem normalSource (s : Site) (B j : ℕ) (y : Site) (c : Bool) :
    normal s B j (Reentry.source y c) = Reentry.source (normal s B j y) c := by
  apply Fin.ext
  simp only [normal,siteAt,Reentry.source]
  omega

theorem landingBounds {y : Site} {c : Bool} {a : Event} {d : ℕ}
    (h : a.arrival = true) (bound : (y.val : ℤ) < size d) (sm : d ≤ 9) :
    1024 ≤ ((requirement y c a).1.val : ℤ) ∧
    ((requirement y c a).1.val : ℤ) ≤ 1024 + size d := by
  have sz := size_mono sm
  change size d ≤ 512 at sz
  cases a <;> cases c <;> simp [Event.arrival,requirement,Reentry.source] at h ⊢ <;> omega

theorem arrive (lo : 36 ≤ B) (lj : B ≤ j) (hj : j < 44)
    (z : contact k B r x v) (eq : bs = readBits r B (46-B))
    (hit : (Reentry.event (Event.path k x) (Event.path k r) j).arrival = true) :
    v = activation B bs j (Reentry.event (Event.path k x) (Event.path k r) j)
      (readBits x (j+1) (45-j)) := by
  let y := (Event.path k r).site j
  let c := (Event.path k r).dir j
  let s := (Event.path k r).site B
  let a := Reentry.event (Event.path k x) (Event.path k r) j
  have u : ((Event.path k x).site j,Event.turn x j) = requirement y c a := forced hit
  have cur : (normal s B j ((Event.path k x).site j),Event.turn x j) =
      requirement (normal s B j y) c a := by
    have e := congrArg (fun t : Site × Bool => (normal s B j t.1,t.2)) u
    change a.arrival = true at hit
    cases tag : a <;> rw [tag] at hit e <;> simp [Event.arrival,requirement,normalSource] at hit e ⊢
    all_goals exact e
  have lim : ((normal s B j y).val : ℤ) < size (j-B) := by
    obtain ⟨d,l,h,a⟩ := primaryReach k r lj
    have sz := size_mono (show j-B ≤ 9 by omega)
    change size (j-B) ≤ 512 at sz
    unfold Geometry.same at a
    simp only [normal,s,y,siteAt]
    omega
  have h := landingBounds (y:=normal s B j y) (c:=c) (a:=a) hit lim (by omega)
  let pos : ℤ := (requirement (normal s B j y) c a).1.val
  have atS : (face k B r).atSite (j-B) ((Event.path k x).site (B+(j-B))) pos := by
    rw [Nat.add_sub_of_le lj]
    unfold pos
    rw [←cur]
    simp only [face,FrameOf.atSite,orient,Geometry.same,normal,siteAt,s,
      Bool.false_eq_true,if_false]
    omega
  have vEq := exactRole lo z (by omega : B+(j-B) ≤ 45) (Or.inr h) atS
  rw [Nat.add_sub_of_le lj,show 46-j=45-j+1 by omega,readBits] at vEq
  have g := targetTracks k r (B:=B) (by omega)
  have l : B+(origin (readBits r B (46-B))).lag ≤ j := lj
  rw [activation,eq,g.pos l (by omega),g.dir l (by omega)]
  rw [show Event.turn x j = (requirement (normal s B j y) c a).2 from congrArg Prod.snd cur] at vEq
  exact vEq

#print axioms arrive
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
