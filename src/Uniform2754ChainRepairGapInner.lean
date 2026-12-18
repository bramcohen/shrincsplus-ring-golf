import Uniform2754ChainRepairGapAge
import Uniform2754ChainRepairGapMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Uniform2754.HighSource
variable {a w : Path} {r : Choice} {t i s : ℕ}

theorem outerOffset {v : Bool} (h : a.site t=pairSite (w.site t) v true) :
    ¬(releaseFrame w t (t+1)).atSite 0 (a.site (t+1)) 1 := by
  unfold releaseFrame;rw [Path.follows,Path.follows,h]
  cases v <;> cases p : a.dir t <;> cases q : w.dir t <;>
    simp [releaseFrame,FrameOf.atSite,orient,size,Geometry.same,pairSite,step,p,q] <;> omega

theorem plainOffset (h : (event a w t).out=true) :
    ¬(releaseFrame w t (t+1)).atSite 0 (a.site (t+1)) 1 := by
  have m := leave a w t h
  cases p : (event a w t).extra <;> cases q : w.dir t <;>
    simp [releaseFrame,FrameOf.atSite,orient,size,Geometry.same,Release,unitTape,p,q] at m ⊢ <;> omega

theorem onlyInner (fit : Choice.Matches a w s r)
    (lit : r.shape≠.dark) (gone : (r.shape.atSlot 3).live≠true)
    (e : r.shape.finalBit=i+1)
    (h : (releaseFrame w (s+i) (s+i+1)).atSite 0 (a.site (s+i+1)) 1) :
    ∃ v,r=.muted i false v := by
  cases r with
  | muted j o v =>
    have u : j=i := by simp [Choice.shape,Run.finalBit] at e;exact e
    subst j
    cases o
    · exact ⟨v,rfl⟩
    exact (outerOffset fit.2.2.2.1 h).elim
  | plain r =>
    obtain ⟨q,_⟩ := (Run.outOrLive (r:=r) fit.1.1 lit).resolve_left (fun z => gone z.1)
    change r.finalBit=i+1 at e
    rw [e,Nat.add_sub_cancel] at q
    have u := (Run.span (r:=r) fit.1.1 lit).2.2
    have p : (slot a w s i).out=true := by rw [fit.1.2 _ (by omega)];exact q
    exact (plainOffset (t:=s+i) p h).elim

variable {H : Type} {m : Mask} {u b : ℕ} {f : Fin 4 → Bool}
theorem innerRole {g : Status} {l : Role} {v : Bool} (h : Choice.muted i false v ∈ offers g u b f l) :
    ∃ a : Fin 4,l=some (a,false) ∧ a.val=i := by
  cases l with
  | none => obtain ⟨_,_,q⟩ := List.mem_map.mp h;contradiction
  | some p =>
    rcases p with ⟨a,o⟩
    rw [offers] at h;split at h
    · contradiction
    cases o
    · obtain ⟨t,_,e⟩ := List.mem_map.mp h
      split at e
      · exact ⟨a,rfl,(Choice.muted.inj e).1⟩
      contradiction
    simp [Choice.reserved] at h

theorem roleUnique (l : Labeling m H) (j k : H) (a c : Fin 4) (v : Bool)
    (hj : role l j=some (a,v)) (hk : role l k=some (c,v)) (e : a.val=c.val) : j=k := by
  rw [role] at hj hk
  split at hj <;> try contradiction
  split at hk <;> try contradiction
  rename_i s t
  have y : s.choose=t.choose := Prod.ext (Subtype.ext (by
    exact ((Prod.mk.inj (Option.some.inj hj)).1.trans (Fin.ext e)).trans
      (Prod.mk.inj (Option.some.inj hk)).1.symm))
    ((Prod.mk.inj (Option.some.inj hj)).2.trans (Prod.mk.inj (Option.some.inj hk)).2.symm)
  exact s.choose_spec.symm.trans ((congrArg l y).trans t.choose_spec)
#print axioms onlyInner
#print axioms roleUnique
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
