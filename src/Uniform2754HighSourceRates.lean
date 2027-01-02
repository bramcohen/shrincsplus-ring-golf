import Uniform2754HighSourceWindow
import Uniform2754HighSourceTargets
import Uniform2754HighSourceFrame
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

section
open Contacts Batch Finset
section
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {H : Type} {w : Path} {p : Tapes H} {i r j : ℕ} {d x : ℤ} {u : H}
theorem physicalRelease (time : r ≤ i+1)
    (start : (releaseFrame w i r).atSite 0 (p.pos u r) d)
    (m : (siblingFrame w i).marker p (i+1) j x u) :
    ∃ h, h<2^(i+1-r) ∧ (0 < i+1-r → 0<h) ∧ release (i+1-r) j h d := by
  obtain ⟨h,hlo,last,coord⟩ := siblingSuffix w i r time
  refine ⟨h,hlo,last,?_⟩
  have z := combineFrames (f:=releaseFrame w i r) (g:=siblingFrame w i) rfl coord m.2.2
  have e := FrameOf.advanceSite (p:=p) (a:=u) (t:=r) (i:=0) start (i+1-r+j)
  rw [zero_add,←Nat.add_assoc,Nat.add_sub_of_le time] at e
  obtain ⟨v,vlo,vhi,c⟩ := e
  have eq := Eq.trans c z
  have l := m.1
  have b := m.2.1
  change meets d (size (i+1-r+j)) (size j) ((h:ℤ)*size j)
  refine ⟨size (i+1-r+j)*d+v,size j*((h:ℤ)-1)+(1024+x),?_,?_,?_,?_,eq⟩
  · rw [mul_comm d]; omega
  · rw [mul_comm d]; omega
  · rw [mul_sub,mul_one,mul_comm (size j)];omega
  rw [mul_sub,mul_one,mul_comm (size j)];omega

theorem physicalFee {height : ℕ} {xs : List (Cover.Mark H)}
    (e : Cover.Complete (siblingFrame w i) p (i+1) height xs) (hh : height≤11)
    (z : Cover.Mark H) (mem : z ∈ xs)
    (lo : -4≤d) (hi : d≤4) (pos : 1≤r) (time : r ≤ i+1)
    (start : (releaseFrame w i r).atSite 0 (p.pos z.key r) d) :
    2^(11-(i+1-r+z.i)) ≤ (baseFee (i+1) r * priorFee d) * (if 11≤xs.length then 2 else 1) := by
  have m := (Cover.Band.Trail.after _ e _ mem).1.2
  obtain ⟨h,b,last,t⟩ := physicalRelease time start m
  rcases (ageFees lo hi pos time b last t).1 with good | ⟨_,dd,jj,v,q⟩
  · split <;> omega
  have depth := Cover.levels e hh z mem
  rw [v,q,if_pos (show 11≤xs.length by omega),dd]
  decide
end

variable {H : Type} {w : Path} {p : Tapes H} {i : ℕ}

def feeProduct (w : Path) (p : Tapes H) (i : ℕ) (xs : List (Cover.Mark H)) :=
  ∀ (s : Finset H) (z : H → Cover.Mark H) (r : H → ℕ) (d : H → ℤ) (inner : H),
    (∀ a ∈ s, z a ∈ xs ∧ (z a).key=a) →
    (∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4) →
    (∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a)) →
    (∀ a ∈ s, r a=i+1 → d a=1 → a=inner) →
    (∏ a ∈ s, 2^(11-(i+1-r a+(z a).i))) ≤
      (∏ a ∈ s, baseFee (i+1) (r a) * priorFee (d a)) * (if 11≤xs.length then 2 else 1)

theorem once {height : ℕ} {xs : List (Cover.Mark H)}
    (e : Cover.Complete (siblingFrame w i) p (i+1) height xs) (hh : height≤11) :
    feeProduct w p i xs := by
  intro s z r d inner marks valid site unique
  let : DecidableEq H := Classical.typeDecidableEq H
  let g := if 11≤xs.length then 2 else 1
  have all (a : H) (ha : a ∈ s) : 2^(11-(i+1-r a+(z a).i)) ≤
      (baseFee (i+1) (r a) * priorFee (d a)) * (if a=inner then g else 1) := by
    obtain ⟨mem,key⟩ := marks a ha
    obtain ⟨pos,time,lo,hi⟩ := valid a ha
    have start : (releaseFrame w i (r a)).atSite 0 (p.pos (z a).key (r a)) (d a) := by
      rw [key]
      exact site a ha
    by_cases q : a=inner
    · rw [if_pos q]
      exact physicalFee e hh (z a) mem lo hi pos time start
    rw [if_neg q,mul_one]
    have m := (Cover.Band.Trail.after _ e _ mem).1.2
    obtain ⟨h,b,last,t⟩ := physicalRelease time start m
    rcases (ageFees lo hi pos time b last t).1 with good | ⟨u,v,_⟩
    · exact good
    exact (q (unique a ha u v)).elim
  have bound := prod_le_prod (fun _ _ => Nat.zero_le _) all
  rw [prod_mul_distrib,prod_ite_eq'] at bound
  refine bound.trans (Nat.mul_le_mul_left _ ?_)
  dsimp only [g]
  split_ifs <;> decide

theorem fullFees (k : Fin 3) {n i : ℕ} {a : Bucket n} {r : Ticket} (e : fullAt i k n a r) :
    ∃ xs, Cover.Complete (firstFrame k r i) (Event.tapes k a) (i+1) (min 11 (45-i)) xs ∧
      3≤xs.length ∧ feeProduct (Event.path k r) (Event.tapes k a) i xs := by
  obtain ⟨xs,h,t,_⟩ := Cover.selectFull k e
  exact ⟨xs,h,t,once h (min_le_left ..)⟩
end

def stableUntil (k : Fin 3) (r t : ℕ) (H : Ticket → Prop) :=
  ∀ x (b : Bits (min 11 (t-r))), H x →
    H (Window.rewriteBits k (t-min 11 (t-r)) x b)

theorem releasedPoint (k : Fin 3) {r t : ℕ} (hi : t≤44) (s : Site)
    (H : Ticket → Prop) (stable : stableUntil k r t H) :
    probability (fun x => H x ∧ (Event.path k x).site t=s) ≤
      probability H * ((2:ℚ)^(11-(t-r))/2048) := by
  let n := min 11 (t-r)
  have eq : t-n+n=t := by dsimp only [n];omega
  have u := Window.prefixPoint k (width:=n) (min_le_left ..)
    (a:=t-n) (by omega) s H stable
  rw [eq] at u
  refine u.trans (le_of_eq ?_)
  have g : (2:ℚ)^n * 2^(11-(t-r)) = 2048 := by
    rw [←pow_add,show n+(11-(t-r))=11 by unfold n;omega]
    norm_num
  unfold probability
  field_simp
  linear_combination - (avg fun x => Masks.ind (H x)) * g

theorem samePoint {f : FrameOf} {j : ℕ} {x : ℤ} {s t : Site}
    (a : f.atSite j s x) (b : f.atSite j t x) : s=t := by
  apply Fin.ext
  unfold FrameOf.atSite Geometry.same orient at a b
  split_ifs at a b <;> omega

theorem centerTooLate {H : Type} {w : Path} {p : Tapes H} {i j : ℕ} {u : H} {x : ℤ}
    (center : p.pos u (i+1)=w.site (i+1)) (m : (siblingFrame w i).marker p (i+1) j x u) :
    10≤j := by
  have z : (releaseFrame w i (i+1)).atSite 0 (p.pos u (i+1)) 0 := by
    rw [center]
    exact (releaseFrame w i (i+1)).zeroSite
  obtain ⟨h,b,l,t⟩ := physicalRelease le_rfl z m
  by_contra! small
  have age := releaseAge (by decide) (by decide) (by omega) b l t
  have impossible := (age.2.2 (by decide)).1
  contradiction
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
