import Uniform2754OrdinaryHistoryProbeTreeBack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
section
section
section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem origin (e : Boundary) (x : Site) (b : Bool) :
    coneOf x (layer e+1) (step (parentAt e x) b) := by
  have h := indexBound e
  have k : b.toNat  ≤  1 := by cases b <;> decide
  refine ⟨2*index e-1+b.toNat,by rw [pow_succ];omega,?_⟩
  simp only [step,parentAt,pow_succ]
  have f : x.val*(2^layer e*2)+(2*index e-1+b.toNat)+2049 =
       2*(x.val*2^layer e+index e+1024)+b.toNat := by
    rw [←mul_assoc, mul_comm (_*_) 2, mul_add 2 (_+_) 1024,mul_add 2 _ (index e)]
    omega
  rw [← Nat.add_mod_right (x.val*(2^layer e*2)+(2*index e-1+b.toNat)) 2049,f]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem born (e : Boundary) (time : n=t+1+layer e)
    (atSite : a.site n = parentAt e (Sibling w t)) (h : n ≤ m) (b : Bool) :
    sideCone w t m (step (a.site m) b) := by
  refine ⟨by omega,?_⟩
  induction h generalizing b with
  | refl =>
    rw [atSite,show n-t=layer e+1 by omega]
    exact origin e _ _
  | @step i l ih =>
    have hti : t ≤ i := le_trans (by omega : t ≤ n) l
    rw [a.follows,Nat.succ_sub hti]
    exact stepDown (ih _) _

theorem bornPair (e : Boundary) (time : n=t+1+layer e)
    (atSite : a.site n = parentAt e (Sibling w t)) (h : n ≤ m)
    (p : Pair (a.site m) y) : sideCone w t m y := by
  rcases p with p|p
  · exact p.symm ▸ born e time atSite h false
  exact p.symm ▸ born e time atSite h true
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem childTrace (ys : List Bool) (l : s ≤ n) (h : n < s+ys.length) :
    ∃ y,Pair (trace ys s x n) y ∧ coneOf x (n+1-s) y := by
  induction ys generalizing s x with
  | nil => simp at h;omega
  | cons b ys ih =>
    rw [List.length_cons] at h
    rw [trace]
    split
    · rename_i g
      subst n
      rw [show s+1-s=0+1 by omega]
      exact ⟨_,incomingPair x b,stepDown (here x) _⟩
    obtain ⟨y,p,q⟩ := ih (s:=s+1) (x:=step x b) (by omega) (by omega)
    refine ⟨_,p,?_⟩
    rw [show n+1-s=n+1-(s+1)+1 by omega]
    exact stepUp q

theorem oneSlot (e : Boundary) (time : n=t+1+layer e) (atSite : a.site n = parentAt e (Sibling w t))
    (lo : 36 ≤ t) (low : 36 ≤ s) (high : n ≤ 45) (lt : s < n)
    (ys : List Bool) (len : ys.length=45-s)
    (p : a.site n=trace ys (s+1) (Sibling w s) n) :
    t=s := by
  obtain ⟨y,k,g⟩ := childTrace (s:=s+1) (n:=n) (x:=Sibling w s) ys (by omega) (by omega)
  rw [←p] at k
  exact oneSide lo low high (bornPair e time atSite le_rfl k) ⟨by omega,by simpa using g⟩
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

variable {J : Type} {ranks : Ranks J} {j : J} {c : PhysicalRanks.Column}
    {r : Atom (entire w)} {ys : List Bool}
theorem hitsOne (g : report (entire w) a c=some r)
    (e : Boundary) (time : 36+r.1.val.1.val=t+1+layer e)
    (site : r.1.val.2=parentAt e (Sibling w t)) (lo : 36 ≤ t)
    (h : serves w ranks (completePath a c) c j (.later s ys)) : t=s := by
  have pos := (present g).2
  have k := pos.trans site
  obtain ⟨low,hi,len,_⟩ := show serves w ranks (completePath a c) c j (.later s ys) from h
  have q := (beforeOrAfter (ranks:=ranks) (j:=j) g low hi len).mp h
  rcases q with ⟨l,d⟩|⟨l,d⟩
  · have p : Pair ((completePath a c).site s) (Sibling w s) := by
      rcases d with ⟨_,m⟩|⟨_,m,_⟩
      · change (completePath a c).site (s+1) = Sibling w s at m
        rw [Path.follows] at m
        exact m ▸ pairStep _ _
      change step ((completePath a c).site s) (!((completePath a c).dir s))=Sibling w s at m
      exact m ▸ pairStep _ _
    exact oneSide lo low (by omega) (bornPair e time k l p)
      ⟨le_rfl,by rw [Nat.sub_self];exact here _⟩
  exact oneSlot e time k lo low (by omega) l ys len (pos.trans d)
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem lateGuard (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    {b : Bool} (p : Pair (a.site 44) (step (w.site 44) b)) : 36+n ≤ 44 := by
  by_cases h : a.site 44=w.site 44
  · exact centerBefore f k (by decide) le_rfl h
  apply le_of_eq
  apply frontBefore f k (by decide) le_rfl
  rcases p with p|p <;> exact aliasNeeded h p.symm

theorem noGuard (e : Boundary) (time : 36+n=t+1+layer e)
    (pos : a.site (36+n)=parentAt e (Sibling w t)) (lo : 36 ≤ t) (hi : t < 44)
    (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    {g l : GuardWord} {i : Fin 4}
    (h : Masks.supplies (endAt a g) (endAt w l) i) : False := by
  have right {b : Bool} (p : Pair (a.site 44) (step (w.site 44) b)) : False := by
    have hit := bornPair e time pos (lateGuard f k p) p
    have r := back (s:=t+1) (m:=45) (t:=44) (w:=w) (y:=step (w.site 44) b)
      (stepDown (here _) b) (by omega) (by omega)
    exact notBoth lo (by decide) hit (by rw [show 44-t=45-(t+1) by omega];exact r)
  have ender {b c : Bool}
      (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) c)) : False := by
    rw [←a.follows] at p
    have hit := bornPair e time pos (by omega) p
    have r := back (s:=t+1) (m:=46) (t:=44) (w:=w) (y:=step (step (w.site 44) b) c)
      (stepDown (stepDown (here _) b) c) (by omega) (by omega)
    exact notBoth lo (by decide) hit (by rw [show 45-t=46-(t+1) by omega];exact r)
  have branch {b c d : Bool}
      (p : step (step (a.site 44) (a.dir 44)) d = step (step (w.site 44) b) c) :
      False := ender (p ▸ pairStep _ _)
  have side {b c : Bool} (p : step (a.site 44) b = step (w.site 44) c) : False :=
    right (p ▸ pairStep _ _)
  unfold Masks.supplies at h
  split at h
  · rcases h with h|⟨h,_⟩ <;> exact branch h
  split at h
  · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact branch h
  rcases h with (h|⟨h,_⟩)|h
  · exact side h
  · exact side h
  exact ender h
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

omit [Fintype J] in
theorem onlyHere (lo : 36 ≤ t) (hi : t < 44) (w : Path) (e : ↥(internal (45-t)))
    (a : Pattern (position w lo e).val) (j : J) {q : Probe}
    (h : q ∈ recorded w ranks S (some ⟨position w lo e,a⟩,j)) :
    ∃ ys,q=.later t ys := by
  obtain ⟨a',k,g⟩ := reportExist (position w lo e) a
  have u := (mem_filter.mp h).1
  rw [←g] at h
  have z := (exactRecord k u).mp h
  have time : 36+(position w lo e).val.1.val=t+1+layer e.val := by
    simp only [position];omega
  cases q with
  | early | cover => exact False.elim z
  | later s ys =>
    have eq := hitsOne g e.val time rfl lo z
    exact ⟨ys,by rw [eq]⟩
  | last i =>
    have g' := present g
    have front : frontier w (position w lo e).val.1.val
        ((completePath a' a.1).site (36+(position w lo e).val.1.val)) := by
      rw [g'.2]
      exact g'.1
    exact False.elim (noGuard e.val time g'.2 lo hi front (by omega)
      (g:=ranks.column a.1) (l:=ranks.last) (i:=i) z)

theorem isolate (w : Path) (lo : 36 ≤ t) (hi : t < 44)
    (U V : Finset Probe) (eq : ∀ ys,Probe.later t ys ∈ U ↔ Probe.later t ys ∈ V)
    (u : ↥(entire w)) (hu : u ∈ sitesOf w lo) :
    Center.occupancy v S w ranks U u = Center.occupancy v S w ranks V u := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hu
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  have h (q : Probe) (hq : q ∈ recorded w ranks S (some ⟨position w lo e,a⟩,j)) :
      q ∈ U ↔ q ∈ V := by
    obtain ⟨ys,rfl⟩ := onlyHere ranks lo hi w e a j hq
    exact eq ys
  have k : (∀ q ∈ U,q ∉ recorded w ranks S (some ⟨position w lo e,a⟩,j)) ↔
      (∀ q ∈ V,q ∉ recorded w ranks S (some ⟨position w lo e,a⟩,j)) :=
    ⟨fun g q hq z => g q ((h q z).mpr hq) z,fun g q hq z => g q ((h q z).mp hq) z⟩
  simp only [k]
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem classify (xs : List Bool) :
    (∃ b,xs = List.replicate xs.length b) ∨ ∃ e b,xs = address e b := by
  induction xs with
  | nil => exact Or.inl ⟨false,rfl⟩
  | cons a xs ih =>
    rcases ih with ⟨b,h⟩|⟨e,b,rfl⟩
    · cases xs with
      | nil => exact Or.inl ⟨a,rfl⟩
      | cons c xs =>
        by_cases u : b=a
        · subst b
          exact Or.inl ⟨a,by rw [List.length_cons,List.replicate_succ];exact congrArg (List.cons a) h⟩
        have k : b=(!a) := by cases a <;> cases b <;> simp_all
        right
        refine ⟨.joint xs.length,a,?_⟩
        rw [address,←k]
        exact congrArg (List.cons a) h
    exact Or.inr ⟨.inside a e,b,rfl⟩

theorem interior (lo : 36 ≤ t) {u : ↥(entire w)}
    (e : Boundary) (time : 36+u.val.1.val=t+1+layer e)
    (site : u.val.2=parentAt e (Sibling w t)) :
    u ∈ sitesOf w lo := by
  have h : e ∈ internal (45-t) := (inside _ _).mpr (by omega)
  refine mem_image.mpr ⟨⟨e,h⟩,mem_univ _,Subtype.ext (Prod.ext (Fin.ext ?_) ?_)⟩
  · simp only [position];omega
  exact site.symm
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem moveTrace (lo : 36 ≤ t) (hi : t<44) {u : ↥(entire w)}
    (free : u ∉ sitesOf w lo)
    {X Y : Leaves} (eq : wire X = wire Y)
    {ys : List Bool} (hy : ys ∈ paths X) (len : ys.length=45-t)
    (after : t < 36+u.val.1.val)
    (p : u.val.2=trace ys (t+1) (Sibling w t) (36+u.val.1.val)) :
    ∃ zs ∈ paths Y,u.val.2=trace zs (t+1) (Sibling w t) (36+u.val.1.val) := by
  let d := 36+u.val.1.val-(t+1)
  have h : d < ys.length := by dsimp [d];omega
  have e : 36+u.val.1.val=t+1+d := by dsimp [d];omega
  obtain ⟨xs,b,z,rfl,g⟩ := cutList ys d h
  rcases classify (xs++[b]) with ⟨r,k⟩|⟨f,r,k⟩
  · rw [List.length_append,List.length_singleton,g] at k
    have m : side r (d+1) (paths X) := ⟨z,by rw [←k];simpa using hy⟩
    rw [←reaches,reach,eq] at m
    obtain ⟨v,hv⟩ := (reaches Y r d).mp m
    rw [←k] at hv
    refine ⟨xs++b::v,by simpa using hv,?_⟩
    rw [e,←g] at p ⊢
    exact p.trans (Fin.ext ((traceLast xs b z _ _).trans (traceLast xs b v _ _).symm))
  have l := congrArg List.length k
  simp only [List.length_append,List.length_singleton,addressLen,g,Nat.succ.injEq] at l
  rw [l] at e
  rw [e] at p
  have i := (traceIff f xs b z (t+1) (Sibling w t) (g.trans l) (by omega)).mpr ⟨r,k.symm⟩
  exact False.elim (free (interior lo f e (p.trans i)))
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

omit [Fintype J] in
theorem moveHit (lo : 36 ≤ t) (hi : t<44) {u : ↥(entire w)}
    (free : u ∉ sitesOf w lo)
    {X Y : Leaves} (hx : X ∈ all (45-t)) (hy : Y ∈ all (45-t)) (eq : wire X = wire Y)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (a : Pattern u.val) (j : J)
    (h : ∃ ys ∈ paths X,Probe.later t ys ∈ recorded w ranks S (some ⟨u,a⟩,j)) :
    ∃ ys ∈ paths Y,Probe.later t ys ∈ recorded w ranks S (some ⟨u,a⟩,j) := by
  obtain ⟨b,k,e⟩ := reportExist u a
  have p (ys : List Bool) (g : ys ∈ words (45-t)) :
      Probe.later t ys ∈ recorded w ranks S (some ⟨u,a⟩,j) ↔
      (36+u.val.1.val ≤ t ∧ Direct (unitTape (completePath b a.1)) w
        (fun _ => ranks.helper j) ranks.goal t) ∨
      (t < 36+u.val.1.val ∧ u.val.2 = trace ys (t+1) (Sibling w t) (36+u.val.1.val)) := by
    rw [←e,exactRecord k (keep ys g)]
    exact beforeOrAfter e lo hi ((memWords _ _).mp g)
  obtain ⟨ys,g,q⟩ := h
  rcases (p ys (selected hx g)).mp q with z|⟨l,z⟩
  · have r := (live X).mpr ⟨ys,g⟩
    rw [eq] at r
    obtain ⟨zs,jz⟩ := (live Y).mp r
    exact ⟨zs,jz,(p zs (selected hy jz)).mpr (Or.inl z)⟩
  obtain ⟨zs,jz,m⟩ := moveTrace lo hi free eq g ((memWords _ _).mp (selected hx g)) l z
  exact ⟨zs,jz,(p zs (selected hy jz)).mpr (Or.inr ⟨l,m⟩)⟩
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

omit [Fintype J] in
theorem centerDirect {a : Path} {c : PhysicalRanks.Column} {j : J} {ys : List Bool}
    (e : a.site 36=w.site 36)
    (h : serves w ranks a c j (.later t ys)) :
    Direct (unitTape a) w (fun _ => ranks.helper j) ranks.goal t := by
  obtain ⟨lo,hi,len,q⟩ := h
  rcases q with q|q
  · exact q
  by_cases p : a.site (t+1)=Sibling w t
  · exact Or.inl ⟨(),p⟩
  have k := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at k
  obtain ⟨i,l,u,f,_⟩ := branchTrigger ys (by omega) (branchStep lo k) p q
  have z : frontier w (i-36) (a.site (36+(i-36))) := by
    rw [Nat.add_sub_of_le (by omega : 36 ≤ i)]
    exact f
  exact False.elim (noCenter z (by omega) e)

omit [Fintype J] in
theorem moveCenter (lo : 36 ≤ t) (hi : t<44)
    {X Y : Leaves} (hy : Y ∈ all (45-t)) (eq : wire X = wire Y)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (b : Center.Word) (c : PhysicalRanks.Column) (j : J)
    (h : ∃ ys ∈ paths X,Probe.later t ys ∈ Center.bright ranks S w b c j) :
    ∃ ys ∈ paths Y,Probe.later t ys ∈ Center.bright ranks S w b c j := by
  obtain ⟨ys,z,q⟩ := h
  have k := (live X).mpr ⟨ys,z⟩
  rw [eq] at k
  obtain ⟨zs,g⟩ := (live Y).mp k
  obtain ⟨_,a,e,u,f⟩ := mem_filter.mp q
  have p : (completePath a c).site 36=w.site 36 := by
    rw [unchangedSite _ _ (by decide : 36 ≤ 44),e]
  exact ⟨zs,g,mem_filter.mpr ⟨keep zs (selected hy g),a,e,u,lo,hi,
    (memWords _ _).mp (selected hy g),Or.inl (centerDirect ranks p f)⟩⟩
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

theorem switchProbe (R A : Finset Probe) (X Y : Leaves)
    (eq : (∃ ys ∈ paths X,Probe.later t ys ∈ A) ↔ (∃ ys ∈ paths Y,Probe.later t ys ∈ A)) :
    (∀ q ∈ R ∪ family t (paths X),q ∉ A) ↔ (∀ q ∈ R ∪ family t (paths Y),q ∉ A) := by
  simp only [family,forall_mem_union,forall_mem_image]
  refine and_congr_right fun _ => ?_
  simpa only [not_exists,not_and] using not_congr eq

variable (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    {X Y : Leaves} (hx : X ∈ all (45-t)) (hy : Y ∈ all (45-t)) (eq : wire X = wire Y)
    (R : Finset Probe)

include lo hi keep hx hy eq in
theorem switchOuter {u : ↥(entire w)} (free : u ∉ sitesOf w lo) :
    Center.occupancy v S w ranks (R ∪ family t (paths X)) u =
    Center.occupancy v S w ranks (R ∪ family t (paths Y)) u := by
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  have h := switchProbe R (recorded w ranks S (some ⟨u,a⟩,j)) X Y (t:=t)
    ⟨moveHit ranks lo hi free hx hy eq keep a j,moveHit ranks lo hi free hy hx eq.symm keep a j⟩
  simp only [h]

include lo hi keep hx hy eq in
omit [Fintype J] in
theorem switchCenter {N : Type} (c : N → PhysicalRanks.Column) (j : N → J) (i : N) :
    Center.silentWords ranks S c j w (R ∪ family t (paths X)) i =
    Center.silentWords ranks S c j w (R ∪ family t (paths Y)) i := by
  ext b
  simp only [Center.silentWords,mem_filter]
  exact and_congr_right fun _ => switchProbe R _ X Y
    ⟨moveCenter ranks lo hi hy eq keep b (c i) (j i),
     moveCenter ranks lo hi hx eq.symm keep b (c i) (j i)⟩
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

def remaining (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe) (w : Path)
    (lo : 36 ≤ t) (R : Finset Probe) :=
  12 - ∑ u ∈ univ \ sitesOf w lo,Center.occupancy v S w ranks R u

def survive (ranks : Ranks J) (S : Finset Probe) (w : Path) (c : N → PhysicalRanks.Column)
    (j : N → J) (R : Finset Probe) :=
  ∏ i,((Center.silentWords ranks S c j w R i).card:ℚ)

def chooseTree (n : ℕ) (p : Wire) :=
  if h : ∃ y ∈ all n,wire y=p then h.choose else Leaves.leaf false

theorem chosen {x : Leaves} {n : ℕ} (h : x ∈ all n) :
    chooseTree n (wire x) ∈ all n ∧ wire (chooseTree n (wire x)) = wire x := by
  have g : ∃ y ∈ all n,wire y=wire x := ⟨_,h,rfl⟩
  rw [chooseTree,dif_pos g]
  exact g.choose_spec

include lo hi keep in
theorem hold {x : Leaves} (h : x ∈ all (45-t)) :
    let y := chooseTree (45-t) (wire x)
    remaining v ranks S w lo (R ∪ family t (paths y)) =
      remaining v ranks S w lo (R ∪ family t (paths x)) ∧
    survive ranks S w c j (R ∪ family t (paths y)) =
      survive ranks S w c j (R ∪ family t (paths x)) := by
  obtain ⟨hy,e⟩ := chosen h
  constructor
  · unfold remaining
    refine congrArg (fun z : ℚ => 12-z) ?_
    exact sum_congr rfl fun u hu =>
      switchOuter (w:=w) (u:=u) v ranks lo hi keep hy h e R (mem_sdiff.mp hu).2
  unfold survive
  exact prod_congr rfl fun i _ => congrArg (fun z : Finset Center.Word => (z.card : ℚ))
    (switchCenter (w:=w) ranks lo hi keep hy h e R c j i)
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

include hi keep in
theorem contraction (tot : ∑ i,v i=1) (w : Path) (r : ℕ)
    (other : ∀ ys,Probe.later t ys ∉ R) :
    (∑ U ∈ (words (45-t)).powerset,(-1:ℚ)^U.card *
      (Center.margin j0 v S w ranks (R ∪ family t U)^r *
       survive ranks S w c j (R ∪ family t U))) =
    answers (45-t) r
      (fun p => remaining v ranks S w lo
        (R ∪ family t (paths (chooseTree (45-t) p))))
      (fun p => survive ranks S w c j
        (R ∪ family t (paths (chooseTree (45-t) p)))) := by
  refine priceInterior v ranks tot w lo hi keep r _ _
    (fun U => Center.margin j0 v S w ranks (R ∪ family t U)^r *
       survive ranks S w c j (R ∪ family t U)) ?_
  intro x hx
  have k := hold (w:=w) v ranks c j lo hi keep R hx
  rw [k.1,k.2]
  refine congrArg (fun z : ℚ => z^r * survive ranks S w c j (R ∪ family t (paths x))) ?_
  rw [Center.marginEq j0 v S tot,remaining]
  let L := family t (paths x)
  have h : (∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (R ∪ L) u) =
      ∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks L u := by
    apply sum_congr rfl
    exact fun u hu => isolate v ranks w lo hi _ _ (by intro ys;simp [other]) u hu
  rw [←sum_sdiff (subset_univ (sitesOf w lo)),h,sub_add_eq_sub_sub]
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

include lo hi keep in
theorem marginShift (tot : ∑ i,v i=1) (w : Path)
    (other : ∀ ys,Probe.later t ys ∉ R)
    {x : Leaves} (hx : x ∈ all (45-t)) :
    Center.margin j0 v S w ranks (R ∪ family t (paths x)) =
    remaining v ranks S w lo (R ∪ family t (paths x)) - blocked x := by
  rw [Center.marginEq j0 v S tot,remaining]
  let L := family t (paths x)
  have h : (∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (R ∪ L) u) =
      ∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks L u := by
    apply sum_congr rfl
    exact fun u hu => isolate v ranks w lo hi _ _ (by intro ys;simp [other]) u hu
  rw [←sum_sdiff (subset_univ (sitesOf w lo)),h,sub_add_eq_sub_sub,
    used v ranks tot w lo hi hx (fun y h => keep y (selected hx h))]

def charge (j0 : J) (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe)
    (w : Path) (c : N → PhysicalRanks.Column) (j : N → J)
    (r : ℕ) (R : Finset Probe) (b : ℚ) :=
  (Center.margin j0 v S w ranks R+b)^r * survive ranks S w c j R

include lo hi keep in
theorem shift (tot : ∑ i,v i=1) (w : Path) (r : ℕ)
    (other : ∀ ys,Probe.later t ys ∉ R) (b : ℚ)
    {x : Leaves} (hx : x ∈ all (45-t)) :
    let y := chooseTree (45-t) (wire x)
    charge j0 v ranks S w c j r (R ∪ family t (paths y)) (b + blocked y) =
    charge j0 v ranks S w c j r (R ∪ family t (paths x)) (b + blocked x) := by
  have h := hold (w:=w) v ranks c j lo hi keep R hx
  have g := (chosen hx).1
  dsimp only [charge]
  rw [marginShift v ranks lo hi keep R j0 tot w other g,
    marginShift v ranks lo hi keep R j0 tot w other hx,h.1,h.2]
  ring
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
