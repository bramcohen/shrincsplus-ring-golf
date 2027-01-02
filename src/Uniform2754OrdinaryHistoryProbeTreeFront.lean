import Uniform2754OrdinaryHistoryProbeTreeTrace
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
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {c : PhysicalRanks.Column} {r : Atom (entire w)}
    {J : Type} {j : J} {ranks : Ranks J}

theorem supplies (z : report (entire w) a c=some r) {t : ℕ} (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (e : Boundary)
    (time : 36+r.1.val.1.val=t+1+layer e)
    (site : r.1.val.2=parentAt e (Sibling w t)) :
    (∃ ys ∈ paths s,serves w ranks (completePath a c) c j (.later t ys)) ↔
    e ∈ banned s := by
  have l : layer e < 45-t := by omega
  rw [banIff h e (t+1) (Sibling w t) l (by omega)]
  apply exists_congr
  intro ys
  refine and_congr_right fun hy => ?_
  have u := (memWords _ _).mp (selected h hy)
  rw [beforeOrAfter z lo hi u,time,site]
  simp [show ¬ t+1+layer e ≤ t by omega,show t<t+1+layer e by omega,eq_comm]

#print axioms supplies
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

theorem previous (x : Site) (b : Bool) : ∃ y : Site,step y b=x := by
  have h : Function.Bijective (fun y => step y b) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => singleStep h,rfl⟩
  exact h.2 x

theorem routeExist (d : ℕ → Bool) (n : ℕ) (x : Site) :
    ∃ a : Path,a.dir=d ∧ a.site n=x := by
  induction n generalizing x with
  | zero =>
    let z := Nat.rec (motive:=fun _ => Site) x (fun i u => step u (d i))
    exact ⟨⟨z,d,fun _ => rfl⟩,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,f⟩ := previous x (d n)
    obtain ⟨a,e,g⟩ := ih y
    exact ⟨a,e,by rw [a.follows,e,g,f]⟩

theorem patternExist (s : Point) (z : Pattern s) :
    ∃ a : Path,selectedSite a z.1 s ∧ tailBits a s.1.val=z.2 := by
  rcases s with ⟨n,x⟩
  rcases z with ⟨c,b⟩
  let d : ℕ → Bool := fun t =>
    if h : t-(36+n.val)<8-n.val then b ⟨t-(36+n.val),h⟩ else false
  have h (a : Path) (e : a.dir=d) : tailBits a n.val=b := by
    funext i
    simp [tailBits,e,d,i.isLt]
  by_cases l : 36+n.val≤44
  · obtain ⟨a,g,k⟩ := routeExist d (36+n.val) x
    exact ⟨a,by simpa only [selectedSite,extendedSite,if_pos l] using k,h a g⟩
  obtain ⟨y,f⟩ := previous x c.1
  obtain ⟨a,g,k⟩ := routeExist d 44 y
  exact ⟨a,by simp only [selectedSite,extendedSite,if_neg l,k,f],h a g⟩

#print axioms patternExist
end Seam
end

section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

theorem reportExist {w : Path} (s : ↥(entire w)) (z : Pattern s.val) :
    ∃ a : Path,(completePath a z.1).site 36 ≠ w.site 36 ∧
      report (entire w) a z.1 = some ⟨s,z⟩ := by
  obtain ⟨a,hs,g⟩ := patternExist s.val z
  have sel : ∃ t : entire w,selectedSite a z.1 t.val := ⟨s,hs⟩
  have f : Seen w (completePath a z.1) sel.choose.val :=
    ⟨entireFront w _ sel.choose.property,(extSite a z.1 (by omega)).trans sel.choose_spec⟩
  have h : Seen w (completePath a z.1) s.val :=
    ⟨entireFront w _ s.property,(extSite a z.1 (by omega)).trans hs⟩
  have e : sel.choose=s := Subtype.ext (f.same h)
  have i : frontier w s.val.1.val ((completePath a z.1).site (36+s.val.1.val)) := by
    rw [h.2]
    exact h.1
  refine ⟨a,noCenter i (by omega),?_⟩
  rw [report,dif_pos sel,e,g]

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} {j : J} {ranks : Ranks J}
theorem touchedReport {t : ℕ} (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (e : Boundary)
    {u : ↥(entire w)} (time : 36+u.val.1.val=t+1+layer e)
    (site : u.val.2=parentAt e (Sibling w t)) (z : Pattern u.val)
    {S : Finset Probe} (keep : ∀ ys ∈ paths s,Probe.later t ys ∈ S) :
    (∃ ys ∈ paths s,Probe.later t ys ∈ recorded w ranks S (some ⟨u,z⟩,j)) ↔
    e ∈ banned s := by
  obtain ⟨a,k,f⟩ := reportExist u z
  rw [←supplies (ranks:=ranks) (j:=j) f lo hi h e time site]
  apply exists_congr
  intro ys
  refine and_congr_right fun hy => ?_
  rw [←f]
  exact exactRecord k (keep ys hy)
#print axioms touchedReport
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

def family (t : ℕ) (X : SetOfPaths) := X.image (Probe.later t)

theorem seamUse (tot : ∑ j,v j=1) (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (e : Boundary)
    {u : ↥(entire w)} (time : 36+u.val.1.val=t+1+layer e)
    (site : u.val.2=parentAt e (Sibling w t))
    (keep : ∀ ys ∈ paths s,Probe.later t ys ∈ S) :
    Center.occupancy v S w ranks (family t (paths s)) u =
      if e ∈ banned s then 1 else 0 := by
  have test (a : Pattern u.val) (j : J) :
      (∀ q ∈ family t (paths s),q ∉ recorded w ranks S (some ⟨u,a⟩,j)) ↔
      e ∉ banned s := by
    simp only [family,forall_mem_image]
    simpa using (not_congr (touchedReport (ranks:=ranks) (j:=j) lo hi h e time site a keep))
  simp only [Center.occupancy,test]
  by_cases z : e ∈ banned s
  · simp only [z,not_true_eq_false,if_false,if_true,←sum_div,tot,sum_const,
      card_univ,nsmul_eq_mul,Pattern]
    rw [Fintype.card_prod,PhysicalRanks.cardColumn]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow]
    rw [mul_comm (1020:ℚ),mul_one,div_self (by positivity)]
  simp [z]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

theorem traceFront (ys : List Bool) {t i : ℕ} {x : Site}
    (lo : 36≤t) (p : t ≤ i) (q : i < t+ys.length)
    (h : Geometry.reaches (w.site 36).val (t-36) x.val) :
    frontier w (i-36) (trace ys t x i) := by
  induction ys generalizing t x with
  | nil => simp at q;omega
  | cons b ys ih =>
    rw [List.length_cons] at q
    rw [trace]
    split
    · rename_i e
      subst i
      refine ⟨x,h,?_⟩
      cases b <;> simp [AliasSite,incoming,Geometry.same] <;> omega
    exact ih (by omega) (by omega) (by omega) (branchStep lo h)

theorem parentFront (w : Path) (e : Boundary) (lo : 36≤t) (hi : layer e < 45-t) :
    frontier w (t+1+layer e-36) (parentAt e (Sibling w t)) := by
  have z := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at z
  have u : Geometry.reaches (w.site 36).val (t+1-36) (Sibling w t).val := branchStep lo z
  have f := traceFront (address e true) (t:=t+1) (i:=t+1+layer e) (by omega) (by omega)
    (by rw [addressLen];omega) u
  rw [(traceAddress e (address e true) _ _ (by omega)
    (by rw [addressLen];omega)).mpr ⟨true,[],by simp⟩] at f
  exact f
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
