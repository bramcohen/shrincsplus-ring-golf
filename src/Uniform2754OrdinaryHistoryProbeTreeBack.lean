import Uniform2754OrdinaryHistoryProbeTreeBasis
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
section
section
section
namespace Seam.Tree

def answers (n r : ℕ) (a g : Wire → ℚ) :=
  ∑ k ∈ range (r+1),run n k (fun w => changeBasis (a w) r k * g w)

theorem priced (n r : ℕ) (a g : Wire → ℚ) (f : SetOfPaths → ℚ)
    (cost : ∀ x ∈ all n,f (paths x) = (a (wire x) - (banned x).card)^r * g (wire x)) :
    (∑ U ∈ (words n).powerset,(-1:ℚ)^U.card * f U) = answers n r a g := by
  rw [signed,answers,runEq]
  simp only [aggregate,unit,single]
  rw [sum_comm (s:=range (r+1))]
  apply sum_congr rfl
  intro x hx
  rw [cost x hx,banCount,truncated,sum_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  ring
end Seam.Tree
end

namespace Seam.Tree

def ordinal : List Bool → ℕ
  | [] => 0
  | b::xs => b.toNat * 2^xs.length + ordinal xs

theorem small (xs : List Bool) : ordinal xs < 2^xs.length := by
  induction xs with
  | nil => simp [ordinal]
  | cons b xs ih =>
    cases b <;> simp only [ordinal,List.length_cons,pow_succ,Bool.toNat_true,
      Bool.toNat_false,one_mul,zero_mul] <;> omega

theorem sameOrdinal (x y : List Bool) (l : x.length=y.length) (h : ordinal x=ordinal y) :
    x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons b xs ih =>
    cases y with
    | nil => simp at l
    | cons c ys =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at l
      have i := small xs
      have j := small ys
      rw [l] at i
      rw [ordinal,ordinal,l] at h
      have k : b=c := by
        cases b <;> cases c <;> simp at h ⊢ <;> omega
      subst c
      rw [ih ys l (Nat.add_left_cancel h)]

theorem appendLast (xs : List Bool) (b : Bool) :
    ordinal (xs++[b]) = 2*ordinal xs + b.toNat := by
  induction xs with
  | nil => simp [ordinal]
  | cons c xs ih =>
    simp only [List.cons_append,ordinal,List.length_append,List.length_singleton,pow_succ,ih]
    ring

theorem traceLast (xs : List Bool) (b : Bool) (ys : List Bool) (t : ℕ) (x : Site) :
    (trace (xs++b::ys) t x (t+xs.length)).val =
      (x.val * 2^xs.length + ordinal xs + 1024 + b.toNat)%2049 := by
  induction xs generalizing x t with
  | nil => simp [trace,ordinal,incoming]
  | cons c xs ih =>
    have g : t + (c::xs).length = t+1+xs.length := by simp;omega
    rw [g,List.cons_append,trace,if_neg (by omega),ih]
    simp only [step,List.length_cons,ordinal,pow_succ]
    rw [show x.val*(2^xs.length*2)+(c.toNat*2^xs.length+ordinal xs) =
      (2*x.val+c.toNat)*2^xs.length+ordinal xs by ring]
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
end Seam.Tree
end

namespace Seam.Tree
def layer : Boundary → ℕ
  | .joint d => d+1
  | .inside _ e => layer e+1
def index : Boundary → ℕ
  | .joint d => 2^d
  | .inside b e => b.toNat * 2^layer e + index e

theorem indexBound (e : Boundary) : 0 < index e ∧ index e < 2^layer e := by
  induction e with
  | joint d =>
    have a : 0 < (2:ℕ)^d := by positivity
    rw [index,layer,pow_succ]
    omega
  | inside b e ih =>
    cases b <;> simp only [index,layer,pow_succ,Bool.toNat_false,Bool.toNat_true,one_mul,
      zero_mul] <;> omega

theorem addressLen (e : Boundary) (b : Bool) :
    (address e b).length=layer e+1 := by
  induction e with
  | joint d => simp [address,layer]
  | inside c e ih => simp [address,layer,ih]

theorem ones (d : ℕ) : ordinal (List.replicate d true)+1=2^d := by
  induction d with
  | zero => simp [ordinal]
  | succ d ih =>
    rw [List.replicate_succ,ordinal,List.length_replicate,pow_succ]
    simp
    omega

theorem zeros (d : ℕ) : ordinal (List.replicate d false)=0 := by
  induction d with
  | zero => simp [ordinal]
  | succ d ih => simp [List.replicate_succ,ordinal,ih]

theorem addressNum (e : Boundary) (b : Bool) :
    ordinal (address e b)+(!b).toNat=2*index e := by
  induction e with
  | joint d =>
    cases b <;> simp [address,index,ordinal,ones,zeros,pow_succ] <;> ring
  | inside c e ih =>
    rw [address,index,ordinal,addressLen,pow_succ,add_assoc,ih]
    ring
end Seam.Tree
end

namespace Seam.Tree

def parentAt (e : Boundary) (x : Site) : Site :=
  ⟨(x.val * 2^layer e + index e + 1024)%2049,by omega⟩

theorem atIndex (e : Boundary) (xs : List Bool) (b : Bool) (l : xs.length=layer e) :
    ordinal xs+b.toNat=index e ↔ ∃ c : Bool,address e c=xs++[b] := by
  constructor
  · intro h
    refine ⟨!b,sameOrdinal _ _ ?_ ?_⟩
    · simp [addressLen,l]
    rw [appendLast]
    have a := addressNum e (!b)
    cases b <;> simp at h a ⊢ <;> omega
  rintro ⟨c,h⟩
  have a := addressNum e c
  rw [h,appendLast] at a
  cases c <;> cases b <;> simp at a ⊢ <;> omega

theorem traceIff (e : Boundary) (xs : List Bool) (b : Bool) (ys : List Bool)
    (t : ℕ) (x : Site) (l : xs.length=layer e) (k : layer e ≤ 9) :
    trace (xs++b::ys) t x (t+layer e) = parentAt e x ↔
      ∃ c : Bool,address e c=xs++[b] := by
  rw [←atIndex e xs b l,Fin.ext_iff,←l,traceLast,l]
  have i := indexBound e
  have j := small xs
  rw [l] at j
  have s : 2^layer e ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) k
  have v : b.toNat ≤ 1 := by cases b <;> decide
  simp only [parentAt]
  omega
end Seam.Tree
end

namespace Seam.Tree
theorem cutList (ys : List Bool) (n : ℕ) (h : n < ys.length) :
    ∃ xs b zs,ys=xs++b::zs ∧ xs.length=n := by
  induction n generalizing ys with
  | zero =>
    cases ys with
    | nil => simp at h
    | cons b zs => exact ⟨[],b,zs,rfl,rfl⟩
  | succ n ih =>
    cases ys with
    | nil => simp at h
    | cons c ys =>
      obtain ⟨xs,b,zs,e,l⟩ := ih ys (by simpa using h)
      exact ⟨c::xs,b,zs,by simp [e],by simp [l]⟩

theorem traceAddress (e : Boundary) (ys : List Bool) (t : ℕ) (x : Site)
    (k : layer e ≤ 9) (l : layer e < ys.length) :
    trace ys t x (t+layer e) = parentAt e x ↔ ∃ b zs,ys=address e b ++ zs := by
  obtain ⟨xs,b,zs,rfl,g⟩ := cutList ys _ l
  rw [traceIff e xs b zs t x g k]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,zs,by simp [h]⟩
  rintro ⟨c,us,h⟩
  have u : xs++[b]++zs = address e c ++ us := by simpa using h
  have p := congrArg (List.take (layer e+1)) u
  have f : (xs++[b]).length=layer e+1 := by simp [g]
  have a : List.take (xs++[b]).length (xs++[b]++zs) = xs++[b] := List.take_left
  have z : List.take (address e c).length (address e c ++ us) = address e c := List.take_left
  rw [f] at a
  rw [addressLen] at z
  exact ⟨c,z.symm.trans (p.symm.trans a)⟩

theorem banIff {n : ℕ} {s : Leaves} (h : s ∈ all n) (e : Boundary)
    (t : ℕ) (x : Site) (lo : layer e < n) (hi : layer e ≤ 9) :
    e ∈ banned s ↔ ∃ ys ∈ paths s,trace ys t x (t+layer e)=parentAt e x := by
  rw [touches]
  constructor
  · rintro ⟨c,z,hz⟩
    exact ⟨_,hz,(traceAddress _ _ _ _ hi (by rw [List.length_append,addressLen];omega)).mpr ⟨c,z,rfl⟩⟩
  rintro ⟨ys,hy,e⟩
  have m := (memWords _ _).mp (selected h hy)
  obtain ⟨c,z,rfl⟩ := (traceAddress _ _ _ _ hi (by omega)).mp e
  exact ⟨c,z,hy⟩
end Seam.Tree
end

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

end Seam
end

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

namespace Seam.Tree

def internal : ℕ → Finset Boundary
  | 0 => ∅
  | n+1 => merged n (internal n) (internal n)

theorem inside (e : Boundary) (n : ℕ) : e ∈ internal n ↔ layer e < n := by
  induction n generalizing e with
  | zero => simp [internal]
  | succ n ih =>
    rw [internal]
    cases e with
    | joint d => simp [merged,layer]
    | inside b e => cases b <;> simp [merged,layer,ih]

theorem limited {x : Leaves} {n : ℕ} (h : x ∈ all n) : banned x ⊆ internal n := by
  intro e he
  obtain ⟨c,z,hz⟩ := (touches _ _).mp he
  have g := (memWords _ _).mp (selected h hz)
  rw [List.length_append,addressLen] at g
  rw [inside]
  omega

theorem layerCount (n : ℕ) : (internal n).card + (n+1) = 2^n := by
  induction n with
  | zero => simp [internal]
  | succ n ih =>
    rw [internal,mergedCard,pow_succ]
    omega

theorem distinctIndex (e f : Boundary) (g : layer e=layer f) (h : index e=index f) :
    e=f := by
  induction e generalizing f with
  | joint d =>
    cases f with
    | joint i => simp [layer] at g;rw [g]
    | inside b f =>
      have s := indexBound f
      simp only [layer,Nat.succ.injEq] at g
      cases b <;> simp [index,g] at h <;> omega
  | inside a e ih =>
    have r := indexBound e
    cases f with
    | joint i =>
      simp only [layer,Nat.succ.injEq] at g
      cases a <;> simp [index,←g] at h <;> omega
    | inside b f =>
      have s := indexBound f
      simp only [layer,Nat.succ.injEq] at g
      rw [g] at r
      rw [index,index,g] at h
      have k : a=b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      subst b
      rw [ih f g (Nat.add_left_cancel h)]
end Seam.Tree
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

def position (w : Path) (lo : 36≤t) (e : ↥(internal (45-t))) : ↥(entire w) :=
  have h := (inside _ _).mp e.property
  ⟨(⟨t+1+layer e.val-36,by omega⟩,parentAt e.val (Sibling w t)),
    mem_filter.mpr ⟨mem_univ _,parentFront w e.val lo h⟩⟩

theorem distinctParent (x : Site) (e f : Boundary) (g : layer e=layer f) (k : layer f≤9)
    (u : parentAt e x=parentAt f x) : e=f := by
  apply distinctIndex e f g
  have i := indexBound e
  have j := indexBound f
  have h : 2^layer f ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) k
  rw [g] at i
  have s := congrArg Fin.val u
  simp only [parentAt,g] at s
  omega

theorem positionInj (w : Path) (lo : 36≤t) : Function.Injective (position w lo) := by
  intro e f h
  have u := congrArg (fun x : ↥(entire w) => x.val.1.val) h
  have v := congrArg (fun x : ↥(entire w) => x.val.2) h
  have k := (inside _ _).mp f.property
  simp only [position] at u v
  exact Subtype.ext (distinctParent _ _ _ (by omega) (by omega) v)

def sitesOf (w : Path) (lo : 36≤t) := univ.image (position w lo)

theorem positions (w : Path) (lo : 36≤t) :
    (sitesOf w lo).card + (45-t+1) = 2^(45-t) := by
  rw [sitesOf,card_image_of_injective _ (positionInj _ _),card_univ,Fintype.card_coe,layerCount]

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

theorem used (tot : ∑ j,v j=1) (w : Path) (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (keep : ∀ ys ∈ paths s,Probe.later t ys ∈ S) :
    (∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (family t (paths s)) u) = blocked s := by
  rw [sitesOf,sum_image (positionInj w lo).injOn]
  have k : (∑ e : ↥(internal (45-t)),if e.val ∈ banned s then (1:ℚ) else 0) =
      (blocked s:ℚ) := by
    let B := (univ : Finset ↥(internal (45-t))).filter (fun e => e.val ∈ banned s)
    have eq : B.image Subtype.val = banned s := by
      ext e
      constructor
      · rintro he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hx).2
      intro he
      exact mem_image.mpr ⟨⟨e,limited h he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    have c := congrArg Finset.card eq
    rw [card_image_of_injective _ Subtype.val_injective,banCount] at c
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact congrArg Nat.cast c
  refine Eq.trans ?_ k
  apply sum_congr rfl
  intro e _
  exact seamUse v ranks tot lo hi h e.val (by simp only [position];omega) rfl keep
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

theorem priceInterior (tot : ∑ j,v j=1) (w : Path) (lo : 36≤t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (r : ℕ) (a g : Wire → ℚ)
    (F : SetOfPaths → ℚ)
    (remaining : ∀ x ∈ all (45-t),F (paths x) =
      (a (wire x) - ∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (family t (paths x)) u)^r
      * g (wire x)) :
    (∑ U ∈ (words (45-t)).powerset,(-1:ℚ)^U.card * F U) =
    answers (45-t) r a g := by
  apply priced
  intro x hx
  rw [remaining x hx,used v ranks tot w lo hi hx (fun y h => keep y (selected hx h)),banCount]

theorem firstBlock :
    (∑ t ∈ Ico 36 40,(2^(45-t) - (45-t+1) + (45-t):ℕ)) = 956 := by decide +kernel

theorem secondBlock :
    (∑ t ∈ Ico 40 44,(2^(45-t) - (45-t+1) + (45-t):ℕ)) = 56 := by decide +kernel

end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
def coneOf (x : Site) (n : ℕ) (y : Site) :=
  ∃ k : ℕ,k < 2^n ∧ y.val=(x.val*2^n+k)%2049

theorem here (x : Site) : coneOf x 0 x := by
  exact ⟨0,by decide,by simp [Nat.mod_eq_of_lt x.isLt]⟩

variable {x y : Site} {n : ℕ}

theorem stepDown (h : coneOf x n y) (b : Bool) :
    coneOf x (n+1) (step y b) := by
  obtain ⟨k,u,e⟩ := h
  have m : b.toNat ≤ 1 := by cases b <;> decide
  refine ⟨2*k+b.toNat,by rw [pow_succ];omega,?_⟩
  simp only [step,e,pow_succ]
  rw [show x.val*(2^n*2)+(2*k+b.toNat)=2*(x.val*2^n+k)+b.toNat by ring]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem stepUp {b : Bool} (h : coneOf (step x b) n y) :
    coneOf x (n+1) y := by
  obtain ⟨k,u,e⟩ := h
  refine ⟨b.toNat*2^n+k,by cases b <;> simp [pow_succ] <;> omega,?_⟩
  simp only [step] at e
  rw [e,pow_succ,show x.val*(2^n*2)+(b.toNat*2^n+k) =
      (2*x.val+b.toNat)*2^n+k by ring]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem separate {b : Bool} (k : n≤9) (h : coneOf (step x b) n y)
    (g : coneOf (step x (!b)) n y) : False := by
  have eq (r : Bool) (h : coneOf (step x r) n y) :
      ∃ j : ℕ,j < 2^n ∧ y.val=(2*x.val*2^n+r.toNat*2^n+j)%2049 := by
    obtain ⟨j,l,e⟩ := h
    refine ⟨j,l,?_⟩
    simp only [step] at e
    rw [e,←add_mul];simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  obtain ⟨j,l,e⟩ := eq b h
  obtain ⟨m,u,f⟩ := eq (!b) g
  have s : 2^n ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) k
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,
    Bool.toNat_false,one_mul,zero_mul] at e f <;> omega
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem back (h : coneOf (w.site t) (m-t) y) (st : s ≤ t) (tm : t ≤ m) :
    coneOf (w.site s) (m-s) y := by
  induction st with
  | refl => exact h
  | @step i hst ih =>
    rw [w.follows] at h
    have u := stepUp h
    rw [show m-(i+1)+1=m-i by omega] at u
    exact ih u (by omega)

def sideCone (w : Path) (t s : ℕ) (y : Site) := t ≤ s ∧ coneOf (Sibling w t) (s-t) y
theorem laterCone (e : sideCone w t m y) (h : s < t) :
    coneOf (w.site (s+1)) (m-s) y := by
  obtain ⟨lo,g⟩ := e
  have v : coneOf (w.site t) (m+1-t) y := by
    rw [show m+1-t=m-t+1 by omega]
    exact stepUp g
  have u := back (s:=s+1) v (by omega) (by omega)
  simpa using u

theorem notBoth (lo : 36 ≤ s) (hi : m ≤ 45) (e : sideCone w s m y)
    (g : coneOf (w.site (s+1)) (m-s) y) : False := by
  rw [w.follows] at g
  exact separate (by omega) g e.2

theorem oneSide (ls : 36 ≤ s) (lt : 36 ≤ t) (hi : m ≤ 45) (e : sideCone w s m y)
    (g : sideCone w t m y) : s=t := by
  rcases lt_trichotomy s t with p|p|p
  · exact False.elim (notBoth ls hi e (laterCone g p))
  · exact p
  exact False.elim (notBoth lt hi g (laterCone e p))
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
