import Uniform2754CompleteQuotientBins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

namespace Coins.Account.CarrierEncode

variable {n s : ℕ} {k : Fin 3}

namespace OwnerCode
open Density CarrierEvent

/-- Undo the normalization at time zero. -/
def raw (u : Site) (x : Seed) := siteAt ((u.val:ℤ)+x.1.val)

theorem rawOffset (u v : Site) (t : Tape) : raw u (AnyCut.normal u 0 0 v,t) = v := by
  apply Fin.ext
  simp only [raw,AnyCut.normal,siteAt,Geometry.size,Nat.sub_zero,pow_zero,one_mul]
  omega

theorem normalizeRaw (u : Site) (x : Seed) : AnyCut.normal u 0 0 (raw u x) = x.1 := by
  apply Fin.ext
  simp only [raw,AnyCut.normal,siteAt,Geometry.size,Nat.sub_zero,pow_zero,one_mul]
  omega

theorem motionNormal (u : Site) (x : Seed) (s : ℕ) :
    AnyCut.normal u 0 s ((through x.2 (raw u x)).site s) = (play x).site s := by
  induction s with
  | zero => exact normalizeRaw u x
  | succ s ih =>
    rw [Path.follows,Path.follows (play x),normalStep _ (Nat.zero_le _),ih]
    rfl

def serial (u : Site) (s : ℕ) (x : Seed) :=
  (raw u x).val * 2^s + Reentry.encode s (Reentry.read (play x) 0 s)

theorem serialPos (u : Site) (s : ℕ) (x : Seed) :
    ((through x.2 (raw u x)).site s).val = serial u s x % 2049 := by
  have e := position (through x.2 (raw u x)) 0 s
  rw [zero_add] at e
  exact e

theorem serialInj {x y : Seed} {u : Site} (hs : s ≤ 46)
    (a : serial u s x = serial u s y) (h : Density.key s x = Density.key s y) : x=y := by
  have same : raw u x = raw u y := by
    apply Fin.ext
    unfold serial at a
    rcases lt_trichotomy (raw u x).val (raw u y).val with b|b|b
    · have := flatten_lt b (Reentry.read (play x) 0 s); omega
    · exact b
    have := flatten_lt b (Reentry.read (play y) 0 s); omega
  have d : Reentry.read (play x) 0 s = Reentry.read (play y) 0 s := by
    unfold serial at a
    rw [same] at a
    exact faithful s (Nat.add_left_cancel a)
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [← normalizeRaw u x,← normalizeRaw u y,same]
  by_cases b : i.val < 46-s
  · exact congrFun (congrArg Prod.snd h) ⟨i.val,b⟩
  have e := congrFun d (⟨45-i.val,by omega⟩ : Fin s)
  simpa only [Reentry.read,zero_add,play,through,bitAt,show 45-(45-i.val) = i.val by omega] using e

/-- A fixed site and remaining tape allow at most one preimage per
full turn of the interval of physical owner and direction pairs. -/
theorem fiberCap {u : Site} {S : Finset Seed} (hs : s ≤ 46)
    (h : ∀ x ∈ S, (raw u x).val < Event.width k) (z : Density.Key s) :
    (Density.fiber S z).card ≤ (Event.width k * 2^s + 2048) / 2049 := by
  rw [← card_range ((Event.width k * 2^s + 2048) / 2049)]
  apply card_le_card_of_injOn (fun x => serial u s x / 2049)
  · intro x hx
    have a : serial u s x < Event.width k * 2^s :=
      flatten_lt (h x (mem_filter.mp hx).1) _
    apply mem_range.mpr
    dsimp only
    omega
  intro x hx y hy e
  dsimp only at e
  have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have site : (play x).site s = (play y).site s := congrArg Prod.fst hxy
  rw [← motionNormal u x,← motionNormal u y,normalEq] at site
  have r := congrArg Fin.val site
  rw [serialPos,serialPos] at r
  exact serialInj (u:=u) hs (by omega) hxy

def laneRate (k : Fin 3) (s : ℕ) : ℚ :=
  (((Event.width k * 2^s + 2048) / 2049 : ℕ) : ℚ) / 2^s

theorem freshBound {u : Site} {S : Finset Seed} (hs : s ≤ 46)
    (h : ∀ x ∈ S, (raw u x).val < Event.width k) :
    Density.bounded s S (laneRate k s) := by
  intro z
  rw [laneRate,div_mul_cancel₀ _ (by positivity)]
  exact Nat.cast_le.mpr (fiberCap hs h z)

#print axioms freshBound
def lanes (k : Fin 3) (u : Site) := univ.filter fun x : Seed => (raw u x).val < Event.width k

theorem lanesStable (k : Fin 3) (u : Site) : stable (lanes k u) := by
  intro x hx b
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

theorem lanesCard (k : Fin 3) (u : Site) :
    (lanes k u).card = Event.width k * Fintype.card Tape := by
  let embed := fun v : Fin (Event.width k) => (⟨v.val,
    lt_of_lt_of_le v.isLt ((Event.limits k).2.trans (by decide))⟩ : Site)
  let send := fun p : Fin (Event.width k) × Tape => (AnyCut.normal u 0 0 (embed p.1),p.2)
  have inj : Function.Injective send := by
    intro x y h
    have m : AnyCut.normal u 0 0 (embed x.1) = AnyCut.normal u 0 0 (embed y.1) :=
      congrArg Prod.fst h
    rw [normalEq] at m
    have v := congrArg Fin.val m
    have t := congrArg Prod.snd h
    exact Prod.ext (Fin.ext v) t
  have eq : lanes k u = univ.image send := by
    ext x
    constructor
    · intro h
      refine mem_image.mpr ⟨(⟨(raw u x).val,(mem_filter.mp h).2⟩,x.2),mem_univ _,?_⟩
      exact Prod.ext (normalizeRaw u x) rfl
    intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [show raw u (send p) = embed p.1 from rawOffset ..]
    exact p.1.isLt
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin]

theorem lanesBound (hs : s ≤ 46) (k : Fin 3) (u : Site) :
    Density.bounded s (lanes k u) (laneRate k s) :=
  freshBound (u:=u) hs (fun _ m => (mem_filter.mp m).2)

theorem laneMem (k : Fin 3) (u v : Owner) (t : Tape) :
    (offset k u v,t) ∈ lanes k (root k u) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [offset,rawOffset]
  exact Nat.mod_lt _ (Event.limits k).1

theorem physicalMem {v : OrbitLimits.Suffix.Role} {r x : Ticket}
    (h : firstContact k 0 r x v) :
    (start 0 (turnTape x) v,turnTape x) ∈ lanes k (root k r.1.1) := by
  rw [startEq h]
  exact laneMem ..

#print axioms physicalMem
#print axioms lanesCard
#print axioms lanesBound

end OwnerCode
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
