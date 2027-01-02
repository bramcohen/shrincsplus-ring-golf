import Uniform2754OrdinaryHistoryProbeTreeSwitch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
section
section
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
end

section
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
end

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
end

section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

def roll (t r : ℕ) (K : Finset Probe → ℚ → ℚ) :=
  ∑ k ∈ range (r+1),run (45-t) k fun p =>
    let x := chooseTree (45-t) p
    ∑ i ∈ range (k+1),(-1:ℚ)^(k-i) * (k.choose i:ℚ) *
      K (family t (paths x)) (blocked x - (i:ℚ))

def weight (k i : ℕ) := (-1:ℚ)^(k-i) * (k.choose i:ℚ)

theorem delta (r m : ℕ) (a g : ℚ) :
    (∑ k ∈ range (r+1),(m.choose k:ℚ) *
      ∑ i ∈ range (k+1),weight k i * ((a+(m-(i:ℚ)))^r * g)) = a^r * g := by
  have h := truncated (a+m) m r
  rw [add_sub_cancel_right] at h
  rw [h,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [basisValue,mul_assoc,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [weight,←add_sub_assoc,mul_assoc]

theorem rollEq (t r : ℕ) (K : Finset Probe → ℚ → ℚ)
    (f : SetOfPaths → ℚ) (h : ∀ x ∈ all (45-t),∀ k i : ℕ,i ≤ k → k ≤ r →
      let y := chooseTree (45-t) (wire x)
      K (family t (paths y)) (blocked y-(i:ℚ)) = K (family t (paths x)) (blocked x-(i:ℚ)))
    (row : ∀ x ∈ all (45-t),∑ k ∈ range (r+1),((blocked x).choose k:ℚ) *
        ∑ i ∈ range (k+1),weight k i * K (family t (paths x)) (blocked x-(i:ℚ)) = f (paths x)) :
    roll t r K = ∑ U ∈ (words (45-t)).powerset,(-1:ℚ)^U.card * f U := by
  rw [roll,runEq,signed]
  simp only [aggregate,unit,single]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [←row x hx,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mul_assoc]
  refine congrArg (fun z : ℚ => (-1:ℚ)^count x * (((blocked x).choose k:ℚ) * z)) ?_
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z => weight k i * z)
    (h x hx k i (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hk)))
end

section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

include lo hi keep in
theorem replaceOne (tot : ∑ i,v i=1) (w : Path) (r : ℕ)
    (other : ∀ ys,Probe.later t ys ∉ R) (b : ℚ) :
    roll t r (fun U d => charge j0 v ranks S w c j r (R ∪ U) (b+d)) =
      ∑ U ∈ (words (45-t)).powerset,(-1:ℚ)^U.card *
        charge j0 v ranks S w c j r (R ∪ family t U) b := by
  refine rollEq t r _ (fun U => charge j0 v ranks S w c j r (R ∪ family t U) b) ?_ ?_
  · intro x hx k i _ _
    have e (m : ℕ) : b+((m:ℚ)-i) = b-i+m := by ring
    simp only [e]
    exact shift v ranks c j lo hi keep R j0 tot w r other (b-i) hx
  intro x _
  simp only [charge,←add_assoc (Center.margin j0 v S w ranks (R ∪ family t (paths x))) b]
  exact delta _ _ _ _

theorem rollSum {Z : Type} (A : Finset Z) (m : Z → ℚ) (t r : ℕ)
    (K : Z → Finset Probe → ℚ → ℚ) :
    roll t r (fun U d => ∑ z ∈ A,m z * K z U d) =
      ∑ z ∈ A,m z * roll t r (K z) := by
  unfold roll
  rw [runEq]
  simp only [aggregate,unit,single,mul_sum]
  rw [sum_comm (s:=A)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm (s:=A)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s:=A)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  ring
end

section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

theorem parts {B : Type} [DecidableEq B] (U V : Finset B) (h : Disjoint U V)
    (f : Finset B → ℚ) :
    (∑ X ∈ (U ∪ V).powerset,(-1:ℚ)^X.card*f X) =
      ∑ Y ∈ U.powerset,(-1:ℚ)^Y.card *
        ∑ Z ∈ V.powerset,(-1:ℚ)^Z.card*f (Y ∪ Z) := by
  let g : Finset B × Finset B → Finset B := fun p => p.1 ∪ p.2
  let P := U.powerset ×ˢ V.powerset
  have k (p : Finset B × Finset B) (hp : p ∈ P) :
      (g p ∩ U,g p ∩ V)=p := by
    obtain ⟨i,j⟩ := mem_product.mp hp
    have a := mem_powerset.mp i
    have b := mem_powerset.mp j
    rw [disjoint_left] at h
    simp only [subset_iff] at a b
    apply Prod.ext <;> ext x <;> simp only [g,mem_inter,mem_union] <;> grind
  have inj : Set.InjOn g P := by
    intro p hp q hq z
    rw [←k p hp,←k q hq,z]
  have full : P.image g = (U ∪ V).powerset := by
    ext X
    rw [mem_image,mem_powerset]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact union_subset_union (mem_powerset.mp (mem_product.mp hp).1)
        (mem_powerset.mp (mem_product.mp hp).2)
    intro e
    refine ⟨(X ∩ U,X ∩ V),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    ext x
    simp only [g,mem_inter,mem_union]
    simp only [subset_iff,mem_union] at e
    grind
  rw [←full,sum_image inj]
  unfold P
  rw [sum_product]
  apply sum_congr rfl
  intro Y hY
  rw [mul_sum]
  apply sum_congr rfl
  intro Z hZ
  have j := h.mono (mem_powerset.mp hY) (mem_powerset.mp hZ)
  simp only [g,card_union_of_disjoint j,pow_add,mul_assoc]

theorem familySum (t : ℕ) (n : ℕ) (f : Finset Probe → ℚ) :
    (∑ U ∈ (family t (words n)).powerset,(-1:ℚ)^U.card*f U) =
    ∑ X ∈ (words n).powerset,(-1:ℚ)^X.card*f (family t X) := by
  have e : Function.Injective (Probe.later t) := fun _ _ h => (Probe.later.inj h).2
  rw [family,powerset_image,sum_image (image_injOn_powerset_of_injOn e.injOn)]
  simp only [family,card_image_of_injective _ e]
end

section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

def slot (t : ℕ) := family t (words (45-t))
def group : List ℕ → Finset Probe
  | [] => ∅
  | t::L => group L ∪ slot t

theorem groupMember (L : List ℕ) (ys : List Bool) :
    Probe.later t ys ∈ group L ↔ t ∈ L ∧ ys.length=45-t := by
  induction L with
  | nil => simp [group]
  | cons s L ih =>
    rw [group,mem_union,ih]
    simp [slot,family,memWords]
    grind

theorem outer (L : List ℕ) (h : t ∉ L) :
    Disjoint (group L) (slot t) := by
  rw [disjoint_left]
  intro q a b
  obtain ⟨ys,_,rfl⟩ := mem_image.mp b
  exact h ((groupMember L ys).mp a).1

theorem rollCongr (t r : ℕ) (K G : Finset Probe → ℚ → ℚ)
    (h : ∀ U ⊆ slot t,∀ d,K U d=G U d) :
    roll t r K=roll t r G := by
  unfold roll
  rw [runEq]
  simp only [aggregate,unit,single]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro x hx
  have z := selected (chosen hx).1
  have sub : family t (paths (chooseTree (45-t) (wire x))) ⊆ slot t := image_mono (Probe.later t) z
  simp_rw [h _ sub]

def reduce (r : ℕ) (K : Finset Probe → ℚ → ℚ) : List ℕ → Finset Probe → ℚ → ℚ
  | [],U,b => K U b
  | t::L,U,b => roll t r fun V d => reduce r K L (U ∪ V) (b+d)
end

section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

theorem reduceAll (tot : ∑ i,v i=1) (w : Path) (r : ℕ) (L : List ℕ)
    (nodup : L.Nodup)
    (ok : ∀ u ∈ L,36 ≤ u ∧ u < 44 ∧ slot u ⊆ S)
    (other : ∀ u ∈ L,∀ ys,Probe.later u ys ∉ R) (b : ℚ) :
    reduce r (charge j0 v ranks S w c j r) L R b =
    ∑ U ∈ (group L).powerset,(-1:ℚ)^U.card *
      charge j0 v ranks S w c j r (R ∪ U) b := by
  induction L generalizing R b with
  | nil => simp [reduce,group]
  | cons t L ih =>
    obtain ⟨ht,n⟩ := List.nodup_cons.mp nodup
    obtain ⟨l,g,p⟩ := ok t (List.mem_cons_self ..)
    have k : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S :=
      fun _ h => p (mem_image_of_mem _ h)
    let K := charge j0 v ranks S w c j r
    let A := fun (U V : Finset Probe) (d : ℚ) => K (R ∪ U ∪ V) (b+d)
    rw [reduce,group,parts _ _ (outer L ht)]
    refine Eq.trans (rollCongr t r _
      (fun V d => ∑ U ∈ (group L).powerset,(-1:ℚ)^U.card*A U V d) ?_) ?_
    · intro V hV d
      have o : ∀ u ∈ L,∀ ys,Probe.later u ys ∉ R ∪ V := by
        intro u hu ys h
        rcases mem_union.mp h with e|e
        · exact other u (List.mem_cons_of_mem _ hu) ys e
        obtain ⟨_,_,q⟩ := mem_image.mp (hV e)
        exact ht ((Probe.later.inj q).1.symm ▸ hu)
      rw [ih _ n (fun u hu => ok u (List.mem_cons_of_mem _ hu)) o]
      apply sum_congr rfl
      intro U _
      simp only [A,K,union_right_comm R V U]
    rw [rollSum (K:=A)]
    apply sum_congr rfl
    intro U hU
    have o : ∀ ys,Probe.later t ys ∉ R ∪ U := by
      intro ys h
      rcases mem_union.mp h with e|e
      · exact other t (List.mem_cons_self ..) ys e
      exact ht ((groupMember L ys).mp (mem_powerset.mp hU e)).1
    have f := replaceOne v ranks c j l g k (R ∪ U) j0 tot w r o b
    unfold slot
    rw [familySum]
    simp only [A,K,union_assoc] at f ⊢
    rw [f]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

def guardSet := (univ : Finset (Fin 4)).image Probe.last
def slots := List.range' 36 8
def full := guardSet ∪ group slots

theorem inSlots (n : ℕ) : n ∈ slots ↔ 36 ≤ n ∧ n < 44 := by
  simp [slots,List.mem_range']
  constructor
  · rintro ⟨i,h,rfl⟩;omega
  intro h
  exact ⟨n-36,by omega,by omega⟩

theorem groupLast (i : Fin 4) (L : List ℕ) : Probe.last i ∉ group L := by
  induction L with
  | nil => simp [group]
  | cons t L ih => simp [group,slot,family,ih]

theorem fullNeed (q : Probe) : q ∈ full ↔ required q := by
  rw [full,mem_union]
  cases q with
  | early t b =>
    have k (L : List ℕ) : Probe.early t b ∉ group L := by
      induction L with
      | nil => simp [group]
      | cons u L ih => simp [group,slot,family,ih]
    simp [guardSet,required,k]
  | cover z =>
    have k (L : List ℕ) : Probe.cover z ∉ group L := by
      induction L with
      | nil => simp [group]
      | cons u L ih => simp [group,slot,family,ih]
    simp [guardSet,required,k]
  | last i => simp [guardSet,required]
  | later t ys => simp [groupMember,inSlots,required,guardSet,and_assoc]

theorem noOverlap : Disjoint guardSet (group slots) := by
  rw [disjoint_left]
  intro q h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact groupLast i _

theorem fullSlots : ∀ u ∈ slots,36 ≤ u ∧ u<44 ∧ slot u ⊆ full := by
  intro u h
  obtain ⟨a,b⟩ := (inSlots _).mp h
  refine ⟨a,b,?_⟩
  intro q hq
  obtain ⟨ys,g,rfl⟩ := mem_image.mp hq
  exact (fullNeed _).mpr ⟨a,b,(memWords _ _).mp g⟩
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
