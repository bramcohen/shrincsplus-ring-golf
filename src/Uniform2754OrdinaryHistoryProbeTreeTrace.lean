import Uniform2754OrdinaryHistoryProbeCenterMargin
import Mathlib.Algebra.Group.ForwardDiff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.Tree
open Finset.Nat
abbrev Wire := Bool × ℕ × ℕ
def glue (x y : Wire) : Wire :=
  (x.1 || y.1,x.2.1 + x.1.toNat,y.2.2 + y.1.toNat)
def overlap (x y : Wire) : ℕ := max x.2.2 y.2.1
abbrev Action := ℕ → (Wire → ℚ) → ℚ

def single (w : Wire) (m : ℕ) (v : ℚ) : Action :=
  fun k f => v * (m.choose k : ℚ) * f w

def join (A B : Action) : Action :=
  fun k f => ∑ ij ∈ antidiagonal k,∑ ab ∈ antidiagonal ij.1,
    A ab.1 (fun x => B ab.2 (fun y => ((overlap x y).choose ij.2 : ℚ) * f (glue x y)))

theorem oneJoin (x y : Wire) (m n : ℕ) (u v : ℚ) :
    join (single x m u) (single y n v) =
      single (glue x y) (m+n+overlap x y) (u*v) := by
  funext k f
  simp only [join,single, Nat.add_choose_eq m n, Nat.add_choose_eq (m+n) (overlap x y),
    Nat.cast_sum,Nat.cast_mul,mul_sum,sum_mul]
  apply sum_congr rfl
  intro ij _
  apply sum_congr rfl
  intro ab _
  ring
#print axioms oneJoin
end Seam.Tree
end

namespace Seam.Tree
section
section
section
section
inductive Leaves where
  | leaf (s : Bool)
  | node (x y : Leaves)
  deriving DecidableEq

def wire : Leaves → Wire
  | .leaf s => (s,0,0)
  | .node x y => glue (wire x) (wire y)
def blocked : Leaves → ℕ
  | .leaf _ => 0
  | .node x y => blocked x + blocked y + overlap (wire x) (wire y)
def count : Leaves → ℕ
  | .leaf s => s.toNat
  | .node x y => count x + count y
def unit (x : Leaves) : Action :=
  single (wire x) (blocked x) ((-1:ℚ)^count x)
def aggregate (X : Finset Leaves) : Action := fun k f => ∑ x ∈ X,unit x k f
def pair (x : Leaves × Leaves) := Leaves.node x.1 x.2

theorem unitJoin (x y : Leaves) : unit (.node x y) = join (unit x) (unit y) := by
  rw [unit,unit,unit,oneJoin,wire,blocked,count,pow_add]

theorem aggregateJoin (X Y : Finset Leaves) :
    aggregate ((X ×ˢ Y).image pair) = join (aggregate X) (aggregate Y) := by
  funext k f
  rw [aggregate,sum_image,sum_product]
  · simp only [pair,unitJoin,join,aggregate]
    conv => lhs;arg 2;ext x;rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro ij _
    conv => lhs;arg 2;ext x;rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro ab _
    apply sum_congr rfl
    intro x _
    simp only [unit,single,mul_sum]
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
  simp [pair] at h
  exact Prod.ext h.1 h.2
end

def all : ℕ → Finset Leaves
  | 0 => {.leaf false,.leaf true}
  | n+1 => ((all n) ×ˢ (all n)).image pair

def run : ℕ → Action
  | 0 => fun k f => if k=0 then f (false,0,0) - f (true,0,0) else 0
  | n+1 => join (run n) (run n)

theorem runEq (n : ℕ) : run n = aggregate (all n) := by
  induction n with
  | zero =>
    funext k f
    cases k with
    | zero => simp [run,all,aggregate,unit,single,wire,count,sub_eq_add_neg]
    | succ k => simp [run,all,aggregate,unit,single,blocked]
  | succ n ih => rw [run,all,aggregateJoin,ih]

def branch (b : Bool) : List Bool ↪ List Bool where
  toFun := List.cons b
  inj' := by intro x y h; exact (List.cons.inj h).2

@[simp] theorem branchApply (b : Bool) (xs : List Bool) : branch b xs = b::xs := rfl

def extend (X Y : Finset (List Bool)) := X.map (branch false) ∪ Y.map (branch true)
theorem memExtend (b : Bool) (xs : List Bool) (X Y : Finset (List Bool)) :
    b::xs ∈ extend X Y ↔ if b then xs ∈ Y else xs ∈ X := by
  cases b <;> simp [extend]

theorem distinct (X Y : Finset (List Bool)) :
    Disjoint (X.map (branch false)) (Y.map (branch true)) := by
  rw [disjoint_left]
  rintro _ h g
  obtain ⟨x,_,rfl⟩ := mem_map.mp h
  obtain ⟨y,_,h⟩ := mem_map.mp g
  simp at h

def paths : Leaves → Finset (List Bool)
  | .leaf s => if s then {[]} else ∅
  | .node x y => extend (paths x) (paths y)

theorem pathCount (x : Leaves) : (paths x).card = count x := by
  induction x with
  | leaf s => cases s <;> simp [paths,count]
  | node x y i j => rw [paths,extend,card_union_of_disjoint (distinct _ _),card_map,card_map,i,j,count]
end

section
abbrev SetOfPaths := Finset (List Bool)

def words : ℕ → SetOfPaths
  | 0 => {[]}
  | n+1 => extend (words n) (words n)

theorem memWords (n : ℕ) (ys : List Bool) :
    ys ∈ words n ↔ ys.length=n := by
  induction n generalizing ys with
  | zero => simp [words]
  | succ n ih =>
    cases ys with
    | nil => simp [words,extend]
    | cons b ys => simp [words,memExtend,ih]

def sub (b : Bool) (X : SetOfPaths) (n : ℕ) := (words n).filter fun y => b::y ∈ X

theorem subBack (X : SetOfPaths) (n : ℕ) (h : X ⊆ words (n+1)) :
    extend (sub false X n) (sub true X n) = X := by
  ext ys
  cases ys with
  | nil =>
    have e : [] ∉ X := fun p => by have q := (memWords _ _).mp (h p);simp at q
    simp [e,extend,branch]
  | cons b ys =>
    have q : b::ys ∈ X → ys ∈ words n := by
      intro p
      rw [memWords]
      simpa using (memWords _ _).mp (h p)
    cases b <;> simp [memExtend,sub] <;> grind

theorem splitAll {x : Leaves} {n : ℕ} (h : x ∈ all (n+1)) :
    ∃ y ∈ all n,∃ z ∈ all n,x=.node y z := by
  rw [all] at h
  obtain ⟨⟨y,z⟩,m,rfl⟩ := mem_image.mp h
  obtain ⟨i,j⟩ := mem_product.mp m
  exact ⟨y,i,z,j,rfl⟩

theorem existsTree {X : SetOfPaths} {n : ℕ} (h : X ⊆ words n) :
    ∃ x ∈ all n,paths x=X := by
  induction n generalizing X with
  | zero =>
    rcases X.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact ⟨.leaf false,by simp [all],by simp [e,paths]⟩
    have e := h hx
    rw [words,mem_singleton] at e
    subst x
    exact ⟨.leaf true,by simp [all],Subset.antisymm (by simpa [paths] using hx) h⟩
  | succ n ih =>
    obtain ⟨x,hx,e⟩ := ih (X:=sub false X n) (filter_subset _ _)
    obtain ⟨y,hy,f⟩ := ih (X:=sub true X n) (filter_subset _ _)
    refine ⟨.node x y,?_,by rw [paths,e,f,subBack X n h]⟩
    rw [all]
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
end

theorem selected {x : Leaves} {n : ℕ} (h : x ∈ all n) : paths x ⊆ words n := by
  induction n generalizing x with
  | zero =>
    rw [all,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [paths,words]
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := splitAll h
    rw [paths,words]
    intro t ht
    cases t with
    | nil => simp [extend] at ht
    | cons r t =>
      rw [memExtend] at ht ⊢
      split at ht <;> split <;> first | exact ih ha ht | exact ih hb ht | contradiction

theorem unique {x y : Leaves} {n : ℕ} (hx : x ∈ all n) (hy : y ∈ all n) (e : paths x=paths y) :
    x=y := by
  induction n generalizing x y with
  | zero =>
    rw [all,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [paths] at *
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := splitAll hx
    obtain ⟨c,hc,d,hd,rfl⟩ := splitAll hy
    rw [paths,paths] at e
    have g (r : Bool) (z : List Bool) : (r::z ∈ extend (paths a) (paths b)) ↔ (r::z ∈ extend (paths c) (paths d)) := by rw [e]
    have p : paths a = paths c := by
      ext z
      simpa [memExtend] using g false z
    have q : paths b = paths d := by
      ext z
      simpa [memExtend] using g true z
    rw [ih ha hc p,ih hb hd q]

theorem signed (n : ℕ) (f : SetOfPaths → ℚ) :
    (∑ U ∈ (words n).powerset,(-1:ℚ)^U.card * f U) =
    ∑ x ∈ all n,(-1:ℚ)^count x * f (paths x) := by
  have h : (all n).image paths = (words n).powerset := by
    ext U
    rw [mem_image,mem_powerset]
    exact ⟨by rintro ⟨x,hx,rfl⟩;exact selected hx,existsTree⟩
  rw [←h,sum_image (fun _ hx _ hy e => unique hx hy e)]
  simp_rw [pathCount]
end

section
theorem live (x : Leaves) : (wire x).1=true ↔ (paths x).Nonempty := by
  induction x with
  | leaf b => cases b <;> simp [wire,paths]
  | node x y ix iy =>
    simp only [wire,glue,Bool.or_eq_true,ix,iy,paths,extend,union_nonempty,map_nonempty]

def reach (x : Leaves) (r : Bool) := if r then (wire x).2.2 else (wire x).2.1
def side (r : Bool) (d : ℕ) (X : SetOfPaths) :=
  ∃ t : List Bool,List.replicate d r ++ t ∈ X

theorem reaches (x : Leaves) (r : Bool) (d : ℕ) :
    d < reach x r ↔ side r (d+1) (paths x) := by
  induction x generalizing d with
  | leaf s =>
    cases s <;> simp [wire,paths,reach,side,List.replicate_succ]
  | node x y ix iy =>
    have k : side r (d+1) (paths (.node x y)) ↔
        side r d (paths (if r then y else x)) := by
      cases r <;> simp [side,List.replicate_succ,paths,memExtend]
    rw [k]
    have step (a : Leaves) (ih : ∀ e,e < reach a r ↔ side r (e+1) (paths a)) :
        d < reach a r + (wire a).1.toNat ↔ side r d (paths a) := by
      cases d with
      | zero =>
        have e : side r 0 (paths a) ↔ (paths a).Nonempty := by simp [side,Finset.Nonempty]
        rw [e,←live]
        cases h : (wire a).1 with
        | true => simp
        | false =>
          have t : reach a r=0 := by
            by_contra! u
            obtain ⟨z,hz⟩ := (ih 0).mp (by omega)
            have y := (live a).mpr ⟨_,hz⟩
            simp [h] at y
          simp [t]
      | succ d =>
        rw [←ih]
        cases h : (wire a).1 with
        | true => simp
        | false =>
          have t : reach a r=0 := by
            by_contra! u
            obtain ⟨z,hz⟩ := (ih 0).mp (by omega)
            have y := (live a).mpr ⟨_,hz⟩
            simp [h] at y
          simp [t]
    cases r with
    | false => exact step x ix
    | true => exact step y iy
end

section
inductive Boundary where
  | joint (d : ℕ)
  | inside (b : Bool) (e : Boundary)
  deriving DecidableEq

def atRoot : ℕ ↪ Boundary := ⟨Boundary.joint,by intro a b h; exact Boundary.joint.inj h⟩
def down (b : Bool) : Boundary ↪ Boundary := ⟨Boundary.inside b,by intro a c h; exact (Boundary.inside.inj h).2⟩

@[simp] theorem rootDef (d : ℕ) : atRoot d = .joint d := rfl
@[simp] theorem downDef (b : Bool) (e : Boundary) : down b e = .inside b e := rfl

def merged (n : ℕ) (X Y : Finset Boundary) :=
  (range n).map atRoot ∪ (X.map (down false) ∪ Y.map (down true))

def banned : Leaves → Finset Boundary
  | .leaf _ => ∅
  | .node x y => merged (overlap (wire x) (wire y)) (banned x) (banned y)

theorem mergedCard (n : ℕ) (X Y : Finset Boundary) :
    (merged n X Y).card = X.card + Y.card + n := by
  have a : Disjoint ((range n).map atRoot) (X.map (down false) ∪ Y.map (down true)) := by
    rw [disjoint_left]
    intro e h
    obtain ⟨d,_,rfl⟩ := mem_map.mp h
    simp
  have b : Disjoint (X.map (down false)) (Y.map (down true)) := by
    rw [disjoint_left]
    intro e h
    obtain ⟨d,_,rfl⟩ := mem_map.mp h
    simp
  rw [merged,card_union_of_disjoint a,card_union_of_disjoint b,card_map,card_map,card_map,
    card_range,add_comm n]

theorem banCount (x : Leaves) : (banned x).card = blocked x := by
  induction x with
  | leaf b => simp [banned,blocked]
  | node x y ix iy => rw [banned,mergedCard,ix,iy,blocked]
end

def address : Boundary → Bool → List Bool
  | .joint d,b => b :: List.replicate (d+1) (!b)
  | .inside s e,b => s :: address e b

def touched (e : Boundary) (X : SetOfPaths) := ∃ b t,address e b ++ t ∈ X

theorem rootTouched (x y : Leaves) (d : ℕ) :
    touched (.joint d) (paths (.node x y)) ↔ d < overlap (wire x) (wire y) := by
  rw [overlap,lt_max_iff]
  change _ ↔ d < reach x true ∨ d < reach y false
  rw [reaches,reaches]
  simp [touched,address,paths,memExtend,side,Bool.exists_bool]

theorem downTouched (x y : Leaves) (s : Bool) (e : Boundary) :
    touched (.inside s e) (paths (.node x y)) ↔ touched e (paths (if s then y else x)) := by
  cases s <;> simp [touched,address,paths,memExtend]

theorem touches (x : Leaves) (e : Boundary) :
    e ∈ banned x ↔ touched e (paths x) := by
  induction x generalizing e with
  | leaf b =>
    cases e <;> cases b <;> simp [touched,address,paths,banned]
  | node x y ix iy =>
    cases e with
    | joint d => rw [rootTouched];simp [banned,merged]
    | inside b e =>
      rw [downTouched]
      cases b <;> simp [banned,merged,ix,iy]
end

section
section
section
def changeBasis (a : ℚ) (r k : ℕ) :=
  (-1:ℚ)^r * ((fwdDiff (1:ℚ))^[k] (fun x : ℚ => x^r)) (-a)

theorem truncated (a : ℚ) (m r : ℕ) :
    (a-m)^r = ∑ k ∈ range (r+1),(m.choose k:ℚ) * changeBasis a r k := by
  have g : (a-m)^r = ∑ k ∈ range (m+1),(m.choose k:ℚ) * changeBasis a r k := by
    rw [show a-(m:ℚ) = (-1) * (-a + m • (1:ℚ)) by rw [nsmul_eq_mul];ring,mul_pow]
    have h := shift_eq_sum_fwdDiff_iter (1:ℚ) (fun x : ℚ => x^r) m (-a)
    rw [h,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [nsmul_eq_mul,changeBasis]
    ring
  rw [g]
  rcases le_total m r with e|e
  · apply sum_subset (range_mono (Nat.add_le_add_right e _))
    intro k _ h
    rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at h;omega : m<k)]
    simp
  symm
  apply sum_subset (range_mono (Nat.add_le_add_right e _))
  intro k _ h
  rw [mem_range] at h
  simp [changeBasis,fwdDiff_iter_pow_eq_zero_of_lt (by omega : r<k)]

theorem basisValue (a : ℚ) (r k : ℕ) :
    changeBasis a r k =
    ∑ i ∈ range (k+1),(-1:ℚ)^(k-i) * (k.choose i:ℚ) * (a-i)^r := by
  rw [changeBasis,fwdDiff_iter_eq_sum_shift,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [zsmul_eq_mul,nsmul_eq_mul,show a-(i:ℚ) = -1 * (-a+i*1) by ring,mul_pow]
  push_cast
  ring
end

section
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
end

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
end

section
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
end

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
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
