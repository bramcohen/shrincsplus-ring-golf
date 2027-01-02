import Uniform2754OrdinaryHistoryProbeTreeFull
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

def contracted (j0 : J) (v : J → ℚ) (ranks : Ranks J) (w : Path)
    (c : N → PhysicalRanks.Column) (j : N → J) (r : ℕ) :=
  ∑ R ∈ guardSet.powerset,(-1:ℚ)^R.card *
    reduce r (charge j0 v ranks full w c j r) slots R 0

theorem complete (tot : ∑ i,v i=1) (w : Path) (r : ℕ) :
    Center.sweep j0 v full w ranks c j r = contracted j0 v ranks w c j r := by
  let K := charge j0 v ranks full w c j r
  have h : Center.sweep j0 v full w ranks c j r =
      ∑ U ∈ full.powerset,(-1:ℚ)^U.card * K U 0 := by
    apply sum_congr rfl
    intro U _
    simp only [K,charge,survive,add_zero]
    ring
  rw [h,show full.powerset=(guardSet ∪ group slots).powerset from rfl,
    parts _ _ noOverlap]
  apply sum_congr rfl
  intro R hR
  have k : ∀ u ∈ slots,∀ ys,Probe.later u ys ∉ R := by
    intro u _ ys hy
    have e := mem_powerset.mp hR hy
    simp [guardSet] at e
  exact congrArg (fun z => (-1:ℚ)^R.card * z)
    (reduceAll v ranks c j R j0 tot w r slots (by decide +kernel) fullSlots k 0).symm
end Tree
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ)

theorem contractedPrice (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ k, k ≤ A.length → (∑ t,m t * total (C t) * Tree.contracted j0 v (ranks t)
      (target t) (c t) (j t) k) ≤ upper k) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Signed.mix A upper 0 := by
  apply physical j0 v Tree.full (fun q hq => (Tree.fullNeed q).mp hq)
    tot low m pos target ranks c j C L bound special A commonRates rates upper
  intro k hk
  rw [reduceDiff]
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (cap k hk)
  rw [Tree.complete v (ranks t) (c t) (j t) j0 tot]
end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

def mark (x : Site) (n j : ℕ) : Site :=
  ⟨(x.val*2^n+j+1024)%2049,by omega⟩

def offset (n : ℕ) (b : Bool) := b.toNat * 2^n

theorem above (x : Site) (b : Bool) (n j : ℕ) :
    mark (step x b) n j = mark x (n+1) (offset n b+j) := by
  apply Fin.ext
  simp only [mark,step,offset,pow_succ]
  rw [show x.val*(2^n*2)+(b.toNat*2^n+j) = (2*x.val+b.toNat)*2^n+j by ring]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem distinct (h : n ≤ 9) (u : i ≤ 2^n) (v : j ≤ 2^n)
    (e : mark x n i=mark x n j) : i=j := by
  have k : 2^n ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) h
  have g := congrArg Fin.val e
  simp only [mark] at g
  omega

theorem traced (xs : List Bool) (b : Bool) (ys : List Bool) (t : ℕ) (x : Site) :
    trace (xs++b::ys) t x (t+xs.length) =
      mark x xs.length (ordinal xs+b.toNat) := by
  apply Fin.ext
  rw [traceLast]
  simp only [mark]
  congr 1
  omega

theorem within {ys : List Bool} (h : n < ys.length) (t : ℕ) (x : Site) :
    ∃ j ≤ 2^n,trace ys t x (t+n) = mark x n j := by
  obtain ⟨xs,b,z,rfl,g⟩ := cutList ys _ h
  have k := Seam.Tree.small xs
  rw [g] at k
  have q : b.toNat ≤ 1 := by cases b <;> decide
  exact ⟨ordinal xs + b.toNat,by omega,by rw [←g,traced]⟩
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

theorem sameBit (xs : List Bool) (b r : Bool) :
    ordinal xs+b.toNat=offset xs.length r ↔
      xs++[b] = List.replicate (xs.length+1) r := by
  have q := Seam.Tree.small xs
  have l (s : Bool) : (List.replicate (xs.length+1) s).length=(xs++[b]).length := by simp
  have z := Seam.Tree.ones (xs.length+1)
  rw [pow_succ] at z
  constructor
  · intro h
    apply sameOrdinal _ _ (l _).symm
    rw [appendLast]
    cases r <;> cases b <;> simp only [offset,Seam.Tree.zeros,Bool.toNat_false,Bool.toNat_true,
      one_mul,zero_mul] at h ⊢ <;> omega
  intro h
  have e := congrArg ordinal h
  rw [appendLast] at e
  cases r <;> cases b <;> simp only [offset,Seam.Tree.zeros,Bool.toNat_false,Bool.toNat_true,
    one_mul,zero_mul] at e ⊢ <;> omega

theorem rimIff (ys : List Bool) (t : ℕ) (x : Site) (r : Bool)
    (h : n < ys.length) (k : n ≤ 9) :
    trace ys t x (t+n)=mark x n (offset n r) ↔
    ∃ z,ys=List.replicate (n+1) r ++ z := by
  obtain ⟨xs,b,z,rfl,g⟩ := cutList ys _ h
  subst n
  rw [traced]
  have m := Seam.Tree.small xs
  have q : b.toNat ≤ 1 := by cases b <;> decide
  constructor
  · intro e
    have v := (sameBit xs b r).mp (distinct k (by omega) (by cases r <;> simp [offset]) e)
    exact ⟨z,by rw [←v];simp⟩
  rintro ⟨u,l⟩
  have v : xs++[b]++z=List.replicate (xs.length+1) r ++ u := by simpa using l
  have m := congrArg (List.take (xs.length+1)) v
  have i : List.take (xs++[b]).length (xs++[b]++z) = xs++[b] := List.take_left
  have j : List.take (List.replicate (xs.length+1) r).length
      (List.replicate (xs.length+1) r ++ u) = List.replicate (xs.length+1) r := List.take_left
  rw [List.length_append,List.length_singleton] at i
  rw [List.length_replicate] at j
  rw [(sameBit xs b r).mpr (i.symm.trans (m.trans j))]
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

def visits (X : Leaves) (t : ℕ) (x : Site) (n : ℕ) (y : Site) :=
  ∃ ys ∈ Seam.Tree.paths X,trace ys t x (t+n)=y

theorem flank (X : Leaves) (t : ℕ) (x : Site) (r : Bool)
    (h : ∀ ys ∈ Seam.Tree.paths X,n < List.length ys) (k : n ≤ 9) :
    visits X t x n (mark x n (offset n r)) ↔ n < Seam.Tree.reach X r := by
  rw [Seam.Tree.reaches]
  constructor
  · rintro ⟨ys,hy,f⟩
    obtain ⟨z,rfl⟩ := (rimIff ys t x r (h ys hy) k).mp f
    exact ⟨z,hy⟩
  rintro ⟨z,hz⟩
  exact ⟨_,hz,(rimIff _ t x r (h _ hz) k).mpr ⟨z,rfl⟩⟩

theorem crossing (n : ℕ) (q : n+1 ≤ 9) (x : Site) (b : Bool) (i j : ℕ)
    (lo : i ≤ 2^n) (hi : j ≤ 2^n) :
    mark (step x b) n i=mark (step x (!b)) n j ↔ i=offset n (!b) ∧ j=offset n b := by
  rw [above,above]
  have g (r : Bool) (m : ℕ) (h : m ≤ 2^n) : offset n r+m ≤ 2^(n+1) := by
    cases r <;> simp [offset,pow_succ] <;> omega
  constructor
  · intro e
    have u := distinct q (g b _ lo) (g _ _ hi) e
    cases b <;> simp [offset] at u ⊢ <;> omega
  rintro ⟨rfl,rfl⟩
  rw [add_comm (offset n b)]
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

abbrev Span := Bool → ℕ
def flagged (U : Span) (x : Site) (n : ℕ) (y : Site) :=
  ∃ b,n < U b ∧ y=mark x n (offset n b)

theorem smallOffset (n : ℕ) (r : Bool) : offset n r ≤ 2^n := by
  cases r <;> simp [offset]

theorem inherits (U : Span) (x : Site) (b : Bool) (h : n+1 ≤ 9) (k : j ≤ 2^n) :
    flagged U x (n+1) (mark (step x b) n j) ↔ n < U b-1 ∧ j=offset n b := by
  rw [above]
  have m : offset n b + j ≤ 2^(n+1) := by
    have q := smallOffset n b
    rw [pow_succ];omega
  constructor
  · rintro ⟨r,u,p⟩
    have z := distinct h m (smallOffset _ _) p
    have l : 0 < (2:ℕ)^n := by positivity
    cases b <;> cases r <;> simp [offset,pow_succ] at z u ⊢ <;> omega
  rintro ⟨l,rfl⟩
  exact ⟨b,by omega,by cases b <;> simp [offset,pow_succ] <;> ring⟩

theorem joins (X : Leaves) (t : ℕ) (x : Site) (b : Bool)
    (h : n+1 ≤ 9) (k : j ≤ 2^n) (len : ∀ ys ∈ Seam.Tree.paths X,n < List.length ys) :
    visits X t (step x (!b)) n (mark (step x b) n j) ↔
      n < Seam.Tree.reach X b ∧ j=offset n (!b) := by
  have p := flank X t (step x (!b)) b len (by omega)
  constructor
  · rintro ⟨ys,g,q⟩
    obtain ⟨i,lo,e⟩ := within (len ys g) t (step x (!b))
    obtain ⟨v,rfl⟩ := (crossing _ h x b j i k lo).mp (q.symm.trans e)
    exact ⟨p.mp ⟨ys,g,e⟩,v⟩
  rintro ⟨l,rfl⟩
  rw [(crossing _ h x b _ _ (smallOffset _ (!b)) (smallOffset _ b)).mpr ⟨rfl,rfl⟩]
  exact p.mpr l
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

def updateSpan (U : Span) (b : Bool) (X : Leaves) : Span :=
  fun r => if r=b then U b-1 else Seam.Tree.reach X b

def lost (U : Span) (b : Bool) (X : Leaves) :=
  max (U (!b) - 1) (Seam.Tree.reach X (!b))

theorem flaggedAt (U : Span) (x : Site) (k : n ≤ 9) (m : j ≤ 2^n) :
    flagged U x n (mark x n j) ↔ ∃ b,n < U b ∧ j=offset n b := by
  constructor
  · rintro ⟨b,u,g⟩
    exact ⟨b,u,distinct k m (smallOffset _ _) g⟩
  rintro ⟨b,u,rfl⟩
  exact ⟨b,u,rfl⟩

theorem keepStep (U : Span) (X : Leaves) (x : Site) (b : Bool)
    (h : n+1 ≤ 9) (k : j ≤ 2^n) (len : ∀ ys ∈ Seam.Tree.paths X,n < List.length ys) :
    (flagged U x (n+1) (mark (step x b) n j) ∨
      visits X t (step x (!b)) n (mark (step x b) n j)) ↔
      flagged (updateSpan U b X) (step x b) n (mark (step x b) n j) := by
  rw [inherits U x b h k,joins X t x b h k len,flaggedAt _ _ (by omega) k]
  cases b <;> simp [updateSpan,Bool.exists_bool] <;> tauto

theorem loseStep (U : Span) (X : Leaves) (x : Site) (b : Bool)
    (h : n+1 ≤ 9) (len : ∀ ys ∈ Seam.Tree.paths X,n < List.length ys) :
    let y := mark (step x (!b)) n (offset n (!b))
    (flagged U x (n+1) y ∨ visits X t (step x (!b)) n y) ↔ n < lost U b X := by
  dsimp only
  rw [inherits U x (!b) h (smallOffset _ _),flank X t _ (!b) len (by omega),lost,lt_max_iff]
  simp

theorem lostBound (U : Span) (X : Leaves) (b : Bool)
    (k : U (!b) ≤ n+1) (len : ∀ ys ∈ Seam.Tree.paths X,List.length ys=n) :
    lost U b X ≤ n := by
  apply max_le (by omega)
  by_contra! q
  obtain ⟨z,g⟩ := (Seam.Tree.reaches X (!b) n).mp q
  have t := len _ g
  rw [List.length_append,List.length_replicate] at t
  omega
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

def stopped (R : Finset Probe) (w : Path) (n : ℕ) (y : Site) :=
  ∃ k ys,Probe.later k ys ∈ R ∧ k < n ∧ trace ys (k+1) (Sibling w k) n=y

def reached (R : Finset Probe) (w : Path) (t : ℕ) (U : Span) :=
  ∀ n,t+n ≤ 45 → ∀ j ≤ 2^n,
    (stopped R w (t+n) (mark (w.site t) n j) ↔ flagged U (w.site t) n (mark (w.site t) n j))

theorem beginAt (w : Path) : reached ∅ w 36 (fun _ => 0) := by
  intro n _ j _
  simp [stopped,flagged]

theorem addTree (w : Path) (R : Finset Probe) (X : Leaves) (t n : ℕ) (y : Site) :
    stopped (R ∪ Seam.Tree.family t (Seam.Tree.paths X)) w (t+1+n) y ↔
      stopped R w (t+1+n) y ∨ visits X (t+1) (Sibling w t) n y := by
  constructor
  · rintro ⟨u,ys,h,g,m⟩
    rcases mem_union.mp h with h|h
    · exact Or.inl ⟨u,ys,h,g,m⟩
    obtain ⟨zs,hz,q⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Probe.later.inj q
    exact Or.inr ⟨_,hz,m⟩
  rintro (⟨u,ys,h,g,m⟩|⟨ys,h,g⟩)
  · exact ⟨u,ys,mem_union_left _ h,g,m⟩
  exact ⟨t,ys,mem_union_right _ (mem_image_of_mem _ h),by omega,g⟩

theorem carry (lo : 36 ≤ t) (h : reached R w t U)
    (hx : X ∈ Seam.Tree.all (45-t)) :
    reached (R ∪ family t (Seam.Tree.paths X)) w (t+1) (updateSpan U (w.dir t) X) := by
  intro n k i q
  rw [addTree,w.follows]
  have m := h (n+1) (by omega) (offset n (w.dir t)+i)
    (by have := smallOffset n (w.dir t);rw [pow_succ];omega)
  rw [show t+(n+1)=t+1+n by omega,←above] at m
  rw [m]
  exact keepStep U X _ _ (by omega) q (fun ys hy => by
    rw [(memWords _ _).mp (Seam.Tree.selected hx hy)]
    omega)
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {m s : ℕ}
def insideFrame (w : Path) (s m : ℕ) (y : Site) :=
  ∃ j ≤ 2^(m-s),y=mark (w.site s) (m-s) j

theorem climb (w : Path) (p : t+1 ≤ m) (h : insideFrame w (t+1) m y) :
    insideFrame w t m y := by
  obtain ⟨k,b,e⟩ := h
  rw [w.follows,above] at e
  rw [insideFrame,show m-t=m-(t+1)+1 by omega]
  exact ⟨_,by rw [pow_succ];have q := smallOffset (m-(t+1)) (w.dir t);omega,e⟩

theorem ancestor (lo : s ≤ t) (hi : t ≤ m) (h : insideFrame w t m y) :
    insideFrame w s m y := by
  induction lo with
  | refl => exact h
  | step _ ih => exact ih (by omega) (climb w hi h)

theorem firstAlias (l : 36 ≤ m) (k : m ≤ 45) (f : frontier w (m-36) (a.site m))
    (hi : m ≤ t) (up : t ≤ 45) (g : a.site t=w.site t) :
    ∃ i,36 ≤ i ∧ i < t ∧ AliasSite (a.site i) (w.site i) := by
  have z : frontier w (m-36) (a.site (36+(m-36))) := by rw [Nat.add_sub_of_le l];exact f
  have ne := noCenter z (by omega)
  have v : 36 ≤ t := by omega
  clear hi f
  induction v with
  | refl => contradiction
  | @step i lo ih =>
    by_cases e : a.site i=w.site i
    · obtain ⟨j,p,q,r⟩ := ih (by omega) e
      exact ⟨j,p,by omega,r⟩
    rw [a.follows,w.follows] at g
    exact ⟨i,lo,by omega,aliasNeeded e g⟩

theorem atFront (h : AliasSite y x) : ∃ j ≤ 2^0,y=mark x 0 j := by
  rcases h with h|h
  · refine ⟨0,by decide,Fin.ext ?_⟩
    simp only [mark,pow_zero,mul_one,add_zero]
    unfold Geometry.same at h
    omega
  refine ⟨1,by decide,Fin.ext ?_⟩
  simp only [mark,pow_zero,mul_one]
  unfold Geometry.same at h
  omega
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {s u : ℕ} {b : Bool}

theorem pairInside (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36 ≤ u) (up : u ≤ 44) (s0 : s ≤ 36+n)
    (p : Pair (a.site u) (step (w.site u) b)) :
    insideFrame w s (36+n) (a.site (36+n)) := by
  have aliasAt : AliasSite (a.site (36+n)) (w.site (36+n)) := by
    by_cases h : a.site u=w.site u
    · have t := centerBefore f k lo up h
      obtain ⟨i,l,q,e⟩ := firstAlias (m:=36+n) (by omega) (by omega)
        (by simpa using f) t (by omega) h
      rw [frontBefore f k l (by omega) e]
      exact e
    have g : AliasSite (a.site u) (w.site u) := by
      rcases p with e|e <;> exact aliasNeeded h e.symm
    rw [frontBefore f k lo up g]
    exact g
  apply ancestor s0 le_rfl
  rw [insideFrame,Nat.sub_self]
  exact atFront aliasAt

theorem guardInside (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (s0 : s ≤ 36+n) (s1 : s ≤ 44) {d : Bool}
    (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) d)) :
    insideFrame w s (36+n) (a.site (36+n)) := by
  by_cases h : step (a.site 44) (a.dir 44)=step (w.site 44) b
  · exact pairInside f k (by decide) le_rfl s0 (h ▸ pairStep _ _)
  have e : a.site 45=incoming (step (w.site 44) b) d := by
    rw [a.follows]
    exact (alternate h p).1
  have f' : frontier w 9 (a.site (36+9)) := by
    refine ⟨step (w.site 44) b,branchStep (t:=44) (by decide)
      (tapeReach w.site w.dir w.follows 36 8),?_⟩
    rw [show 36+9=44+1 by rfl,a.follows]
    exact (alternate h p).2
  have eq := Seam.unique f f' k le_rfl
  subst n
  apply ancestor s1 (by decide)
  rw [insideFrame,show 36+9-44=1 by rfl,e]
  refine ⟨b.toNat+d.toNat,by cases b <;> cases d <;> decide,Fin.ext ?_⟩
  simp only [incoming,step,mark,pow_one]
  omega
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {J : Type} {r : Atom (entire w)} {j0 : J} {ranks : Ranks J}
  {s u : ℕ} {c : PhysicalRanks.Column}

def future (s : ℕ) : Probe → Prop
  | .later t _ => s ≤ t
  | .last _ => True
  | _ => False

theorem service {q : Probe} (g : report (entire w) a c=some r)
    (lo : s ≤ 36+r.1.val.1.val) (hi : s ≤ 44)
    (h : serves w ranks (completePath a c) c j0 q) (b : future s q) :
    insideFrame w s (36+r.1.val.1.val) r.1.val.2 := by
  have z := present g
  have f : frontier w r.1.val.1.val ((completePath a c).site (36+r.1.val.1.val)) := by
    rw [z.2];exact z.1
  have k : r.1.val.1.val ≤ 9 := by omega
  cases q with
  | early | cover => exact False.elim h
  | later t ys =>
    have q' := h
    obtain ⟨l,u,len,_⟩ := q'
    rcases (beforeOrAfter g l u len).mp h with ⟨_,d⟩|⟨l',p⟩
    · rw [←z.2]
      apply pairInside (b:= !(w.dir t)) f k l u.le lo
      change Pair ((completePath a c).site t) (Sibling w t)
      rcases d with ⟨_,m⟩|⟨_,m,_⟩
      · change (completePath a c).site (t+1)=Sibling w t at m
        rw [Path.follows] at m
        exact m ▸ pairStep _ _
      change step ((completePath a c).site t) (!((completePath a c).dir t))=Sibling w t at m
      exact m ▸ pairStep _ _
    change s ≤ t at b
    apply ancestor b (by omega)
    let d := 36+r.1.val.1.val-(t+1)
    have m : 36+r.1.val.1.val=t+1+d := by dsimp [d];omega
    obtain ⟨i,b',e⟩ := within (ys:=ys) (n:=d) (by dsimp [d];omega) (t+1) (Sibling w t)
    rw [m] at p ⊢
    rw [insideFrame,show t+1+d-t=d+1 by omega]
    rw [show Sibling w t=step (w.site t) (!(w.dir t)) by rfl,above] at e
    refine ⟨_,?_,p.trans e⟩
    rw [pow_succ]
    have := smallOffset d (!(w.dir t))
    omega
  | last i =>
    rw [←z.2]
    have last {b d e : Bool} (p :
        step (step ((completePath a c).site 44) ((completePath a c).dir 44)) e =
          step (step (w.site 44) b) d) :=
      guardInside f k lo hi (b:=b) (d:=d) (p ▸ pairStep _ _)
    have side {b d : Bool} (p : step ((completePath a c).site 44) b = step (w.site 44) d) :=
      pairInside f k (u:=44) (b:=d) (by decide) le_rfl lo (p ▸ pairStep _ _)
    rw [serves] at h
    unfold Masks.supplies at h
    split at h
    · rcases h with h|⟨h,_⟩ <;> exact last h
    split at h
    · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact last h
    rcases h with (h|⟨h,_⟩)|h
    · exact side h
    · exact side h
    exact guardInside f k lo hi h
end Rim
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {J : Type} (ranks : Ranks J) {u : ↥(entire w)}

def past (S R : Finset Probe) (t : ℕ) :=
  ∀ q ∈ R,q ∈ S ∧ required q ∧ ∃ k ys,k<t ∧ q=Probe.later k ys

theorem pastAdd (h : past S R t) (lo : 36 ≤ t) (hi : t<44)
    (hx : X ∈ Seam.Tree.all (45-t)) (ok : Seam.Tree.family t (Seam.Tree.paths X) ⊆ S) :
    past S (R ∪ Seam.Tree.family t (Seam.Tree.paths X)) (t+1) := by
  intro q hq
  rcases mem_union.mp hq with g|g
  · obtain ⟨a,b,k,z,u,v⟩ := h q g
    exact ⟨a,b,k,z,by omega,v⟩
  refine ⟨ok g,?_⟩
  obtain ⟨ys,hy,rfl⟩ := mem_image.mp g
  exact ⟨⟨lo,hi,(memWords _ _).mp (Seam.Tree.selected hx hy)⟩,t,ys,by omega,rfl⟩

theorem earlier (h : past S R t) (time : t ≤ 36+u.val.1.val)
    (z : Pattern u.val) (j : J) :
    (∃ q ∈ R,q ∈ recorded w ranks S (some ⟨u,z⟩,j)) ↔
    stopped R w (36+u.val.1.val) u.val.2 := by
  obtain ⟨a,l,f⟩ := reportExist u z
  have k (i : ℕ) (ys : List Bool) (e : Probe.later i ys ∈ R) :
      Probe.later i ys ∈ recorded w ranks S (some ⟨u,z⟩,j) ↔
        trace ys (i+1) (Sibling w i) (36+u.val.1.val)=u.val.2 := by
    obtain ⟨need,⟨lo,hi,len⟩,d,b,g,m⟩ := h _ e
    have lt : i<t := (Probe.later.inj m).1.symm ▸ g
    rw [←f,exactRecord l need,beforeOrAfter f lo hi len]
    simp [show ¬36+u.val.1.val ≤ i by omega,show i<36+u.val.1.val by omega,eq_comm]
  constructor
  · rintro ⟨q,e,g⟩
    obtain ⟨_,_,d,b,l',rfl⟩ := h q e
    exact ⟨d,b,e,by omega,(k d b e).mp g⟩
  rintro ⟨d,b,e,_,g⟩
  exact ⟨_,e,(k d b e).mpr g⟩
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
