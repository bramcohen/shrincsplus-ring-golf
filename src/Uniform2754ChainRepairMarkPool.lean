import Uniform2754ChainRepairExtra
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]
def expand (f : ℕ → ℚ) (W : X → Spot → ℚ) : List X → Finset Spot → ℚ
  | [],S => f S.card
  | y::ys,S => expand f W ys S + ∑ z∈S,W y z * expand f W ys (S.erase z)

variable {f : ℕ → ℚ} {W : X → Spot → ℚ}

theorem exchange (u v : X) (l : List X) (S : Finset Spot) :
    expand f W (u::v::l) S = expand f W (v::u::l) S := by
  have eq : (∑ a∈S,∑ b∈S.erase a,W u a * (W v b * expand f W l ((S.erase a).erase b))) =
      ∑ b∈S,∑ a∈S.erase b,W v b * (W u a * expand f W l ((S.erase b).erase a)) := by
    simp only [←filter_ne',sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    by_cases h : b=a
    · subst b; simp
    rw [if_pos h,if_pos (Ne.symm h),filter_ne',filter_ne',filter_ne',filter_ne',erase_right_comm,mul_left_comm]
  simp only [expand,mul_add,mul_sum,sum_add_distrib]
  rw [eq]
  ring

theorem liftHead (k : X) (l : List X) (m : k∈l) (S : Finset Spot) :
    expand f W l S = expand f W (k::l.erase k) S := by
  induction l generalizing S with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : y=k
    · subst y;rw [List.erase_cons_head]
    rw [List.erase_cons_tail (by simpa using e)]
    rw [exchange,expand,expand]
    have z : k∈l := (List.mem_cons.mp m).resolve_left (Ne.symm e)
    rw [ih z S]
    exact congrArg (_ + ·) (sum_congr rfl fun t _ => congrArg (_ * ·) (ih z _))

theorem extra (hn : ∀ i,0≤f i) (h : ∀ y x,0≤W y x) (l : List X) (S : Finset Spot) :
    f S.card ≤ expand f W l S := by
  induction l generalizing S with
  | nil => exact le_rfl
  | cons y l ih =>
    rw [expand]
    exact (ih S).trans (le_add_of_nonneg_right (sum_nonneg fun t _ => mul_nonneg (h _ _) ((hn _).trans (ih _))))

def freshCount (N : ℕ) (j : ℕ) := (N.descFactorial j:ℚ)*(1/2048:ℚ)^j

def bare (t : Mark (Fin n)) : Spot := (t.i,t.x)
def slotRate (y : ℤ) (a : Spot) := following y a.2 a.1

theorem full (R : Fin n → Spot → ℚ) (pos : ∀ i z,0≤R i z)
    (ys : List (Fin n)) (nd : ys.Nodup) (T : Finset (Fin n)) (F : Finset (Fin n)) (rem : T\ys.toFinset=F)
    (l : Demand n) (y : ℤ) (seen : ∀ i∈ys,∃ t∈l,t.key=i ∧ R i=slotRate y (bare t))
    (freshR : ∀ i∈F,∀ z,R i z=1/2048) :
    all R T S ≤ expand (freshCount F.card) (fun t => slotRate y (bare t)) l S := by
  induction ys generalizing T S l with
  | nil =>
    simp only [List.toFinset_nil,sdiff_empty] at rem
    subst T
    refine (fresh R S (T:=F) (fun i m z _ => freshR i m z)).trans ?_
    exact extra (fun i => by unfold freshCount;positivity) (fun _ _ => followNN ..) _ _
  | cons i ys ih =>
    have e : T.erase i\ys.toFinset=F := by
      rw [←rem]
      ext x
      simp only [mem_sdiff,mem_erase,List.mem_toFinset,List.mem_cons]
      tauto
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨u,m,g,r⟩ := seen _ (List.mem_cons_self ..)
    have pre : ∀ a∈ys,∃ t∈l.erase u,t.key=a ∧ R a=slotRate y (bare t) := by
      intro a ma
      obtain ⟨t,mt,f,q⟩ := seen a (List.mem_cons_of_mem _ ma)
      refine ⟨t,(List.mem_erase_of_ne ?_).mpr mt,f,q⟩
      intro e
      subst t
      exact ne (g ▸ f ▸ ma)
    have eq := liftHead (W:=fun t => slotRate y (bare t)) (f:=freshCount F.card) u l m S
    rw [eq,expand]
    refine (consume pos i T S).trans (add_le_add (ih nd _ e _ pre) (sum_le_sum fun z _ => ?_))
    rw [←r]
    exact mul_le_mul_of_nonneg_left (ih nd _ e _ pre) (pos _ _)
#print axioms full
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass

theorem map_eq {X Y : Type} (l : List X) (g : X → Y) (r : Y → Spot → ℚ)
    (f : ℕ → ℚ) (S : Finset Spot) :
    expand f (fun t => r (g t)) l S=expand f r (l.map g) S := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,expand,ih]

theorem gather {I : Type} (F : Finset I) (v : I → ℕ → ℚ) (p : I → ℚ)
    (l : List Spot) (y : ℤ) (S : Finset Spot) :
    (∑ i∈F,p i * expand (v i) (slotRate y) l S) =
      expand (fun j => ∑ i∈F,p i * v i j) (slotRate y) l S := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [expand,mul_add,mul_sum,sum_add_distrib]
    rw [ih,sum_comm]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [←ih,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem compare {f : ℕ → ℚ} (l : List Spot) (y : ℤ) (S : Finset Spot)
    {A o : ℚ} (e : ∀ j≤S.card,f j≤A*o^j) :
    expand f (slotRate y) l S ≤ A*Extra.roll o (slotRate y) l S := by
  induction l generalizing S with
  | nil => exact e _ le_rfl
  | cons a l ih =>
    rw [expand,Extra.roll,mul_add,mul_sum]
    refine add_le_add (ih _ e) (sum_le_sum fun z _ => ?_)
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (ih _ (fun j h => e j
      (h.trans (card_le_card (erase_subset z _))))) (followNN ..)
#print axioms compare
end SheetMass

namespace Plan
open SheetMass
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

theorem priorNN : 0≤d.prior := mul_nonneg (probNN _) (probNN _)

theorem detailed (sub : s⊆slotsHere d.w.width d.w.depth) :
    d.mass s ≤ d.prior * SheetMass.expand (SheetMass.freshCount (unused xs).card) (SheetMass.slotRate (y+d.w.offset))
      (xs.map SheetMass.bare) s := by
  have fresh (i : Fin n) (m : i∈unused xs) (z : Spot) : d.rateR i z=1/2048 :=
    if_neg fun t => (mem_sdiff.mp m).2 (List.mem_toFinset.mpr t)
  have pos (i z) : 0≤d.rateR i z := by
    unfold rateR
    split
    · exact followNN _ _ _ _
    norm_num
  have q := SheetMass.full (S:=s) d.rateR pos (names xs) (by simp [names,List.nodup_dedup])
    univ (unused xs) rfl xs (y+d.w.offset) (fun a h =>
      ⟨latest xs a,(latestSpec xs h).1,(latestSpec xs h).2.1,funext fun _ => if_pos h⟩) fresh
  rw [SheetMass.map_eq] at q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q d.priorNN)
  simp only [SheetMass.all,SheetMass.routes,mem_univ,implies_true,filter_true,mul_sum,mass]
  refine sum_le_sum fun a _ => ?_
  rw [prior,mul_assoc,baseMass]
  exact mul_le_mul_of_nonneg_left (SheetMass.charges _ _ _ _ _ _ a
    (fun i z h => d.feeR z (sub h) i)) (probNN _)
#print axioms detailed
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

