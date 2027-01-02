import Uniform2754ChainPrefixProofOpenArea
import Uniform2754ChainRepairGapRoles
import Uniform2754ChainRepairOuterHistory
import Uniform2754ChainRepairGapClass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges
def tileRate (c : ℕ) (z : Tile) : ℚ := 1 + 4 * min 1 ((c:ℚ) * (1/2^(11-z.1)))

theorem tileProduct {xs : Demand n} (reg : Regular xs) {c d : ℕ} (cd : c ≤ d) :
    (∏ a ∈ (names xs).toFinset, (1 + 4 * min 1 ((c:ℚ) * markRate (latest xs a)))) ≤
    ∏ z ∈ (xs.map forget).toFinset, tileRate d z := by
  let F := fun a => forget (latest xs a)
  have inj : Set.InjOn F ((names xs).toFinset : Set (Fin n)) := by
    intro a ha b hb e
    have p := latestSpec xs (List.mem_toFinset.mp ha)
    have q := latestSpec xs (List.mem_toFinset.mp hb)
    have w := List.inj_on_of_nodup_map reg.nd p.1 q.1 e
    exact p.2.1.symm.trans ((congrArg Mark.key w).trans q.2.1)
  have sub : (names xs).toFinset.image F ⊆ (xs.map forget).toFinset := by
    intro z h
    obtain ⟨a,m,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (latestSpec xs (List.mem_toFinset.mp m)).1)
  have one (z : Tile) : 1 ≤ tileRate d z := by
    unfold tileRate
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le sub (f:=tileRate d) (fun z _ => zero_le_one.trans (one z)) (fun z _ _ => one z))
  rw [prod_image inj]
  refine prod_le_prod (fun a _ => by unfold markRate; positivity) ?_
  intro a _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cd) (by unfold markRate; positivity))) (by norm_num))

theorem slotCount {g : ℤ} {h : ℕ} (pos : 0 < g) (last : h=1 ∨ h=2) :
    (slotsHere g h).card ≤ 3*g.toNat+2 := by
  unfold slotsHere
  refine card_biUnion_le.trans ((sum_le_sum fun _ _ => card_image_le).trans ?_)
  rcases last with rfl|rfl <;> simp [sum_range_succ, Int.card_Icc, size] <;> omega
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]


variable {j : ℕ} {xs ys : Demand n} {y g : ℤ}

def fixedGap (v : LateCount.Full.Population k n j x) (y g : ℤ) (xs ys : Demand n)
    (b : Bucket n) :=
  history v.H b ∧ Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs ys

theorem gapBound (v : LateCount.Full.Population k n j x) (l : 32 ≤ j) (u : j < 34)
    (small : g ≤ 28) {b : Bucket n} (witness : fixedGap v y g xs ys b) :
    let S := slotsHere g (46-(j+12))
    let D := (names (xs++ys)).toFinset
    let prior := probability (history v.H) * 2 *
      (∏ a ∈ owners (xs++ys), v.unit a) * returnPrice (xs++ys)
    probability (fixedGap v y g xs ys) ≤
      (∏ i ∈ D, (1 + 4 * min 1 (S.card * markRate (latest (xs++ys) i)))) *
      GapEdges.Tilt.binomial S.card (fun r => prior * freshCount (univ \ D).card r) / 5^(g.toNat+1) := by
  intro S D prior
  let f := frameHere (firstFrame k x j) y
  let H := markedHistory v.H (xs++ys) k x j
  have priorBound : probability (history H) ≤ prior := by
    refine le_trans (probMono ?_) (v.sideWithReturns u witness.1 witness.2 (xs++ys) (fun _ h => h))
    intro a ha
    exact ⟨fun i => (ha i).1,fun z m => (ha z.key).2 z m rfl⟩
  have last : 46-(j+12)=1 ∨ 46-(j+12)=2 := by omega
  have early (z : Cover.Mark (Fin n)) (h : z∈xs++ys) : z.i < 11 := by
    rcases List.mem_append.mp h with a|a
    · exact (Band.sided witness.2.before _ a).1.1
    exact (Band.sided witness.2.after _ a).1.1
  have hi (z : Spot) (hz : z∈S) : j+12+z.1 ≤ 46 := by
    have m := ((slotsMem _).mp hz).1
    omega
  have income := ownerBound (k:=k) f (j+12) g H S D (fixedGap v y g xs ys)
    (fun a h i => ⟨h.1 i,fun z hz e => by subst i; exact (GapEdges.sideMarker h.2 hz).2.2⟩)
    g.toNat.succ (by
      intro a h
      obtain ⟨w,rev,site,roots⟩ := Many.fromGap _ _ _ _ h.2
      have ss : g*size (46-(j+12)) ≤ 1024 := by
        rcases last with e|e <;> rw [e] <;> norm_num [size] <;> omega
      rw [show 46-(j+1)-11 = 46-(j+12) by omega] at roots
      have eq : f=w := sameFrame rev site
      rw [eq]
      exact finalSlots roots h.2.pos last ss)
    (fun a => markRate (latest (xs++ys) a))
    (fun a ha z hz => priorRate f g u early (prefixVisible v) a (List.mem_toFinset.mp ha) z (hi z hz))
    (fun a ha z hz => freshRate (releaseFresh (prefixVisible v)
      (fun h => ha (List.mem_toFinset.mpr h))) (hi z hz))
  apply income.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => by unfold markRate; positivity)
  unfold GapEdges.Tilt.binomial
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right priorBound (by unfold freshCount;positivity)) (by positivity)) (by positivity)
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

theorem binomialMono {c d : ℕ} (h : c ≤ d) {f : ℕ → ℚ} (nn : ∀ r, 0 ≤ f r) :
    Tilt.binomial c f ≤ Tilt.binomial d f := by
  unfold Tilt.binomial
  refine le_trans (sum_le_sum (s:=range (c+1)) fun r _ =>
    mul_le_mul_of_nonneg_right (show (c.choose r : ℚ) ≤ d.choose r by
      exact_mod_cast Nat.choose_le_choose r h) (mul_nonneg (by positivity) (nn r))) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun r _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (nn r)))

def bonus (c : ℕ) (xs : Demand n) (w : ℚ) :=
  Tilt.binomial c (fun r => w * freshCount (unused xs).card r)

theorem poolBonus (S : Finset (Demand n)) (u : Pattern) (e : ∀ xs∈S,code xs=u)
    (w : Demand n → ℚ) (v : Fin n → ℚ) {m : ℚ} (nn : 0 ≤ m)
    (lo : ∀ i,1/2048 ≤ v i)
    (pay : ∀ xs∈S,w xs ≤ m * (∏ i∈owners xs,v i) * returnPrice xs) (c : ℕ) :
    (∑ xs ∈ S, bonus c xs (w xs)) ≤
      Tilt.binomial c (fun r => m*(1/2:ℚ)^u.bits * orderedCost univ v (u.degree+r)) := by
  unfold bonus Tilt.binomial
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (RawGroups.single S u e w v nn lo pay r) (by positivity)) (by positivity)
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount.Full
variable {j : ℕ} (v : LateCount.Full.Population k n j x)

theorem unitFloor (a : Fin n) : 1/2048 ≤ v.unit a := by
  have h : 1 ≤ v.base a := by
    have hd : 1 ≤ dated (j+1) (v.r a) (v.d a) := by
      unfold dated
      apply le_min
      · simp only [baseFee,priorFee]
        split_ifs <;> decide
      · exact Nat.succ_le_of_lt (by positivity)
    unfold LateCount.Full.Population.base datedRate
    split_ifs
    · norm_num
    · norm_num
    · exact_mod_cast hd
  have w : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
  unfold LateCount.Full.Population.unit
  exact le_trans (div_le_div_of_nonneg_right w (by norm_num))
    (le_mul_of_one_le_left (div_nonneg (zero_le_one.trans w) (by norm_num)) h)

def priorCost (xs : Demand n) := probability (history v.H) * 2 *
  (∏ a ∈ owners xs, v.unit a) * returnPrice xs

theorem costPos (xs : Demand n) : 0 ≤ priorCost v xs := by
  unfold priorCost returnPrice
  exact mul_nonneg (mul_nonneg (mul_nonneg (probNN _) (by norm_num))
    (prod_nonneg fun a _ => le_trans (by norm_num) (unitFloor v a))) (prod_nonneg fun a _ => by split <;> positivity)

def tileFee (g : ℤ) (u : Pattern) :=
  (∏ z ∈ u.route.toFinset, tileRate (3*g.toNat+2) z) / 5^(g.toNat+1)

theorem tileNN (g : ℤ) (u : Pattern) : 0 ≤ tileFee g u :=
  div_nonneg (prod_nonneg fun z _ => by unfold tileRate; positivity) (by positivity)

theorem fixedPrice (l : 32 ≤ j) (u : j < 34) {y g : ℤ} (small : g ≤ 28)
    {xs ys : Demand n} (reg : Regular (xs++ys)) :
    probability (fixedGap v y g xs ys) ≤ tileFee g (code (xs++ys)) *
      bonus (3*g.toNat+2) (xs++ys) (priorCost v (xs++ys)) := by
  have nn (r : ℕ) : 0 ≤ priorCost v (xs++ys) * freshCount (unused (xs++ys)).card r :=
    mul_nonneg (costPos v _) (by unfold freshCount; positivity)
  by_cases e : ∃ b, fixedGap v y g xs ys b
  · obtain ⟨b,h⟩ := e
    have sz := slotCount (h:=46-(j+12)) h.2.pos (by omega)
    apply (gapBound v l u small h).trans
    unfold tileFee bonus
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (tileProduct reg sz) (binomialMono sz nn)
      (sum_nonneg fun r _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (nn r)))
      (prod_nonneg fun z _ => by unfold tileRate; positivity)
  · have zero : probability (fixedGap v y g xs ys) = 0 := by
      simp [probability,avg,Masks.ind,not_exists.mp e]
    rw [zero]
    exact mul_nonneg (tileNN _ _) (sum_nonneg fun r _ =>
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (nn r)))
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount.Full
variable {j : ℕ} (v : LateCount.Full.Population k n j x)


def classCost (g : ℤ) (u : Pattern) := tileFee g u *
  Tilt.binomial (3*g.toNat+2) (fun r =>
    probability (history v.H) * 2 * (1/2:ℚ)^u.bits * orderedCost univ v.unit (u.degree+r))

theorem groupPrice (l : 32 ≤ j) (hi : j < 34) {y g : ℤ} (small : g ≤ 28)
    (u : Pattern) (d : ℕ) (A : Bucket n → Prop)
    (hit : ∀ b, A b → ∃ xs ys : Demand n,
        fixedGap v y g xs ys b ∧ xs.length=d ∧ Regular (xs++ys) ∧ code (xs++ys)=u) :
    probability A ≤ classCost v g u := by
  let T := univ.filter A
  have get (b : ↥T) : ∃ zs : Demand n,
      fixedGap v y g (zs.take d) (zs.drop d) b ∧ Regular zs ∧ code zs=u := by
    obtain ⟨xs,ys,h,len,reg,e⟩ := hit b (mem_filter.mp b.property).2
    exact ⟨xs++ys, by simpa [← len] using h, reg,e⟩
  choose f ok using get
  let S := univ.image f
  have good (zs) (hz : zs ∈ S) : Regular zs ∧ code zs=u := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    exact (ok b).2
  let B := fun zs : Demand n => fixedGap v y g (zs.take d) (zs.drop d)
  let C := fun zs => tileFee g u * bonus (3*g.toNat+2) zs (priorCost v zs)
  have union : probability A ≤ ∑ zs ∈ S, C zs := by
    apply bucketUnion A S B C
    · intro b h
      let a : ↥T := ⟨b,mem_filter.mpr ⟨mem_univ b,h⟩⟩
      exact ⟨f a,mem_image_of_mem _ (mem_univ a),(ok a).1⟩
    intro zs hz
    obtain ⟨reg,e⟩ := good zs hz
    have bound := fixedPrice v l hi (y:=y) small (xs:=zs.take d) (ys:=zs.drop d)
      (by simpa using reg)
    rw [List.take_append_drop,e] at bound
    exact bound
  unfold C at union
  rw [← mul_sum] at union
  apply union.trans
  exact mul_le_mul_of_nonneg_left
    (poolBonus S u (fun zs hz => (good zs hz).2) (priorCost v) v.unit
      (mul_nonneg (probNN (history v.H)) (by norm_num : (0:ℚ) ≤ 2))
      (unitFloor v) (fun _ _ => le_rfl) _) (tileNN _ _)
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
