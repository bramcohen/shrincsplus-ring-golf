import Uniform2754ChainPrefixProofOpenEnvelope
import Uniform2754ChainRepairMarkPool
import Uniform2754HighSourceMixed
import Uniform2754ChainPrefixProofOpenReturns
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


variable (f : FrameOf) (t : ℕ) (g : ℤ) (H : Family n) (S : Finset Spot)
def anyHit (k : Fin 3) (y : Ticket) := ∃ z ∈ S, matched f k t g z y

theorem cappedHit (a : Fin n) (v : ℚ)
    (test : ∀ z ∈ S, rateTest f k t g H a z v) :
    probability (fun y => H a y ∧ anyHit f t g S k y) ≤
      probability (H a) * min 1 (S.card*v) := by
  rw [mul_min_of_nonneg _ _ (probNN _)]
  refine le_min ?_ ?_
  · rw [mul_one]
    exact probMono fun _ h => h.1
  refine le_trans (bucketUnion _ S
    (fun z y => H a y ∧ matched f k t g z y) (fun _ => probability (H a)*v)
    (by rintro y ⟨h,z,hz,e⟩;exact ⟨z,hz,h,e⟩) test) ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]

theorem freshPositions (U F : Finset (Fin n)) (V : Finset Spot) (dis : Disjoint F U)
    (test : ∀ i∈F, ∀ z∈V, rateTest f k t g H i z (1/2048)) :
    let G := includeHits H (fun _ => anyHit f t g S k) U
    probability (fun b => history G b ∧ restricted f (Event.tapes k b) t g F V) ≤
      probability (history G) * freshCount F.card V.card := by
  intro G
  let R := fun (i : Fin n) (_ : Spot) => if i∈F then (1/2048:ℚ) else 1
  have paid (i : Fin n) (z : Spot) (hz : z∈V) : rateTest f k t g G i z (R i z) := by
    by_cases hi : i ∈ F
    · have e : G i=H i := unchanged (disjoint_left.mp dis hi)
      unfold rateTest
      rw [e,show R i z = 1/2048 by simp [R,hi]]
      exact test i hi z hz
    unfold rateTest
    rw [show R i z=1 by simp [R,hi],mul_one]
    exact probMono fun y h => h.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (fresh R V (T:=F) (by intro i hi z _;simp [R,hi])) (probNN _))
  unfold all
  rw [mul_sum]
  refine bucketUnion _ _ (fun a => history (held k f t g G (schedule a))) _ ?_
    (fun a _ => charges f k t g G R a paid)
  rintro b ⟨h,a,m⟩
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,fun z => (m z).1⟩,?_⟩
  intro i
  refine ⟨h i,?_⟩
  intro z hz
  obtain ⟨u,rfl,rfl⟩ := (scheduleIff a i z).mp hz
  exact (m u).2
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


variable {S : Finset Spot} {f : FrameOf} {t : ℕ} {g : ℤ}

theorem separateOwners (D : Finset (Fin n)) (b : Bucket n)
    (u : Finset Spot) (sub : u ⊆ S) (paid : licensed f (Event.tapes k b) t g u) :
    ∃ O ⊆ D, ∃ V ⊆ S, u.card ≤ O.card + V.card ∧
      (∀ i∈O, anyHit f t g S k (b i)) ∧
      restricted f (Event.tapes k b) t g (univ \ D) V := by
  obtain ⟨a,ha⟩ := paid
  let old := univ.filter (fun z : ↥u => a z ∈ D)
  let fresh := univ.filter (fun z : ↥u => a z ∉ D)
  let out := fresh.image Subtype.val
  have inv (z : ↥out) : z.val ∈ u := by
    obtain ⟨q,_,e⟩ := mem_image.mp z.property
    rw [←e]
    exact q.property
  let link : ↥out ↪ ↥u := ⟨fun z => ⟨z.val,inv z⟩,
    fun x y e => Subtype.ext (congrArg (fun q : ↥u => q.val) e)⟩
  refine ⟨old.map a,?_,out,?_,?_,?_,link.trans a,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hz).2
  · intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact sub z.property
  · unfold out
    rw [card_map,card_image_of_injective _ Subtype.val_injective]
    have eq : old.card + fresh.card = u.card := by
      simpa [old,fresh] using (card_filter_add_card_filter_not (s:=univ) (fun z : ↥u => a z ∈ D))
    exact eq.ge
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_map.mp hi
    exact ⟨z.val,sub z.property,ha z⟩
  intro z
  refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,ha (link z)⟩
  obtain ⟨q,hq,eq⟩ := mem_image.mp z.property
  have h : link z = q := Subtype.ext eq.symm
  change a (link z) ∉ D
  rw [h]
  exact (mem_filter.mp hq).2

theorem restrictSmaller {F : Finset (Fin n)} {u v : Finset Spot} {p : Tapes (Fin n)}
    (e : restricted f p t g F u) (h : v ⊆ u) : restricted f p t g F v := by
  obtain ⟨a,w⟩ := e
  let link : ↥v ↪ ↥u := ⟨fun z => ⟨z.val,h z.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun z : ↥u => z.val) eq)⟩
  exact ⟨link.trans a,fun z => w (link z)⟩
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


variable (f : FrameOf) (t : ℕ) (g : ℤ) (H : Family n) (S : Finset Spot)
theorem ownerBound (D : Finset (Fin n)) (A : Bucket n → Prop)
    (base : ∀ b, A b → history H b) (d : ℕ)
    (hits : ∀ b, A b → ∃ u ⊆ S, d ≤ u.card ∧ licensed f (Event.tapes k b) t g u)
    (v : Fin n → ℚ)
    (test : ∀ i∈D, ∀ z∈S, rateTest f k t g H i z (v i))
    (unused : ∀ i∉D, ∀ z∈S, rateTest f k t g H i z (1/2048)) :
    probability A ≤ (∏ i ∈ D, (1 + 4 * min 1 (S.card * v i))) *
      GapEdges.Tilt.binomial S.card (fun r =>
        probability (history H) * freshCount (univ \ D).card r) / 5^d := by
  let P := fun (_ : Fin n) => anyHit f t g S k
  let F := univ \ D
  let B := fun O V b => history (includeHits H P O) b ∧
    restricted f (Event.tapes k b) t g F V
  have chooseSets (b : Bucket n) (ab : A b) :
      ∃ O V, O ⊆ D ∧ V ⊆ S ∧ d ≤ O.card + V.card ∧ B O V b := by
    obtain ⟨u,hu,du,w⟩ := hits b ab
    obtain ⟨O,ho,V,hv,c,a,r⟩ := separateOwners D b u hu w
    exact ⟨O,V,ho,hv,du.trans c,(fun i => ⟨base b ab i,a i⟩),r⟩
  choose! O V pick using chooseSets
  refine GapEdges.Tilt.envelope A D S O V d (fun b h =>
    ⟨(pick b h).1,(pick b h).2.1,(pick b h).2.2.1⟩) B ?_
    (fun i => min 1 (S.card * v i)) (fun r => probability (history H) * freshCount F.card r) ?_
  · intro b h U hu W hw
    obtain ⟨a,c⟩ := (pick b h).2.2.2
    exact ⟨fun i => ⟨(a i).1,fun m => (a i).2 (hu m)⟩,restrictSmaller c hw⟩
  intro U hu W hw
  have dis : Disjoint F U := disjoint_left.mpr fun i hi he => (mem_sdiff.mp hi).2 (hu he)
  have rate := freshPositions (k:=k) f t g H S U F W dis
    (fun i hi z hz => unused i (mem_sdiff.mp hi).2 z (hw hz))
  have up := historyHit U U (Subset.refl _) H P
    (fun i => min 1 (S.card * v i)) (fun i hi => cappedHit f t g H S i (v i) (test i (hu hi)))
  have paid : probability (history (includeHits H P U)) ≤
      probability (history H) * ∏ i ∈ U, (min 1 (S.card * v i)) := by
    refine le_trans (probMono ?_) up
    intro b h
    exact ⟨fun i => (h i).1, fun i hi => mem_filter.mpr ⟨hi,(h i).2 hi⟩⟩
  refine rate.trans ((mul_le_mul_of_nonneg_right paid
    (by unfold freshCount;positivity : 0 ≤ freshCount F.card W.card)).trans ?_)
  exact le_of_eq (by dsimp [F];ring)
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



variable {j : ℕ} {xs : Demand n} {H : Family n}
theorem prefixVisible (v : LateCount.Full.Population k n j x) (a : Fin n) :
    Exposed k (j+1) (v.H a) := by
  rcases mem_union.mp (v.all a) with h|h
  · rcases mem_union.mp h with m|m
    · exact (v.stable a m).later (v.valid a m).2.1
    rw [v.untouched a m]
    intro t _ w y d hy
    unfold Event.owner at *
    simpa only [Wide.owner] using hy
  exact v.stay a h

theorem exposeLast (l : j < 34) (early : ∀ z ∈ xs, z.i<11)
    (vis : ∀ a, Exposed k (j+1) (H a)) (a : Fin n) :
    Exposed k (j+1+(latest xs a).i) (markedHistory H xs k r j a) := by
  refine ((vis a).later (Nat.le_add_right _ _)).both ?_
  intro v hv m x z h b hb e
  have u : a∈names xs := (nameMembership xs a).mpr (e ▸ owns hb)
  have t := (latestSpec xs u).2.2 b hb e
  have hi := early b hb
  unfold matchesAt
  rw [Wide.start k x v z (by omega) (by omega)]
  exact h b hb e

def markRate (z : Cover.Mark (Fin n)) : ℚ := 1/2^(11-z.i)
theorem priorRate (f : FrameOf) (g : ℤ) (l : j < 34) (early : ∀ z ∈ xs, z.i<11)
    (vis : ∀ a, Exposed k (j+1) (H a)) (a : Fin n) (ha : a∈names xs)
    (z : Spot) (hz : j+12+z.1≤46) :
    rateTest f k (j+12) g (markedHistory H xs k r j) a z (markRate (latest xs a)) := by
  have hi := early _ (latestSpec xs ha).1
  have h := exposedRate (f:=f) (g:=g) (t:=j+12) (z:=z)
    (exposeLast (r:=r) l early vis a) (by omega) hz
  refine le_trans h (mul_le_mul_of_nonneg_left ?_ (probNN _))
  unfold markRate
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega))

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



theorem finalSlots {f : FrameOf} {p : Tapes (Fin n)} {t h : ℕ} {g : ℤ}
    (roots : Many.roots f p t h g) (pos : 0 < g) (last : h=1 ∨ h=2)
    (small : g*size h ≤ 1024) :
    ∃ U ⊆ slotsHere g h, g.toNat+1 ≤ U.card ∧ licensed f p t g U := by
  have blocked (z : ℤ) (lo : 0 ≤ z) (hi : z < g*size h) : Many.blocked f p t g h z := by
    rcases Many.frontier f p t g roots h le_rfl z lo hi with a|⟨y,_,m,e⟩
    · exact a
    rw [Nat.sub_self] at m
    exact False.elim (e m)
  have zero : OrbitLimits.unpaid f p t h g = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact b (blocked z (mem_Ico.mp a).1 (mem_Ico.mp a).2)
  let U := occupied f p t h g
  refine ⟨U,filter_subset _ _,?_,assignSlots pos small⟩
  have area := slotArea (f:=f) (p:=p) (t:=t) (h:=h) (g:=g)
  rw [zero,card_empty,zero_add] at area
  have cover : (∑ z ∈ U, slotWeight g h z) < ∑ _z ∈ U, (size h).toNat := by
    apply sum_lt_sum
    · intro z hz
      have b := ((slotsMem _).mp (mem_filter.mp hz).1).1
      have a : z.1 = 0 ∨ z.1 = 1 := by omega
      unfold slotWeight
      rcases last with rfl|rfl <;> rcases a with a|a <;> rw [a] <;> split <;> decide
    obtain ⟨i,hi,x,a,m,b,c⟩ := blocked 0 le_rfl (mul_pos pos (size_pos _))
    have hx : x = 0 := by
      have u := m.1
      have v := size_pos (h-i-1)
      by_contra ne
      exact (not_lt_of_ge b) (mul_pos (by omega) v)
    subst x
    refine ⟨(i,0),mem_filter.mpr ⟨(slotsMem _).mpr ⟨hi,m.1,m.2.1⟩,a,m⟩,?_⟩
    have a0 : i = 0 ∨ i = 1 := by omega
    simp only [slotWeight,true_or,if_true]
    rcases last with rfl|rfl <;> rcases a0 with rfl|rfl <;> decide
  rw [sum_const,smul_eq_mul] at cover
  have a := area.trans_lt cover
  rw [Int.toNat_mul pos.le (by have hh : 0 < size h := size_pos h; omega)] at a
  exact Nat.succ_le_of_lt (lt_of_mul_lt_mul_right a (Nat.zero_le _))
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
