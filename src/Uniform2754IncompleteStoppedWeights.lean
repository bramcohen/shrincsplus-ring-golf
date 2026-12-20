import Uniform2754IncompleteStops

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {k : Fin 3} {n i : ℕ} {x : Ticket}

/-- Every positive history keeps earlier success on the actual rank word.
A new, unselected direct contact at the failed digit is harmless for this
upper bound, so the converse implication is deliberately absent. -/
theorem Plan.earlier {b y : Bucket n} (P : Plan k i x b)
    (hy : history P.box y) (j : ℕ) (hj : j < i) :
    Direct (Event.tapes k y) (Event.path k x) (Event.digits ∘ y) (Event.digits x) j ∨
      Immediate (Event.tapes k y) (Event.path k x) j := by
  have kept (a : Fin n) (l : j+1 ≤ P.stop a) :
      (∀ t ≤ P.stop a, (Event.path k (y a)).site t = (Event.path k (b a)).site t) ∧
      ∀ s ≤ i, Event.digits (y a) s = Event.digits (b a) s := by
    have h := hy a
    rwa [Plan.box, if_neg (by omega : P.stop a ≠ 0)] at h
  by_cases m : missed k x b j
  · right
    intro c
    let a := P.pick j c
    have sel : P.action ⟨j,hj⟩ = .inr (P.pick j) := dif_pos m
    have l := P.keeps (s:=j+2) (a:=a)
      ⟨by omega,Or.inr (Or.inr ⟨⟨j,hj⟩,P.pick j,c,rfl,sel,rfl⟩)⟩
    refine ⟨a,?_⟩
    change Pair ((Event.path k (y a)).site (j+1)) _
    rw [(kept a (by omega)).1 _ (by omega)]
    exact P.pair j hj m c
  left
  have sel : P.action ⟨j,hj⟩ = .inl (hasWinner (not_not.mp m)).choose := dif_neg m
  obtain ⟨a,c,eq⟩ : ∃ a c, (hasWinner (not_not.mp m)).choose = (a,c) := ⟨_,_,rfl⟩
  rw [eq] at sel
  have win := P.actionWin sel
  have l := P.keeps (s:=j+1) (a:=a)
    ⟨by omega,Or.inr (Or.inl ⟨⟨j,hj⟩,c,rfl,sel⟩)⟩
  cases c
  case true =>
    exact Or.inl ⟨a,((kept a l).1 _ l).trans win⟩
  simp only [wins,Bool.false_eq_true,if_false] at win
  obtain ⟨h,r⟩ := win
  obtain ⟨sites,ranks⟩ := kept a l
  have eq := sites _ l
  rw [Path.follows, Path.follows, sites j (by omega)] at eq
  have dirs := stepChoice eq
  refine Or.inr ⟨a,?_,?_⟩
  · change Sibling (Event.path k (y a)) j = _
    unfold Sibling
    rw [sites j (by omega),dirs]
    exact h
  change Event.digits x j ≤ Event.digits (y a) j
  rw [ranks j hj.le]
  exact r

/-- A product event with an actual release for each of the n labels.
No suffix observation or table entry is part of its weight. -/
structure Term (k : Fin 3) (n i : ℕ) (x : Ticket) where
  box : Fin n → Ticket → Prop
  state : Incoming k n i x box

def Term.weight (z : Term k n i x) := ∏ a, probability (z.box a)

theorem Term.weight_eq (z : Term k n i x) :
    z.weight = probability (history z.box) := (historyProb _).symm

theorem Term.floor (z : Term k n i x) (a : Fin n) : 1/2048 ≤ z.state.fee a := by
  have base : 1 ≤ z.state.rate a := by
    unfold Incoming.rate baseRate baseFee priorFee
    split_ifs <;> norm_num <;> split <;> norm_num
  have scale : 1 ≤ degreeScale k.val (i+1) := le_max_left _ _
  unfold Incoming.fee
  exact le_trans (div_le_div_of_nonneg_right scale (by norm_num))
    (le_mul_of_one_le_left (by positivity) base)

/-- Retain earlier direct/immediate success and current direct failure.
First also excludes an immediate repair at the miss. No later test is read. -/
def prefixEvent (k : Fin 3) (i : ℕ) (x : Ticket) (b : Bucket n) :=
  First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i

def fromPrefix (k : Fin 3) (x : Ticket) (hn : 0 < n) (hi : i < 44)
    (b : {b : Bucket n // prefixEvent k i x b}) : Term k n i x :=
  let P := (planOf hn b.property)
  ⟨P.box, P.incoming hi⟩

/-- A set image forgets multiplicity of ticket representatives. The resulting
boxes can overlap after relaxing constraints, so only use a union bound. -/
def family (k : Fin 3) (x : Ticket) (hn : 0 < n) (hi : i < 44) :=
  univ.image (fromPrefix k x hn hi)

theorem cover (hn : 0 < n) (hi : i < 44) (b : Bucket n) (h : gapAt i k n b x) :
    ∃ z ∈ family k x hn hi, history z.box b := by
  let source : {b : Bucket n // prefixEvent k i x b} := ⟨b,h.1.2⟩
  exact ⟨fromPrefix k x hn hi source, mem_image_of_mem _ (mem_univ source),
    (planOf hn h.1.2).contains⟩

def moment (S : Finset (Term k n i x)) (d : ℕ) :=
  ∑ z ∈ S, z.weight * orderedCost univ z.state.fee d

theorem extension (S : Finset (Term k n i x)) (d : ℕ) (hd : d ≤ n) :
    ((n-d : ℕ) : ℚ) / 2048 * moment S d ≤ moment S (d+1) := by
  exact stopped_extension S Term.weight (fun z _ => z.weight_eq.symm ▸ probNN _)
    (fun z => z.state.fee) (fun z _ => z.floor) d hd

/-- The actual gap event is paid by the zeroth stopped moment. -/
theorem mass (k : Fin 3) (x : Ticket) (hn : 0 < n) (hi : i < 44) :
    probability (fun b : Bucket n => gapAt i k n b x) ≤ moment (family k x hn hi) 0 := by
  unfold moment
  apply bucketUnion _ _ (fun z => history z.box) _ (cover hn hi)
  intro z _
  simp [Term.weight_eq, orderedCost, subsetCost]

/-- Transfer through the same stopped weights with a continuation
price depending on the number of prescribed first positions. -/
theorem transfer (k : Fin 3) (hn : 0 < n) (hi : i < 44)
    (price : Ticket → ℕ → ℚ)
    (each : ∀ x, ∀ z ∈ family k x hn hi,
      probability (fun b : Bucket n => gapAt i k n b x ∧ history z.box b) ≤
        ∑ d ∈ range (n+1), price x d * (z.weight * orderedCost univ z.state.fee d)) :
    occurrenceCost (gapAt i) k n ≤ Load.unitCap k * avg (fun x =>
      ∑ d ∈ range (n+1), price x d * moment (family k x hn hi) d) := by
  rw [targetCost]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro x
  simp only [moment,mul_sum]
  rw [sum_comm]
  refine bucketUnion _ _ (fun z b => gapAt i k n b x ∧ history z.box b) _ ?_ (each x)
  intro b h
  obtain ⟨z,hz,e⟩ := cover hn hi b h
  exact ⟨z,hz,h,e⟩

#print axioms Plan.earlier
#print axioms cover
#print axioms extension
#print axioms mass
#print axioms transfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
