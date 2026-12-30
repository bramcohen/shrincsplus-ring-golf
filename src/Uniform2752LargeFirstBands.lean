import Uniform2752LargeFirstPlan
import Uniform2752MarkedPartition

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem branch_sum {I : Type} (D : Finset I) (P : Prop) (kind : I → Bool)
    (price : Bool → I → ℚ) (pos : ∀ b i, 0 ≤ price b i)
    (hit : P → ∃ i ∈ D, 1 ≤ price (kind i) i) :
    (if P then (1:ℚ) else 0) ≤ ∑ b : Bool, ∑ i ∈ D with kind i = b, price b i := by
  refine sum_cover _ _ _ (fun b _ => sum_nonneg fun i _ => pos b i) ?_
  intro h
  obtain ⟨i,hi,le⟩ := hit h
  exact ⟨kind i,mem_univ _,le.trans
    (single_le_sum (fun x _ => pos _ x) (mem_filter.mpr ⟨hi,rfl⟩))⟩

variable {q : ℕ}

def triple (xs : List Arc) : Bool := decide (xs ∈ triples)

def branchCharge (P : Bool → Plan q) (k : Fin 3) (j : ℕ) (a : Bucket q) (r : Ticket) : ℚ :=
  ∑ b : Bool, ∑ xs ∈ routes with triple xs = b,
    routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs ((P b).len xs) ((P b).need xs)

theorem branch_cover (P : Bool → Plan q) (lo : 29 ≤ q) (hi : q ≤ 45)
    (k : Fin 3) (j : ℕ) (hj : j < 36) (a : Bucket q) (r : Ticket) :
    Masks.ind (deepAt j k q a r) ≤ branchCharge P k j a r := by
  unfold Masks.ind branchCharge
  apply branch_sum
  · intro b xs
    unfold routePrice
    apply choices_nonneg
    intro ys
    unfold markerPrice assignments
    split
    · exact sum_nonneg fun _ _ => by split <;> norm_num
    · exact le_rfl
  · intro h
    obtain ⟨xs,hxs,_,pay⟩ := deep_route lo hi hj h
    have nd : xs.Nodup := hxs.increasing.imp (fun {x y} h eq => by subst y; exact lt_irrefl _ h.1)
    have mem : xs ∈ routes := mem_filter.mpr ⟨listsOn_mem hxs.valid nd,hxs⟩
    exact ⟨xs,mem,pay _ _ ((P (triple xs)).budget xs mem) ((P (triple xs)).legal xs mem)⟩

def prefixOK (k : Fin 3) (j : ℕ) (a : Bucket q) (r : Ticket) :=
  let p := Event.tapes k a
  let w := Event.path k r
  let u := Event.digits ∘ a
  let v := Event.digits r
  Event.regular k a r ∧ ¬ Direct p w u v j ∧
    ∀ i < j, Direct p w u v i ∨ Immediate p w i

def bandPrice (P : Bool → Plan q) (k : Fin 3) (extra : Bool) (e j : ℕ) : ℚ :=
  avg fun a : Bucket q => avg fun r : Ticket =>
    if prefixOK k j a r ∧ MiddleBand.atPeak k false extra e a r
    then branchCharge P k j a r else 0

theorem band_le (P : Bool → Plan q) (lo : 29 ≤ q) (hi : q ≤ 45)
    (k : Fin 3) (extra : Bool) (e j : ℕ) (hj : j < 36) :
    prob q (fun a r => deepAt j k q a r ∧ MiddleBand.atPeak k false extra e a r)
      ≤ bandPrice P k extra e j := by
  apply InteriorFold.Law.avg_mono
  intro a
  apply InteriorFold.Law.avg_mono
  intro r
  split
  next h =>
    have bound := branch_cover P lo hi k j hj a r
    simpa only [h.2,and_true] using bound
  next h =>
    exact le_of_eq (if_neg (fun z => h ⟨⟨z.1.1,z.1.2.2.1,z.1.2.2.2.2⟩,z.2⟩))

theorem band_sum (P : ℕ → ℕ → Bool → Plan q) (lo : 29 ≤ q) (hi : q ≤ 45)
    (k : Fin 3) (extra : Bool) (J : Finset ℕ) (hj : ∀ j ∈ J, j < 36) :
    (∑ j ∈ J, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) ≤
      ∑ e ∈ MiddleBand.endpoints false extra, ∑ j ∈ J, bandPrice (P e j) k extra e j := by
  rw [MiddleBand.date_partition k extra]
  exact sum_le_sum fun e _ => sum_le_sum fun j h => band_le (P e j) lo hi k extra e j (hj j h)

#print axioms band_sum
#print axioms branch_sum
#print axioms branch_cover
#print axioms band_le

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
