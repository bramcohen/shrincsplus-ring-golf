import Uniform2752LocalFourFee
import Uniform2754ChainRimWarmBoard

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, third step: `placed1` is `placed` for the second fee. A label that carries an
assigned owner or a late slot is not idle, so there `fee1` is the installed `unitFee` and the
quotes of `earlyQuote` and `lateQuote` apply; every label of `rest` is idle (the picks are
nonempty), and there `fee1` is the warm weight, quoted by the hypothesis `idle1`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}
open Wide.History2754.Witness.Repeated
open Bands
variable {g : H → Status} {u : ℕ}
variable [DecidableEq D] (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A Z : Chart)
    (h : Clear g r b) (B : Finset Z.D)
    (x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)
local notation "y0" => (Assignment.pack B x)
local notation "f0" => (unitFee d root score A Z y0 u g)
local notation "f1" => (Pool.BatchData.fee1 d root score A Z u g r b y0)
local notation "cost" => (earlyMenu d root score A Z y0)
local notation "remainders" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) (later h y0))
local notation "q0" => Fintype.card H
local notation "n1" => Fintype.card (D ⊕ Chart.D A)
local notation "n2" => Fintype.card (Chart.D Z)

theorem busyEarly (a : D ⊕ A.D) (j : H) (e : (x.1 a).val = j) :
    f1 j = f0 j := by
  funext flag
  refine fee1_busy d root score A Z u g r b y0 j flag ?_
  rintro ⟨-,off,-⟩
  exact off a e

theorem busyLate (i : Z.D) : f1 (back r b y0 i) = f0 (back r b y0 i) := by
  funext flag
  refine fee1_busy d root score A Z u g r b y0 _ flag ?_
  rintro ⟨-,-,l⟩
  exact l (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

/-- The warm weight is quoted at every dark label. -/
def IdleBound1 (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run) : Prop :=
  ∀ j : darkLabels g r b,
    quoted 256 (Warm.basicWeight (status g r b j.val) 1) (1,dormant g r b j)

theorem placed1 (idle1 : IdleBound1 u g r b) (base : ↥(Assignment.common r b) → ℚ)
    (ready : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (pos : ∀ n,0 ≤ base n)
    (ok : (picks A Z).Nonempty) (lo : ∀ i,∀ t ∈ A.menu i,d.val ≤ t.d.val)
    (w : ℕ) (high : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    (L : List (D ⊕ A.D)) (M : List Z.D)
    (nd : L.Nodup) (full : L.toFinset = univ) (nd' : M.Nodup) (full' : M.toFinset = univ) :
    let a := fun i => padded (earlyK q0 n1 n2) (cost i)
    let z := fun i => padded (firstOr Z M i (lateK q0 n1 n2)) (endMenu A Z y0 w i)
    Seat q0 n1 n2 (earlyShared x).card (fun j : darkLabels g r b => f1 j.val)
      (Assignment.keep a (earlyShared x) L ++ (M.map z ++ (remainders).toList.map (dormant g r b)))
      ((∏ n ∈ Assignment.support x,base n)*Assignment.paid a (earlyShared x) L) := by
  intro a z
  refine assign (later h y0) L M nd full nd' full' (Assignment.support x)
    (earlyShared x) x.1 (pool h) (sharedLabels h B x) (fun d => mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    (unusedSupport h B x) a z base (dormant g r b) (fun j => f1 j.val) _ (.refl _)
    ?_ ?_ ?_ ?_
  · intro j hj
    have hidle : idleLabel A Z r b y0 j.val := by
      refine ⟨ok,?_,?_⟩
      · intro i e
        have away := mem_compl.mp hj
        exact away (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩))
      · intro hit
        obtain ⟨i,_,e⟩ := mem_image.mp hit
        have away := mem_compl.mp hj
        exact away (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩))
    change quoted 256 (Pool.BatchData.fee1 d root score A Z u g r b y0 j.val) (1,dormant g r b j)
    have e : f1 j.val = Warm.basicWeight (status g r b j.val) 1 :=
      funext fun flag => fee1_idle d root score A Z u g r b y0 j.val flag hidle
    rw [e]
    exact idle1 j
  · intro a' ha
    have q := earlyQuote d root score A Z B x base ready pos ok lo (earlyK q0 n1 n2) a' ha
    change quoted _ (f1 (x.1 a').val) _
    rw [busyEarly d root score A Z B x a' _ rfl]
    exact q
  · intro i hi
    have off : M.head? ≠ some i := by
      cases M with
      | nil => simp
      | cons j M =>
        intro eq
        have e : j = i := Option.some.inj eq
        exact (List.nodup_cons.mp nd').1 (e.symm ▸ hi)
    simp only [z,firstOr,if_neg off]
    have q := lateQuote d root score A Z h B x base ready pos ok lo w high (lateK q0 n1 n2) (earlyK q0 n1 n2) i
    change quoted _ (f1 (back r b y0 i)) _
    rw [busyLate d root score A Z B x i]
    exact q
  intro i hi
  have eq : M.head? = some i := hi
  simp only [z,firstOr,if_pos eq]
  have q := lateQuote d root score A Z h B x base ready pos ok lo w high 12 (earlyK q0 n1 n2) i
  change quoted _ (f1 (back r b y0 i)) _
  rw [busyLate d root score A Z B x i]
  exact q

#print axioms placed1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
