import Uniform2754ChainRimWarmCanonical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


open ChainRim.PackedRow Signed
def listPrice (ctx : Context) (u v : Cards) (fees : List (Bool → ℚ)) :=
  let d := fees.length
  let e := v.length
  if availableCards u ∧ availableCards v then
    Temperature.evaluate d e ctx.common ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks
      (Assignment.coeff (fees.map (padded (earlyK ctx.load d e))))
      (duplex (finalRates ctx d e v))
  else 0

theorem eqPrice (ctx : Context) {D : Type} [Fintype D] [DecidableEq D]
    (A Z : Chart) (fees : D ⊕ A.D → Bool → ℚ)
    (L : Order (D ⊕ A.D)) (K : Order A.D) (M : Order Z.D) :
    canonical ctx A Z fees L.list M.list =
      listPrice ctx (K.list.map A.menu) (M.list.map Z.menu) (L.list.map fees) := by
  have accepted : (picks A Z).Nonempty ↔ availableCards (K.list.map A.menu) ∧
      availableCards (M.list.map Z.menu) := by
    rw [PackedRow.ready,PackedRow.ready,←Fintype.piFinset_nonempty,←Fintype.piFinset_nonempty]
    refine ⟨pairNE,?_⟩
    rintro ⟨⟨a,ha⟩,z,hz⟩
    exact ⟨(a,z),mem_product.mpr ⟨ha,hz⟩⟩
  simp only [canonical,listPrice,ends _ _ _ M.list M.unique,accepted,List.length_map,L.length,
    M.length,List.map_map,Function.comp_def]

theorem plainEq (ctx : Context) (d : Fin 4) {a : Scored H} (t : a.D → ℕ)
    (A Z : Chart) (L : Order a.D) (K : Order A.D) (M : Order Z.D) :
    canonical ctx A Z (plainCosts (a:=a) d A t) (L.joint K).list M.list =
      listPrice ctx (K.list.map A.menu) (M.list.map Z.menu)
        (input d false (L.list.map t) (K.list.map A.menu)) := by
  rw [eqPrice _ _ _ _ (L.joint K) K M]
  have key : plainCosts (a:=a) d A t =
      Sum.elim (fun i => firstMenu d false (t i)) (fun j => menu (A.menu j) earlyUnit) := by
    funext i;cases i <;> rfl
  simp only [key,Order.jointMap,input,Bool.false_eq_true,if_false,List.map_map,Function.comp_def]

theorem shiftedEq (ctx : Context) (d : Fin 4) {a : Scored H} (t : a.D → ℕ)
    (A Z : Chart) (L : Order a.D) (K : Order A.D) (M : Order Z.D) :
    canonical ctx A Z (shiftCosts (a:=a) d A t) ((PackedRow.pin.joint L).joint K).list M.list =
      listPrice ctx (K.list.map A.menu) (M.list.map Z.menu)
        (input d true (L.list.map t) (K.list.map A.menu)) := by
  rw [eqPrice _ _ _ _ ((PackedRow.pin.joint L).joint K) K M]
  have key : shiftCosts (a:=a) d A t =
      Sum.elim (Sum.elim (fun _ : Unit => anchor d) (fun i => firstMenu d true (t i)))
        (fun j => menu (A.menu j) earlyUnit) := by
    funext i;rcases i with ((u|i)|j) <;> rfl
  simp only [key,Order.jointMap,input,if_true,List.map_map,Function.comp_def,PackedRow.pin,List.map_cons,
    List.map_nil,List.singleton_append]

variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}

variable {h : Clear g r b}
def finalPrice (ctx : Context) (d : Fin 4) (shift : Bool)
    (tags : List ℕ) (u v : Cards) := listPrice ctx u v.reverse (input d shift tags u)

theorem onePair [Fact _root_.Uniform2754.WarmReplay] (idle : IdleBound u g r b) (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    {t : Scored H} {tags : List ℕ} {A Z : Chart} {a z : Cards}
    (ts : Stamped t tags) (sa : Shows A a) (sz : Shows Z z)
    (lo : ∀ i,∀ v ∈ A.menu i,d.val ≤ v.d.val) (x : Row H 8) :
    netPlain u d g r b x t A Z ≤ finalPrice (p.ctx w) d false tags a z ∧
    netShift u d g r b x t A Z ≤ finalPrice (p.ctx w) d true tags a z := by
  obtain ⟨tag,ht,L,rfl⟩ := ts
  obtain ⟨K,rfl⟩ := sa
  obtain ⟨M,rfl⟩ := sz
  have starts := activeStart hu dom h d
  have pos : ∀ i, 0 ≤ charge g r b d i := fun _ => by unfold charge;positivity
  have rev : (M.list.map Z.menu).reverse = M.reverse.list.map Z.menu :=
    (List.map_reverse ..).symm
  unfold finalPrice
  rw [rev]
  constructor
  · refine Temperature.checked h _ _ w starts pos (ChainRim.partition h d) fresh0 size idle _ _ lo _
      (plainPrice d A Z ht) _ ?_
    let T := L.joint K
    refine Temperature.canonicalLift h d w A Z (plainCosts (a:=t) d A tag) T.list M.reverse.list T.unique T.all M.reverse.unique
      M.reverse.all ?_ p.payment p.covers p.cs p.partitioned (plainEq (p.ctx w) d (a:=t) tag A Z L K M.reverse).le
    rintro (i|j)
    · exact PackedRow.firstPositive d false (tag i)
    exact sum_nonneg (s:=A.menu j) (f:=fun t => earlyUnit t true) fun _ _ => feeNN ..
  refine Temperature.checked h _ _ w starts pos (ChainRim.partition h d) fresh0 size idle _ _ lo _
    (shiftPrice d A Z ht) _ ?_
  let T := (PackedRow.pin.joint L).joint K
  refine Temperature.canonicalLift h d w A Z (shiftCosts (a:=t) d A tag) T.list M.reverse.list T.unique T.all M.reverse.unique
    M.reverse.all ?_ p.payment p.covers p.cs p.partitioned (shiftedEq (p.ctx w) d (a:=t) tag A Z L K M.reverse).le
  rintro ((i|j)|k)
  · exact feeNN (28+d.val) 0 {0} true
  · exact PackedRow.firstPositive d true (tag j)
  exact sum_nonneg (s:=A.menu k) (f:=fun t => earlyUnit t true) fun _ _ => feeNN ..


open Wide.History2754.Draws
def oneMask (ctx : Context) (q z limit : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m v : Mask) (s : Selection) (shift : Bool) (ns : List ℕ) :=
  stackList (fun _ => 8) debits s.early s.fuel7 (earlySlots m d [0,1,2,3]) fun a =>
    fine q z ctx.load limit (fun i => i ∈ v) s.late s.fuel8 fun l =>
      Temperature.finalPrice ctx d shift ns a l

def run (ctx : Context) (q limit withheldCount : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m v : Mask) (s : Selection) :=
  let z := Ordinary2754.cap q
  scList s.first s.depth 254 (Ordinary2754.Second.need q z (28+d.val+1) 512 - withheldCount)
    (oneMask ctx q z limit debits d m v s false) +
  scList s.first s.depth 254 (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-withheldCount)
    (oneMask ctx q z limit debits d m v s true)

theorem realized [Fact _root_.Uniform2754.WarmReplay] (idle : IdleBound u g r b) (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ)/2048)
    (q : ℕ) (m : Mask) (s : Selection) (x : Row H 8) :
    atRow q d m r b s (netPlain u d g r b) (netShift u d g r b) x ≤
      run (p.ctx w) q (fineLimit b) (∑ j,withheld d (r j))
        (fun i => laterDue q (Ordinary2754.cap q) i r) d m (maskOf 8 (Choice.plain ∘ b) x) s := by
  unfold atRow contest run
  dsimp only
  apply add_le_add
  · apply scores
    intro t ns ht
    unfold menuFare oneMask beginQuote
    refine stackBound _ _ _ _ _ _ _ ?_
    intro A a ha sa
    refine fineBound _ _ _ _ _ _ _ _ ?_
    intro Z z hz sz
    exact (onePair idle p hu dom size fresh0 ht sa sz
      (lowerSlot (d:=d) (m:=m) (b:=b) (x:=x) (A:=A) (Z:=Z) ⟨ha,hz⟩) x).1
  · apply scores
    intro t ns ht
    unfold menuFare oneMask beginQuote
    refine stackBound _ _ _ _ _ _ _ ?_
    intro A a ha sa
    refine fineBound _ _ _ _ _ _ _ _ ?_
    intro Z z hz sz
    exact (onePair idle p hu dom size fresh0 ht sa sz
      (lowerSlot (d:=d) (m:=m) (b:=b) (x:=x) (A:=A) (Z:=Z) ⟨ha,hz⟩) x).2

theorem tariffsFromRun [Fact _root_.Uniform2754.WarmReplay] (idle : IdleBound u g r b) (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ)/2048)
    {q : ℕ} {m : Mask} {s : Selection} {f : Mask → ℚ}
    (bound : ∀ v,run (p.ctx w) q (fineLimit b) (∑ j,withheld d (r j))
        (fun i => laterDue q (Ordinary2754.cap q) i r) d m v s ≤ max 0 (f v)) :
    Tariffs u q d m g r b s f :=
  ⟨netPlain u d g r b,netShift u d g r b,fun _ _ _ _ _ => ⟨le_rfl,le_rfl⟩,
    fun x => (realized idle p hu dom size fresh0 q m s x).trans (bound _)⟩

