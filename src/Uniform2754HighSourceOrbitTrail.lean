import Uniform2754HighSourceOrbitPosting
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
section
abbrev SubsetOfSize (n i : ℕ) := ↥((univ : Finset (Fin n)).powersetCard i)
theorem subsetCount (n i : ℕ) : Fintype.card (SubsetOfSize n i)=n.choose i := by
  simp only [SubsetOfSize,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

abbrev Selection (w : Rolling.Block) (p : Census) (j r s : ℕ) :=
    SubsetOfSize p.b j × SubsetOfSize p.c r × SubsetOfSize p.d s ×
    Fin (j+(r+s)).factorial × SubsetOfSize w.departures (j+(r+s)-w.returns)
abbrev LaneTag (w : Rolling.Block) (p : Census) :=
    Σ j : Fin (p.b+1),Σ r : Fin (p.c+1),Σ s : Fin (p.d+1),Selection w p j.val r.val s.val
variable (endBlock : Bool) (w : Rolling.Block) (p z : Census)
def channel (j r s : ℕ) :=
  if Rolling.admissible w p j (r+s) ∧ Rolling.changed endBlock w p j (r+s)=z then
    (1/3:ℚ)^s * w.rank * w.marker * (1/(if endBlock then 256 else 512))^(j+(r+s)-w.returns)
  else 0

def byLabel (x : LaneTag w p) := channel endBlock w p z x.1.val x.2.1.val x.2.2.1.val

theorem channelSum (j r s : ℕ) :
    (∑ _ : Selection w p j r s,channel endBlock w p z j r s) =
    Rolling.weight p.b p.c p.d j r s * Rolling.advance endBlock w p z j (r+s) := by
  simp only [sum_const,card_univ,nsmul_eq_mul,Selection,Fintype.card_prod,subsetCount,
    Fintype.card_fin,Nat.cast_mul,channel,Rolling.weight,Rolling.advance,Rolling.localFee,Rolling.release]
  split <;> ring

theorem laneMap : (∑ x : LaneTag w p,byLabel endBlock w p z x)=Rolling.lane endBlock w p z := by
  rw [Rolling.expand]
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun s _ => ?_
  exact channelSum endBlock w p z j.val r.val s.val
#print axioms channelSum
#print axioms laneMap
end

section
private theorem listIndex {X : Type} (L : List X) (f : X → ℚ) :
    (∑ i : Fin L.length,f (L.get i))=(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change (∑ i : Fin (L.length+1),f ((a::L).get i))=_
    rw [Fin.sum_univ_succ,List.map_cons,List.sum_cons]
    exact congrArg (f a + ·) ih

variable (S : Rolling.Step) (z : Census)
abbrev EdgeTag :=
  Σ p : ↥S.source,Σ i : Fin (S.menu p.val).length,LaneTag ((S.menu p.val).get i) p.val

def edgePrice (r : EdgeTag S) :=
    byLabel S.last ((S.menu r.1.val).get r.2.1) r.1.val z r.2.2

theorem edgeMap (T : Table) :
    (∑ r : EdgeTag S,edgePrice S z r*T r.1.val)=roll S T z := by
  unfold roll
  conv_rhs => rw [←sum_attach]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_sigma]
  dsimp only [edgePrice]
  simp_rw [←sum_mul,laneMap]
  rw [mul_comm]
  exact congrArg (T p.val * ·) (listIndex (S.menu p.val) (fun w => Rolling.lane S.last w p.val z))

theorem edgePositive (r : EdgeTag S) : 0≤edgePrice S z r := by
  let w := (S.menu r.1.val).get r.2.1
  have v : w.valid := S.valid _ r.1.property w (List.get_mem _ _)
  have a : 0 ≤ w.rank := v.2.2.2.1
  have b : 0 ≤ w.marker := v.2.2.2.2
  unfold edgePrice byLabel channel
  split
  · split <;> positivity
  exact le_rfl

theorem edgeLoad (r : EdgeTag S) (h : edgePrice S z r≠0) : r.1.val.load≤z.load := by
  let w := (S.menu r.1.val).get r.2.1
  have v : w.valid := S.valid _ r.1.property w (List.get_mem _ _)
  unfold edgePrice byLabel channel at h
  split at h
  next a =>
    rw [←a.2,conservation v a.1]
    omega
  exact False.elim (h rfl)
#print axioms edgeMap
#print axioms edgePositive
#print axioms edgeLoad
end

def Trail : List Rolling.Step → Type
  | [] => Unit
  | S::L => EdgeTag S × Trail L

def trails : (L : List Rolling.Step) → Fintype (Trail L)
  | [] => inferInstanceAs (Fintype Unit)
  | S::L => letI := trails L; inferInstanceAs (Fintype (EdgeTag S × Trail L))
attribute [local instance] trails

def trailCost (T : Table) : (L : List Rolling.Step) → Census → Trail L → ℚ
  | [],z,_ => T z
  | S::L,z,r => edgePrice S z r.1 * trailCost T L r.1.1.val r.2

theorem trailSum (T : Table) (L : List Rolling.Step) (z : Census) :
    (∑ r : Trail L,trailCost T L z r)=Rolling.run L T z := by
  induction L generalizing z with
  | nil =>
    change (∑ _ : Unit,T z)=T z
    simp
  | cons S L ih =>
    change (∑ r : EdgeTag S × Trail L,
       edgePrice S z r.1*trailCost T L r.1.1.val r.2)=roll S (Rolling.run L T) z
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,ih]
    exact edgeMap S z (Rolling.run L T)

theorem trailPositive (T : Table) (ok : good T) (L : List Rolling.Step) (z : Census) (r : Trail L) :
    0≤trailCost T L z r := by
  induction L generalizing z with
  | nil => exact ok _
  | cons S L ih =>
    rw [trailCost]
    exact mul_nonneg (edgePositive _ _ _) (ih _ _)

#print axioms trailSum
#print axioms trailPositive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
