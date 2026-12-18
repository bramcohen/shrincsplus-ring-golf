import Uniform2754HighLoadCarrierRolled
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

/-! The `accept` hypothesis of the rolled carrier certificate, reduced to a finite menu.

`Colors.accepts g q f d M S` asks, at every lane labeling `z` and source census `p`, that the
lanes of any finite set of live strips at `p` sum to at most `entry S p (census z)`.

`lane e w p z` reads the block `w` only through its six counting fields (its *shape*) and the
scalar `w.rank*w.marker` (its *mass*), and it is linear in the mass (`laneScale`). So the test
splits in two:

* a physical part, `Supplies g q f d M Φ`: every live source census is listed in the finite
  table `Φ`, and for each shape the live strips of that shape at that census carry total mass at
  most the mass listed in `Φ`. This is a property of the legs, the policies `M` and `g`, and it
  does not mention any step.
* a numerical part, `covers d Φ S`: `S.last` is the date flag, every listed census is a source of
  `S`, and for each listed row the menu of `S` carries at least the listed mass at that shape.
  This is a finite, decidable comparison of lists of rationals.

`acceptsOf` derives `Colors.accepts` from the two parts. `accept_of_menu` derives the carrier's
`accept` hypothesis from "`L d` is in `menu d`", the per-entry check `covers`, and the supply.
`Supply.step` is the canonical one-entry menu, and `stepCovers` proves its check outright, so
`paidSupply` leaves only the physical supply open. -/

namespace Coins.Account.CarrierAccept
open Rolling Colors CarrierPaid CarrierRolled

/-- The six counting fields of a block: `k`, `fresh`, `survivors`, `marks`, `early`, `returns`. -/
abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def shapeOf (w : Rolling.Block) : Shape :=
  (w.k,w.fresh,w.survivors,w.marks,w.early,w.returns)

def massOf (w : Rolling.Block) : ℚ := w.rank*w.marker

/-- The block of a shape with rank and marker 1. -/
def unitOf (σ : Shape) : Rolling.Block :=
  ⟨σ.1,σ.2.1,σ.2.2.1,σ.2.2.2.1,σ.2.2.2.2.1,σ.2.2.2.2.2,1,1⟩

/-- `lane` is the mass times the lane of the unit block of the same shape. -/
theorem laneScale (e : Bool) (w : Rolling.Block) (p z : Census) :
    Rolling.lane e w p z = massOf w * Rolling.lane e (unitOf (shapeOf w)) p z := by
  unfold Rolling.lane
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have h : Rolling.advance e w p z j l =
      massOf w * Rolling.advance e (unitOf (shapeOf w)) p z j l := by
    by_cases c : Rolling.admissible w p j l ∧ Rolling.changed e w p j l=z
    · have c' : Rolling.admissible (unitOf (shapeOf w)) p j l ∧
          Rolling.changed e (unitOf (shapeOf w)) p j l=z := c
      rw [Rolling.advance,if_pos c,Rolling.advance,if_pos c']
      show w.rank*w.marker*Rolling.release e w (j+l-w.returns) =
        w.rank*w.marker*(1*1*Rolling.release e w (j+l-w.returns))
      ring
    · have c' : ¬(Rolling.admissible (unitOf (shapeOf w)) p j l ∧
          Rolling.changed e (unitOf (shapeOf w)) p j l=z) := c
      rw [Rolling.advance,if_neg c,Rolling.advance,if_neg c',mul_zero]
  rw [h]
  ring

/-- Total mass at shape `σ` of a list of menu blocks. -/
def menuMass : List Rolling.Block → Shape → ℚ
  | [],_ => 0
  | w::ws,σ => (if shapeOf w=σ then massOf w else 0) + menuMass ws σ

/-- Total listed mass at shape `σ` of a list of supply rows. -/
def rowMass : List (Shape × ℚ) → Shape → ℚ
  | [],_ => 0
  | r::rs,σ => (if r.1=σ then r.2 else 0) + rowMass rs σ

theorem menuMassNN {ws : List Rolling.Block} (h : ∀ w∈ws,0 ≤ massOf w) (σ : Shape) :
    0 ≤ menuMass ws σ := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih =>
    refine add_nonneg ?_ (ih fun v m => h v (List.mem_cons_of_mem _ m))
    split
    · exact h w List.mem_cons_self
    · exact le_rfl

theorem rowMassZero {rs : List (Shape × ℚ)} {σ : Shape} (h : ∀ r∈rs,r.1≠σ) :
    rowMass rs σ=0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [rowMass,if_neg (h r List.mem_cons_self),ih fun v m => h v (List.mem_cons_of_mem _ m),
      zero_add]

/-- The menu side of the shape split: weighted shape masses are the lanes of the menu blocks
whose shapes are in `A`. -/
theorem menuSplit (e : Bool) (p z : Census) (A : Finset Shape) (ws : List Rolling.Block) :
    (∑ σ∈A,Rolling.lane e (unitOf σ) p z * menuMass ws σ) =
      ((ws.filter fun w => decide (shapeOf w∈A)).map fun w => Rolling.lane e w p z).sum := by
  induction ws with
  | nil => simp [menuMass]
  | cons w ws ih =>
    have split : (∑ σ∈A,Rolling.lane e (unitOf σ) p z * menuMass (w::ws) σ) =
        (if shapeOf w∈A then Rolling.lane e (unitOf (shapeOf w)) p z * massOf w else 0) +
          ∑ σ∈A,Rolling.lane e (unitOf σ) p z * menuMass ws σ := by
      simp only [menuMass,mul_add,sum_add_distrib,mul_ite,mul_zero]
      rw [sum_ite_eq]
    rw [split,ih]
    by_cases m : shapeOf w∈A
    · rw [if_pos m,List.filter_cons_of_pos (by simpa using m),List.map_cons,List.sum_cons,
        laneScale e w,mul_comm]
    · rw [if_neg m,List.filter_cons_of_neg (by simpa using m),zero_add]

/-- A finite supply table: the live source censuses and, at each, the listed mass by shape. -/
structure Supply where
  source : List Census
  rows : Census → List (Shape × ℚ)
  valid : ∀ p∈source,∀ r∈rows p,(unitOf r.1).valid ∧ 0 ≤ r.2

/-- **Physical part (open).** At date `d`, every live source census is listed in `Φ`, and the
live strips of each shape carry at most the listed mass. -/
def Supplies {n : ℕ} (g q f d : ℕ) (M : Policies) (Φ : Supply) : Prop :=
  ∀ z : Lanes n,∀ p : Census,∀ U : Finset Colors.Strip,
    (∀ t∈U,∃ y : Anonymous,y.live g q f d M z ∧ y.P=p ∧ y.strip=t) → U.Nonempty →
    p∈Φ.source ∧ ∀ σ : Shape,
      (∑ t∈U.filter (fun t => shapeOf t.block=σ),massOf t.block) ≤ rowMass (Φ.rows p) σ

/-- **Numerical part (decidable).** The step `S` covers the supply table `Φ` at date `d`. -/
def covers (d : ℕ) (Φ : Supply) (S : Rolling.Step) : Prop :=
  S.last=decide (d=32) ∧ (∀ p∈Φ.source,p∈S.source) ∧
    ∀ p∈Φ.source,∀ r∈Φ.rows p,rowMass (Φ.rows p) r.1 ≤ menuMass (S.menu p) r.1

instance (d : ℕ) (Φ : Supply) (S : Rolling.Step) : Decidable (covers d Φ S) := by
  unfold covers
  infer_instance

/-- The physical supply and the numerical cover give `Colors.accepts`. -/
theorem acceptsOf {n g q f d : ℕ} {M : Policies} {Φ : Supply} {S : Rolling.Step}
    (sup : Supplies (n:=n) g q f d M Φ) (c : covers d Φ S) :
    Colors.accepts (n:=n) g q f d M S := by
  intro z p U live ne
  obtain ⟨mem,bound⟩ := sup z p U live ne
  have pS : p∈S.source := c.2.1 p mem
  refine ⟨pS,?_⟩
  let A := U.image fun t : Colors.Strip => shapeOf t.block
  have unitNN (σ) (hσ : σ∈A) : 0 ≤ Rolling.lane (decide (d=32)) (unitOf σ) p (census z) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hσ
    obtain ⟨y,hy,-,rfl⟩ := live t ht
    have v := (part_eq hy).1
    exact Rolling.laneNN _ (w:=unitOf (shapeOf y.strip.block))
      ⟨v.1,v.2.1,v.2.2.1,zero_le_one,zero_le_one⟩ _ _
  have massNN : ∀ w∈S.menu p,0 ≤ massOf w := fun w m =>
    mul_nonneg (S.valid p pS w m).2.2.2.1 (S.valid p pS w m).2.2.2.2
  have rowLe (σ : Shape) : rowMass (Φ.rows p) σ ≤ menuMass (S.menu p) σ := by
    by_cases h : ∃ r∈Φ.rows p,r.1=σ
    · obtain ⟨r,hr,rfl⟩ := h
      exact c.2.2 p mem r hr
    · push Not at h
      rw [rowMassZero h]
      exact menuMassNN massNN σ
  have entryEq : Rolling.entry S p (census z) =
      ((S.menu p).map fun w => Rolling.lane (decide (d=32)) w p (census z)).sum := by
    rw [Rolling.entry,c.1]
  calc (∑ t∈U,Rolling.lane (decide (d=32)) t.block p (census z))
      = ∑ σ∈A,∑ t∈U.filter (fun t => shapeOf t.block=σ),
          Rolling.lane (decide (d=32)) t.block p (census z) :=
        (sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem _ ht) _).symm
    _ = ∑ σ∈A,Rolling.lane (decide (d=32)) (unitOf σ) p (census z) *
          ∑ t∈U.filter (fun t => shapeOf t.block=σ),massOf t.block := by
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        rw [laneScale,(mem_filter.mp ht).2,mul_comm]
    _ ≤ ∑ σ∈A,Rolling.lane (decide (d=32)) (unitOf σ) p (census z) * rowMass (Φ.rows p) σ :=
        sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (bound σ) (unitNN σ hσ)
    _ ≤ ∑ σ∈A,Rolling.lane (decide (d=32)) (unitOf σ) p (census z) * menuMass (S.menu p) σ :=
        sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (rowLe σ) (unitNN σ hσ)
    _ = (((S.menu p).filter fun w => decide (shapeOf w∈A)).map
          fun w => Rolling.lane (decide (d=32)) w p (census z)).sum :=
        menuSplit _ _ _ A _
    _ ≤ Rolling.entry S p (census z) := by
        rw [entryEq]
        refine ((List.filter_sublist).map _).sum_le_sum ?_
        intro x hx
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
        exact Rolling.laneNN _ (S.valid p pS w hw) _ _

/-- **The reduction.** If every rolling step `L d` is taken from the finite menu `menu d`, every
entry of that menu covers the date's supply table, and the supply tables hold physically, then
the carrier's `accept` hypothesis holds on the dates `bs`. -/
theorem accept_of_menu {n g q f : ℕ} {M : Policies} {bs : List ℕ} {L : ℕ → Rolling.Step}
    (menu : ℕ → List Rolling.Step) (Φ : ℕ → Supply)
    (pick : ∀ d∈bs,L d∈menu d)
    (check : ∀ d∈bs,∀ S∈menu d,covers d (Φ d) S)
    (supply : ∀ d∈bs,Supplies (n:=n) g q f d M (Φ d)) :
    ∀ d∈bs,Colors.accepts (n:=n) g q f d M (L d) :=
  fun d m => acceptsOf (supply d m) (check d m _ (pick d m))

/-- The block of a supply row: its shape, rank 1, and marker the listed mass. -/
def rowBlock (r : Shape × ℚ) : Rolling.Block := {unitOf r.1 with marker:=r.2}

/-- The canonical step of a supply table at date `d`. -/
def Supply.step (Φ : Supply) (d : ℕ) : Rolling.Step where
  last := decide (d=32)
  source := Φ.source.toFinset
  menu p := (Φ.rows p).map rowBlock
  valid := by
    intro p hp w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    have v := Φ.valid p (List.mem_toFinset.mp hp) r hr
    exact ⟨v.1.1,v.1.2.1,v.1.2.2.1,zero_le_one,v.2⟩

/-- The canonical one-entry menu. -/
def canonicalMenu (Φ : ℕ → Supply) (d : ℕ) : List Rolling.Step := [(Φ d).step d]

theorem rowBlockMass (rs : List (Shape × ℚ)) (σ : Shape) :
    menuMass (rs.map rowBlock) σ = rowMass rs σ := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,menuMass,rowMass,ih]
    show (if r.1=σ then 1*r.2 else 0) + _ = _
    rw [one_mul]

/-- The per-entry check of the canonical menu, proved. -/
theorem stepCovers (Φ : Supply) (d : ℕ) : covers d Φ (Φ.step d) :=
  ⟨rfl,fun _ m => List.mem_toFinset.mpr m,
    fun p _ r _ => le_of_eq (rowBlockMass (Φ.rows p) r.1).symm⟩

theorem canonicalCovers (Φ : ℕ → Supply) (d : ℕ) :
    ∀ S∈canonicalMenu Φ d,covers d (Φ d) S := by
  intro S m
  rw [canonicalMenu,List.mem_singleton] at m
  subst m
  exact stepCovers (Φ d) d

/-- `paidRolled` with `accept` replaced by a finite menu, its per-entry checks and the supply. -/
theorem paidMenu {p : ℕ} {J : Type} {L : ℕ → Rolling.Step} {s q f : ℕ}
    (S : J → Fin p → Finset Seed) (D : J → Finset (Teams p)) (H : J → Fin p → Bool)
    (C : J → Tape → Fin p → Account) (B : J → ℕ)
    (h : ∀ i,B i ≤ 44) (h4 : s%4=0) (hs : s ≤ 36) (hq : p ≤ q) (vr : Wave.valid q f)
    (ok : ∀ i l,stable (S i l))
    (initial : ∀ i t l,ready (goal (B i) t) s (S i l) (C i t l))
    (hot : ∀ i t l,(C i t l).hot=H i l)
    (g : ℕ) (M : Policies)
    (menu : ℕ → List Rolling.Step) (Φ : ℕ → Supply)
    (pick : ∀ d∈datesFrom s,L d∈menu d)
    (check : ∀ d∈datesFrom s,∀ S∈menu d,covers d (Φ d) S)
    (supply : ∀ d∈datesFrom s,Supplies (n:=p) g q f d M (Φ d)) (i : J) :
    wholeMean (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s (B i) q f (datesFrom s) (H i) z)) ≤
      rateOf (S i) (C i) (H i) s (rolled L) :=
  paidRolled S D H C B h h4 hs hq vr ok initial hot g M
    (accept_of_menu menu Φ pick check supply) i

/-- With the canonical steps only the physical supply remains. -/
theorem paidSupply {p : ℕ} {J : Type} {s q f : ℕ}
    (S : J → Fin p → Finset Seed) (D : J → Finset (Teams p)) (H : J → Fin p → Bool)
    (C : J → Tape → Fin p → Account) (B : J → ℕ)
    (h : ∀ i,B i ≤ 44) (h4 : s%4=0) (hs : s ≤ 36) (hq : p ≤ q) (vr : Wave.valid q f)
    (ok : ∀ i l,stable (S i l))
    (initial : ∀ i t l,ready (goal (B i) t) s (S i l) (C i t l))
    (hot : ∀ i t l,(C i t l).hot=H i l)
    (g : ℕ) (M : Policies) (Φ : ℕ → Supply)
    (supply : ∀ d∈datesFrom s,Supplies (n:=p) g q f d M (Φ d)) (i : J) :
    wholeMean (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s (B i) q f (datesFrom s) (H i) z)) ≤
      rateOf (S i) (C i) (H i) s (rolled fun d => (Φ d).step d) :=
  paidMenu S D H C B h h4 hs hq vr ok initial hot g M (canonicalMenu Φ) Φ
    (fun _ _ => List.mem_singleton_self _) (fun d _ => canonicalCovers Φ d) supply i

/-- The per-entry check is decidable by evaluation; a two-row toy table at date 32. -/
def toySupply : Supply where
  source := [⟨1,0,1,0,0⟩]
  rows _ := [((1,0,1,0,0,0),1/2),((1,0,1,0,0,0),1/3)]
  valid := by
    intro p _ r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;>
      exact ⟨⟨by decide,by decide,by decide,zero_le_one,zero_le_one⟩,by norm_num⟩

example : covers 32 toySupply (toySupply.step 32) := by decide +kernel

#print axioms laneScale
#print axioms menuSplit
#print axioms acceptsOf
#print axioms accept_of_menu
#print axioms stepCovers
#print axioms paidMenu
#print axioms paidSupply
end Coins.Account.CarrierAccept
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
