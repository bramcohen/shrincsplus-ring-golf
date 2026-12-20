import Uniform2754IncompleteGuardRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace GuardTile
open PhysicalRanks Partial
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev Bits := Bool × Bool

def pack (v : H → Tile) (r : H → Digit) : Sample H :=
  fun i => ((v i).1,(v i).2.1,(v i).2.2,r i)

def packEquiv (H : Type) : ((H → Tile) × (H → Digit)) ≃ Sample H where
  toFun z := pack z.1 z.2
  invFun z := (fun i => ((z i).1,(z i).2.1,(z i).2.2.1),fun i => (z i).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def join : Bits × Digit ≃ Column where
  toFun y := (y.1.1,y.1.2,y.2)
  invFun a := ((a.1,a.2.1),a.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype H] [DecidableEq H] in
theorem targetAvg (x : Site) (z : Sample H) :
    fraction x z = avg (fun b : Bits => avg (fun r : Digit =>
      Masks.ind (Guard (fun i => PhysicalRanks.decode i (z i)) (endOf (x,b) r)))) := by
  have e : fraction x z =
      avg (fun a => Masks.ind (Guard (fun i => PhysicalRanks.decode i (z i)) (realize x a))) := by
    unfold fraction Masks.pass avg PhysicalRanks.uniform
    rw [cardColumn,Finset.sum_div]
    exact sum_congr rfl fun a _ => by ring
  rw [e,avgCongr join.symm,avgProd]
  rfl

theorem averageHelpers (x : Site) (v : H → Tile) :
    avg (fun u => fraction x (pack v u)) =
      avg (fun b : Bits => guardMass (x,b) v) := by
  simp_rw [targetAvg]
  rw [Paired.swapAvg]
  apply congrArg avg
  funext b
  rw [Paired.swapAvg]
  rfl

def tileWeight (x : Site) (e : H → Bool) (v : H → Tile) :=
  ∏ i, side x (e i) (v i).1 / (4:ℚ)

theorem drawWeight (x : Site) (e : H → Bool) (v : H → Tile) (u : H → Digit) :
    (∏ j, draws (fun i => side x (e i)) j (pack v u j)) =
      tileWeight x e v / Fintype.card (H → Digit) := by
  unfold tileWeight draws Masks.perColumn pack
  rw [Fintype.card_fun,cardRank]
  simp only [cardColumn,prod_div_distrib,prod_const,card_univ,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_div,←mul_pow]
  norm_num

theorem joint (x : Site) (e : H → Bool) :
    (∑ v : H → Tile, tileWeight x e v * avg (fun b : Bits => guardMass (x,b) v)) =
      Partial.jointPrice e := by
  rw [←Partial.jointMoment x,←Equiv.sum_comp (packEquiv H),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  rw [←averageHelpers]
  change _ = ∑ u : H → Digit, (∏ j, draws (fun i => side x (e i)) j (pack v u j)) *
    fraction x (pack v u)
  simp_rw [drawWeight]
  rw [←mul_sum,avg]
  ring

#print axioms joint
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
