import Uniform2754ChainPrefixProofPower
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


def legal : Run → Bool
  | .dark => true
  | .initial j => decide (j ≤ 4)
  | .joins i j => decide (i < j ∧ j ≤ 4)
  | .visit i | .send i => decide (i < 4)

theorem offeredValid (g : Status) (u b : ℕ) (f : Bits 4) (l : Role)
    (q : Choice) (h : q ∈ offers g u b f l) : q.run.valid := by
  have root : (rootRuns.map Choice.plain).all (fun r => legal r.run) = true := by decide +kernel
  have active : ∀ j : Fin 5, (exits j.val).all (fun r => legal r.run) = true := by decide +kernel
  have special : ∀ i : Fin 4, ∀ a o : Bool,
      (Choice.reserved i.val o a).all (fun r => legal r.run) = true := by decide +kernel
  have ok : (offers g u b f l).all (fun r => legal r.run) = true := by
    cases l with
    | none =>
      rw [offers,Paired.menu]
      split
      · exact root
      exact active ⟨starts u b,by unfold starts;split_ifs <;> decide⟩
    | some x =>
      obtain ⟨i,o⟩ := x
      rw [offers]
      split
      · rfl
      exact special i (f i) o
  have v : legal q.run = true := List.all_eq_true.mp ok q h
  revert v
  cases q.run <;> simp [legal,Run.valid]

open _root_.Alias29.CDF

def shortField (b : Fin 11) (c : ℕ) (g : Status) (p : Option Bool) (t : Quad)
    (R : ℕ) (q : Choice) := mass16 c g p q * oneCount b.val q t * stayNum q R

def shortBooth (b : Fin 11) (c u : ℕ) (f : Bits 4) (l : Role) (g : Status)
    (p : Option Bool) (t : Quad) (R : ℕ) :=
  ((offers g u b.val f l).map (shortField b c g p t R)).sum

theorem shortBoothEq (b : Fin 11) (c u : ℕ) (f : Bits 4) (l : Role) (g : Status)
    (p : Option Bool) (a : Fin (radix b.val)) (x : Masks.Mask) (R : ℕ) :
    Single.single u b.val f l g p c (fun r => stripAt b c r a x * singleStay r R) =
    (shortBooth b c u f l g p (testRank b.val a (fun i => decide (i.val ≤ c) && x i)) R : ℚ)
      / (16 * radix b.val) := by
  let L := offers g u b.val f l
  let T := shortField b c g p (testRank b.val a (fun i => decide (i.val ≤ c) && x i)) R
  have e : (L.map T).sum = ∑ j : Fin L.length, T (L.get j) := by
    have v : (List.ofFn L.get).map T = L.map T := by rw [List.ofFn_get]
    rw [←v,List.map_ofFn,List.sum_ofFn];rfl
  rw [Single.single,shortBooth,e,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro j _
  have ok := offeredValid g u b.val f l _ (L.get_mem j)
  dsimp only [T,L,shortField]
  rw [measured,stripCount _ _ _ _ _ ok,Nat.cast_mul,Nat.cast_mul]
  simp only [stayNum,Nat.cast_ite,Nat.cast_one,singleStay,div_eq_mul_inv,mul_inv]
  ring

#print axioms shortBoothEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
