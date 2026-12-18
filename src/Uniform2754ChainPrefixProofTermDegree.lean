import Uniform2754ChainPrefixProofProfileInt
import Uniform2754ChainPrefixProofPackedTo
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


open _root_.Alias29.CDF PackedTo

theorem boothDegree (b : Fin 11) (c u : ℕ) (f : Bits 4) (l : Role) (g : Status)
    (p : Option Bool) (t : Quad) : PackedTo 1 (shortBooth b c u f l g p t) := by
  let L := offers g u b.val f l
  let F (j : Fin L.length) (X : ℕ) := shortField b c g p t X (L.get j)
  have e : shortBooth b c u f l g p t = fun x => ∑ j, F j x := by
    funext x
    have v : (List.ofFn L.get).map (shortField b c g p t x) = L.map (shortField b c g p t x) :=
      by rw [List.ofFn_get]
    rw [shortBooth,←v,List.map_ofFn,List.sum_ofFn];rfl
  rw [e]
  apply addUp
  intro j
  unfold F shortField stayNum
  split
  · simpa using atom (mass16 c g p (L.get j) * oneCount b.val (L.get j) t) 1 le_rfl
  exact PackedTo.const _ _

theorem shortDegreeBound (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask)
    (f : Bits 4) (t : Quad) :
    PackedTo (populationSize k p) (shortTerm b c u k p m f t) := by
  by_cases h : fees p m = 0
  · have e : shortTerm b c u k p m f t = fun _ => 0 := by funext x;simp [shortTerm,h]
    rw [e]; exact PackedTo.const _ _
  let B := shortBooth b c u f
  let r := room (Paired.hue (m:=m)) p
  have hp := PackedTo.factors univ (fun a => fun X => B none .pending (some a) t X ^ r a)
    (fun a => 1*r a) (fun a => (boothDegree ..).power _)
  have hq := PackedTo.factors univ
    (fun y : ↥m × Bool => B (some (y.1.val,y.2)) .pending (some (Paired.hue y)) t)
    (fun _ => 1) (fun _ => boothDegree ..)
  have ht := (PackedTo.const (fees p m) 0).mul
    ((((boothDegree b c u f none .centered none t).power k).mul hp).mul hq)
  simp only [one_mul,zero_add,sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,smul_eq_mul,mul_one,Nat.mul_comm m.card 2] at ht
  rw [←slots k p m h]
  exact ht

#print axioms shortDegreeBound
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
