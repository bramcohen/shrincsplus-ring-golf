import Uniform2754OrderedStartCompare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



def goalSeed (B : ℕ) (t : Tape) : Seed := (backward t B (siteAt 0),t)

theorem liftRelative {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (R : Finset (Fin n))

    (F : Tape → (Fin n → Seed) → ℚ) (nn : ∀ t v, 0 ≤ F t v)
    (same : ∀ t t' v v', remaining s t = remaining s t' →
      readKey s R ((goal (j+1) t).site s) v = readKey s R ((goal (j+1) t').site s) v' →
      F t v = F t' v') :
    (∑ t ∈ D, ∑ v ∈ Fintype.piFinset S, F t v) ≤
      jointRate k s j P H w xs R *
      ∑ t : Tape, ∑ v ∈ Fintype.piFinset (Density.expand S R), F t v := by
  let z := fun t => (goal (j+1) t).site s
  let tape := fun a : Tail s => Density.assemble (s:=s) (0,a) (fun _ => false)
  let vec := fun a (r : Relative s R) i =>
    Density.restore (shiftKey (z (tape a)) (extendKey R r i)) (fun _ => false)
  let G := fun a r => F (tape a) (vec a r)
  have eq (t : Tape) (v : Fin n → Seed) :
      F t v = G (remaining s t) (readKey s R (z t) v) := by
    apply same
    · exact (congrArg Prod.snd (Density.keyRestore (s:=s) (0,remaining s t)
        (fun _ => false))).symm
    funext i
    simp only [vec,readKey,extendKey,dif_pos i.property,Density.keyRestore,shiftKey,z,
      add_sub_cancel_left]
  have rep : ∀ r ∈ D.image (goalSeed (j+1)), represented k (j+1) s y P r := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    exact reprU t ht
  have h := compareRelative w e hj lo hi target past rep reprS R z G (fun _ _ => nn _ _)
  rw [sum_image (fun _ _ _ _ h => congrArg Prod.snd h)] at h
  simp_rw [eq]
  exact h

def tailsOf (s : ℕ) (D : Finset Tape) : Finset Tape :=
  univ.filter fun t => remaining s t ∈ D.image (remaining s)

theorem liftTails {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (R : Finset (Fin n))

    (F : Tape → (Fin n → Seed) → ℚ) (nn : ∀ t v, 0 ≤ F t v)
    (same : ∀ t t' v v', remaining s t = remaining s t' →
      readKey s R ((goal (j+1) t).site s) v = readKey s R ((goal (j+1) t').site s) v' →
      F t v = F t' v') :
    (∑ t ∈ D, ∑ v ∈ Fintype.piFinset S, F t v) ≤
      jointRate k s j P H w xs R *
      ∑ t ∈ tailsOf s D, ∑ v ∈ Fintype.piFinset (Density.expand S R), F t v := by
  let ok := fun t => remaining s t ∈ D.image (remaining s)
  let W := fun t v => if ok t then F t v else 0
  have wnn (t v) : 0 ≤ W t v := by unfold W; split <;> first | exact nn _ _ | exact le_rfl
  have inv (t t' : Tape) (v v' : Fin n → Seed) (ht : remaining s t = remaining s t')
      (hv : readKey s R ((goal (j+1) t).site s) v = readKey s R ((goal (j+1) t').site s) v') :
      W t v = W t' v' := by
    simp only [W,ok,ht,same t t' v v' ht hv]
  have m := liftRelative w e hj lo hi target past reprU reprS R W wnn inv
  have reduce (t) (A : Finset (Fin n → Seed)) :
      (∑ v ∈ A, W t v) = if ok t then ∑ v ∈ A, F t v else 0 := by
    by_cases h : ok t <;> simp [W,h]
  simp_rw [reduce] at m
  rw [tailsOf,sum_filter]
  refine le_trans (le_of_eq ?_) m
  exact sum_congr rfl fun t h => (if_pos (show ok t from mem_image_of_mem _ h)).symm

#print axioms Seeds.liftTails
#print axioms Seeds.liftRelative
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
