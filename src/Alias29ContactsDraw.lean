import Alias29ContactsGuardEnd
import Alias29ExternalBits
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
section
open scoped Classical
variable {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  {u : ℕ} (p : X → Path) (key : X → Fin u) (v : Word44)

theorem complete (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (auth : Authentic p key) (card : Fintype.card X = u*2^44) (hq : Fintype.card H ≤ 28)
    (x : Word44 → ℚ) (hx : ∀ w, 0 ≤ x w)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H u b (F b) (F (b+1)))
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) (x v) s i ≤ F 11 s i) :
    avg (fun a : H → X => avg (fun y : Strip H =>
      (localPrefix (paths (p ∘ a)) (stripDigits y) (fun _ _ => false)
        (guardData (p ∘ a)) x hx).bound v)) ≤
    ownerNumerator u (Fintype.card H) (F 0) / (u:ℚ)^Fintype.card H := by
  have q : Good (H:=H) p key v (terms p v (x v) (hx v)) 0 (F 0) := allBlocks hu hw (fun a => by rw [auth.1];exact (key a).isLt) hq nz price
    (lastGood p key v hu hw (hx v) last) 0 (by decide)
  have z := ownerSum p key v _ hu auth q
  simp_rw [←tie p v _ x hx]
  rw [avg,Fintype.card_fun,card,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,←pow_mul]
  refine (div_le_div_of_nonneg_right z (by positivity)).trans_eq ?_
  rw [mul_comm ((2:ℚ)^_),mul_div_mul_right _ _ (by positivity)]
#print axioms complete
end

open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3)
abbrev Core := Fin (Event.width k) × Bits 44
theorem coreSize : Fintype.card (Core k) = Event.width k * 2^44 := by
  simp [Core,Bits]
theorem widthOK : Width (Event.width k) := by unfold Width;fin_cases k <;> decide +kernel

def routeOf (x : Core k) : Path :=
  let o : Site := ⟨x.1.val,lt_of_lt_of_le x.1.isLt ((Event.limits k).2.trans (by decide))⟩
  let d := fun j => if h : j < 44 then x.2 ⟨j,h⟩ else false
  let s := Nat.rec (motive := fun _ => Site) o (fun j y => step y (d j))
  ⟨s,d,fun _ => rfl⟩
theorem canonical : Authentic (routeOf k) Prod.fst := by
  refine ⟨fun _ => rfl,fun x y a b => Prod.ext a ?_⟩
  funext i
  simpa only [routeOf,dif_pos i.isLt] using b i.val i.isLt

def sample (x : Ticket) : Core k × Vector11 × Column × Event.Other k :=
  ((Event.owner k x,fun i => Event.turn x i.val),(Paths.splitRanks x.2).1,
   (Event.turn x 44,Event.turn x 45,rankEquiv.symm (Paths.splitRanks x.2).2),
   (Event.rootBits k x.1.1).2)
theorem sampleInj : Function.Injective (sample k) := by
  intro x y e
  simp only [sample,Prod.mk.injEq] at e
  rcases e with ⟨⟨h,t⟩,r,⟨u,v,d⟩,p⟩
  refine Prod.ext (Prod.ext ((Event.rootBits k).injective (Prod.ext h p)) ?_)
    (Paths.splitRanks.injective (Prod.ext r (rankEquiv.symm.injective d)))
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i < 46
  · rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
    change Event.turn x i = Event.turn y i
    rcases (show i < 44 ∨ i = 44 ∨ i = 45 by omega) with a|rfl|rfl
    · exact congrFun t ⟨i,a⟩
    · exact u
    · exact v
  have a := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 46 ≤ i)
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.1.2.isLt a),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.1.2.isLt a)]

def draw : Ticket ≃ Core k × Vector11 × Column × Event.Other k :=
  Equiv.ofBijective (sample k) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨sampleInj k,by
    have r := Fintype.card_congr Paths.splitRanks
    have t := Fintype.card_congr (Event.rootBits k)
    have h := Fintype.card_congr rankEquiv
    simp only [Fintype.card_prod,Fintype.card_fin] at r t h
    simp only [Core,Bits,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fun,
      _root_.Alias29.Digest.Ticket,_root_.Alias29.Digest.Route,_root_.Alias29.Digest.Ranks]
    rw [r,t,h]
    generalize Fintype.card Vector11 = c
    ring⟩)

theorem sameDir (x : Ticket) (j : ℕ) (h : j < 44) :
    (routeOf k (draw k x).1).dir j = Event.turn x j := by
  simp only [routeOf,dif_pos h]
  rfl
theorem drawSite (x : Ticket) (j : ℕ) (h : j ≤ 44) :
    (routeOf k (draw k x).1).site j = (Event.path k x).site j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Path.follows,Path.follows,ih (by omega),sameDir k x j h];rfl

theorem sameEnd (x : Ticket) :
    realize ((routeOf k (draw k x).1).site 44) (draw k x).2.2.1 = Event.terminal k x := by
  rw [drawSite k x 44 le_rfl]
  rfl
#print axioms draw
#print axioms sameEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry
