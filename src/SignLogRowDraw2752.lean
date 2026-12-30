import SignLogRowInput2752
import SignLogRowRegions2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf
open Alias29.U2752.OfferClass
open Alias29.U2752.MaskClasses
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Uniform2752.KeyTreeSep
open Uniform2752.Reuse.Mask (DrawSplit)
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

abbrev Payload := Fin 4 → BitVec 64

def payload : Fin (2^256) ≃ Payload :=
  Fintype.equivOfCardEq (by
    let e : BitVec 64 ≃ Fin (2^64) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
    unfold Payload
    rw [Fintype.card_fun,Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    decide +kernel)

theorem packet_inj (l b c : ℕ) : Function.Injective (packet l b c) := by
  have read (x : Payload) (i : Fin 4) :
      unpackWord (packet l b c x).2 (i.val + 2) = x i := by
    unfold packet
    rw [query_word 1 (by decide) _ (by omega)]
    fin_cases i <;> rfl
  intro x y e
  funext i
  exact (read x i).symm.trans ((congrArg (fun q : Query => unpackWord q.2 (i.val+2)) e).trans
    (read y i))

variable {D : Finset Query} {p : Digest.Place} {i : Fin 4} {b c : ℕ}

structure Header (D : Finset Query) (i : Fin 4) (p : Digest.Place) (b c : ℕ) : Prop where
  leaf : b < 2^52
  parent : c < 2^64
  addr : judgeAddr2752 ⟨i.val,b,c⟩ = some (addr i.val p)
  inside : ∀ x, packet i.val b c x ∈ D

theorem Header.member (h : Header D i p b c) (x : Payload) :
    (⟨packet i.val b c x,h.inside x⟩ : D) ∈ R D i.val p := by
  refine ⟨by omega,?_,?_⟩
  · change row2752 (packet i.val b c x) = _
    rw [row2752,classify_packet i.isLt h.leaf,kindRow,offerAddr2752,
      offerOf_packet i.isLt h.leaf h.parent]
    change (judgeAddr2752 ⟨i.val,b,c⟩).orElse _ = _
    rw [h.addr]
    rfl
  · intro key
    have tag : KeyTag (packet i.val b c x) := key.1
    unfold KeyTag packet at tag
    rw [query_word 1 (by decide) _ (by decide),word0_toNat i.isLt h.leaf] at tag
    omega

def Header.draw (h : Header D i p b c) : Fin (2^256) ↪ R D i.val p where
  toFun t := ⟨⟨_,h.inside (payload t)⟩,h.member (payload t)⟩
  inj' := by
    intro t u e
    exact payload.injective (packet_inj i.val b c (congrArg (fun z : R D i.val p =>
      z.val.val) e))

def drawSplit {J : Type} [Fintype J] (f : Fin (2^256) ↪ J) : DrawSplit J where
  N := {j // j ∉ Set.range f}
  cells := (Equiv.sumCompl (fun j => j ∈ Set.range f)).symm.trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _)
      (Equiv.ofInjective f f.injective).symm))

theorem draw_read {J : Type} [Fintype J] (f : Fin (2^256) ↪ J) (v : J → Ans)
    (t : Fin (2^256)) : BitVec.ofFin (((drawSplit f).equiv v).2 t) = v (f t) := rfl


open Uniform2752.Reuse.Mask (treeAddr)
open Uniform2752.Digest (Place)
def digit (p : Place) (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => p.1.val
  | 1 => p.2.1.val
  | 2 => p.2.2.1.val
  | _ => p.2.2.2.val

def upperDigits (p : Place) (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)
  | 1 => p.2.2.1.val + 512 * p.2.2.2.val
  | 2 => p.2.2.2.val
  | _ => 0

theorem digit_bound (p : Place) (i : Fin 4) : digit p i < 2^52 := by
  fin_cases i <;> simp [digit] <;> omega

theorem upper_bound (p : Place) (i : Fin 4) : upperDigits p i < 2^64 := by
  fin_cases i <;> simp [upperDigits] <;> omega

theorem decode (p : Place) (i : Fin 4) :
    judgeAddr2752 ⟨i.val,digit p i,upperDigits p i⟩ = some (addr i.val p) := by
  rcases p with ⟨a,b,c,d⟩
  fin_cases i <;>
    norm_num [digit,upperDigits,judgeAddr2752,posAddr,judgeAddr,treeAddr,addr,Fin.ext_iff] <;>
    omega

theorem header {D : Finset Query} {i : Fin 4} {p : Place}
    (mem : ∀ x, packet i.val (digit p i) (upperDigits p i) x ∈ D) :
    Header D i p (digit p i) (upperDigits p i) :=
  ⟨digit_bound p i,upper_bound p i,decode p i,mem⟩


def Header.site (h : Header D i p b c) (x : Payload) : R D i.val p :=
  h.draw (payload.symm x)

theorem Header.site_val (h : Header D i p b c) (x : Payload) :
    (h.site x).val.val = Alias29.U2752.OfferClass.packet i.val b c x := by
  change Alias29.U2752.OfferClass.packet i.val b c (payload (payload.symm x)) = _
  rw [Equiv.apply_symm_apply]

open RiscvZkvm.Rv64 Alias29.Contest Alias29.Contest.SaltWire
theorem Header.off (h : Header D i p b c) (s : MachineState) (x : Payload) :
    packet i.val b c x ∉ Set.range (message s) := by
  rintro ⟨r,e⟩
  have eq := congrArg (fun q : Query => (unpackWord q.2 0).toNat) e
  change (unpackWord (message s r).2 0).toNat = (unpackWord (packet i.val b c x).2 0).toNat at eq
  unfold message SaltWire.block packet at eq
  rw [query_word 1 (by decide) _ (by decide),query_word 1 (by decide) _ (by decide),
    word0_toNat i.isLt h.leaf] at eq
  change 3 = _ at eq
  omega

theorem extend_read (u : D → Ans) (j : D) : extend D ∅ u j.val = u j := by
  simp [extend,j.property]

theorem Header.read (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (v : R D i.val p → Ans) (tape : Fin (2^25) → Ans)
    (x : Payload) :
    Refresh.prefixHash s n ((place (R D i.val p)).install u v,tape)
      (packet i.val b c x) = v (h.site x) := by
  let z : RetryPrefix.Env D (2^25) := ((place (R D i.val p)).install u v,tape)
  rw [(Refresh.prefix_visible (by decide) s n z).outside _ (h.off s x),← h.site_val x]
  exact (extend_read z.1 (h.site x).val).trans ((place (R D i.val p)).fresh u v (h.site x))

end
end Uniform2752.GiveUp.LogRows
