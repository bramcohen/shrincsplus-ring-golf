import VerifierOwnerPath
import VerifierOwnerPayload
import VerifierRing2752

/-! Recover the owner position, index and path limit from the original
digest layout. Only metadata words in [4320,4400) must survive from the
entry to unpack. -/
namespace Alias29.U2752.Verifier.OwnerRoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open Uniform2752.Digest (Accepted)
open RingDigits (positions routeOf)
open Alias29.Images.Fields (height)
open Uniform2754.Calls.Wire (Root)

def depth (a : Accepted) := height (positions a).2.1.val (positions a).2.2.2.val

theorem depth_eq (a : Accepted) :
    depth a = 4 + Locate.profileOf a % 2 + Locate.profileOf a / 2 := by
  let c := (positions a).2.1.val
  let r := (positions a).2.2.2.val
  have profile : Locate.profileOf a = (if c < 960 then 0 else 1) + (if r < 312 then 0 else 2) := rfl
  rw [profile]
  change height c r = _
  by_cases hc : c < 960 <;> by_cases hr : r < 312 <;> simp [height,hc,hr]

def site (a : Accepted) : Fin 64 :=
  ⟨(routeOf a).1.val % 2^depth a, by
    apply Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    unfold depth height
    split_ifs <;> decide⟩

def location (a : Accepted) : Fin (2^48) :=
  let p := positions a
  ⟨p.1.val + p.2.1.val*2^9 + p.2.2.1.val*2^19 + p.2.2.2.val*2^28, by omega⟩

structure Route (s : MachineState) (a : Accepted) : Prop where
  position : s.getMem 4320 = BitVec.ofNat 64 (location a).val
  tail : s.getMem 4360 = BitVec.ofNat 64 (routeOf a).2.val
  index : s.getMem 4368 = BitVec.ofNat 64 (site a).val
  levels : s.getMem 4376 = BitVec.ofNat 64 (depth a)
  profile : s.getMem 4392 = BitVec.ofNat 64 (Locate.profileOf a)

variable {s t u : MachineState} {a : Accepted}

theorem Route.of_unpack (e : RingDigits.AtUnpack s t a) : Route t a := by
  refine ⟨?_,e.header 4360 (by decide),e.header 4368 (by decide),e.header 4376 (by decide),e.profile⟩
  rw [e.header 4320 (by decide)]
  let p := positions a
  change BitVec.ofNat 64 p.1.val ||| (BitVec.ofNat 64 p.2.1.val <<< (9 : Nat)) |||
    (BitVec.ofNat 64 p.2.2.1.val <<< (19 : Nat)) ||| (BitVec.ofNat 64 p.2.2.2.val
      <<< (28 : Nat)) = _
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rfl

theorem Route.keep (r : Route s a)
    (same : ∀ p : Word, 4320 ≤ p.toNat → p.toNat < 4400 → t.getMem p = s.getMem p) :
    Route t a :=
  ⟨(same _ (by decide) (by decide)).trans r.position,
   (same _ (by decide) (by decide)).trans r.tail,
   (same _ (by decide) (by decide)).trans r.index,
   (same _ (by decide) (by decide)).trans r.levels,
   (same _ (by decide) (by decide)).trans r.profile⟩

theorem Ready.route {ans : BitVec 256} (r : Ready s t ans) (d : Route s a) :
    Route t a ∧ t.getReg .x22 = BitVec.ofNat 64 (site a).val ∧
    t.getReg .x25 = BitVec.ofNat 64 (3 + Locate.profileOf a % 2 + Locate.profileOf a / 2) ∧
    t.getReg .x27 = BitVec.ofNat 64 (location a).val ∧ (site a).val < 2^depth a := by
  refine ⟨d.keep (fun p lo _ => r.mem _ (.inr (by omega))), r.index.trans d.index, ?_,
    r.tree.trans d.position, Nat.mod_lt _ (by positivity)⟩
  rw [r.limit,d.levels,depth_eq,show 4+Locate.profileOf a%2+Locate.profileOf a/2 =
    3+Locate.profileOf a%2+Locate.profileOf a/2+1 by omega,BitVec.ofNat_add]
  exact add_sub_cancel_right _ _

theorem Route.packet (r : Route s a) (x y : Fin (2^129))
    (left : RingSibling.node s = RingSibling.ofField x.val)
    (right : RingSibling.peer s = RingSibling.ofField y.val) :
    Matches s (Root.mk (location a) (site a) x y) :=
  ⟨r.position,r.index,left,right⟩

end Alias29.U2752.Verifier.OwnerRoot
