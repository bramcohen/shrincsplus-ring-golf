import Uniform2752FinalPInstance
import Uniform2754FinalPStrong
set_option autoImplicit false
/-! The game of `Strong2754P.Spec P0` is the game of the old `Strong2754.Spec`: small `rfl` lemmas
for layout, read, check, pass, dist, event, and the translation `toP`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2752
open Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct
open Draw2754P.Instance (P0)

theorem layout_inst :
    _root_.Alias29.U2754.DigestP.layout P0 = _root_.Alias29.U2754.Digest.layout := by
  first
    | rfl
    | (apply Equiv.ext; intro x; rfl)

theorem read_inst : Draw2754P.read P0 = Draw2754.read := by
  first
    | rfl
    | (funext x
       unfold Draw2754P.read Draw2754.read
       by_cases h : _root_.Alias29.U2754.Digest.good (_root_.Alias29.U2754.Digest.limbs x)
       · have h' : _root_.Alias29.U2754.DigestP.good P0 (_root_.Alias29.U2754.DigestP.limbs x) := h
         rw [dif_pos h, dif_pos h', layout_inst]
       · have h' : ¬ _root_.Alias29.U2754.DigestP.good P0 (_root_.Alias29.U2754.DigestP.limbs x) := h
         rw [dif_neg h, dif_neg h'])

theorem check_inst (m : Mask (Fin 512)) (t : Carry) :
    Draw2754P.check P0 m t = Draw2754.check m t := by
  first
    | rfl
    | (funext x
       unfold Draw2754P.check Draw2754.check
       by_cases h : _root_.Alias29.U2754.Digest.good (_root_.Alias29.U2754.Digest.limbs x)
       · have h' : _root_.Alias29.U2754.DigestP.good P0 (_root_.Alias29.U2754.DigestP.limbs x) := h
         rw [dif_pos h, dif_pos h', layout_inst]
       · have h' : ¬ _root_.Alias29.U2754.DigestP.good P0 (_root_.Alias29.U2754.DigestP.limbs x) := h
         rw [dif_neg h, dif_neg h'])

theorem pass_inst (m : Mask (Fin 512)) (t : Carry) :
    Draw2754P.pass P0 m t = Draw2754.pass m t := by
  first
    | rfl
    | (unfold Draw2754P.pass Draw2754.pass; rw [check_inst])

theorem dist_inst (m : Mask (Fin 512)) (t : Carry) :
    Draw2754P.dist P0 m t = Draw2754.dist m t := by
  first
    | rfl
    | (unfold Draw2754P.dist Draw2754.dist Draw2754P.live Draw2754.live
       simp only [check_inst])

theorem event_inst : Wide.Scan2754P.event P0 = Wide.Scan2754.event := by
  first
    | rfl
    | (funext xs y
       unfold Wide.Scan2754P.event Wide.Scan2754.event Wide.Scan2754P.gathered Wide.Scan2754.gathered
       rw [read_inst])

/-- Translation of an old specification to the parametric one at `P0`. -/
def toP (u : Spec) : Strong2754P.Spec P0 := { t := u.t, oth := u.oth, other := u.other, m := u.m }

theorem toP_key (u : Spec) : (toP u).key = u.key := rfl

theorem toP_game (u : Spec) : (toP u).game = u.game := by
  first
    | rfl
    | (unfold toP Strong2754P.Spec.game Spec.game
       simp only [pass_inst, dist_inst, event_inst])

#print axioms toP_game
end
end Short2755.Primary.RootGame.Alias29.External.Strong2752