import Uniform2752InteriorBandChangeCases
import Uniform2752InteriorBandTie

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Inputs
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets Boundary
set_option autoImplicit false
noncomputable section


section
variable (p : Inputs)

def stateAt (b : ℕ) : QFlags × QChanges :=
  (p.blocks.take (11-b)).foldl (qblockStep p.den p.front) ([(0,qvec p.T0),(4,qvec p.T4)],[])

def vector (b d f : ℕ) : QVec :=
  let st := p.stateAt b
  (qlookup (if d = 0 then st.1 else carried st.2 d) f).getD []

def responseAt (b d f c : ℕ) (mark : Bool) :=
  scale b c * component mark (qat (p.vector b d f) (index b c))

theorem first_vector (len : p.blocks.length = 11) : p.vector 0 0 0 = p.outputVec := by
  have t : p.blocks.take 11 = p.blocks := List.take_of_length_le (by omega)
  simp only [vector,stateAt,Nat.sub_zero,t,if_true,outputVec,outVec]

theorem last_vector (f c : ℕ) : qat (p.vector 11 0 f) (index 11 c) = last p f c := rfl

theorem state_step {b : ℕ} (hb : b < 11) {B : BlockIn} (atB : p.blocks[10-b]? = some B) :
    p.stateAt b = qblockStep p.den p.front (p.stateAt (b+1)) B := by
  rw [stateAt,stateAt,show 11-b = 10-b+1 by omega,show 11-(b+1) = 10-b by omega,
    List.take_add_one,atB,List.foldl_append]
  rfl

variable {p} {B : BlockIn} {b : ℕ} {fi : FlagIn}

theorem plain_vector (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) :
    p.vector b 0 fi.f = (flagResult p.den p.front (p.stateAt (b+1)) B fi).1 := by
  simp only [vector,if_true,state_step p hb atB,read_plain _ _ _ _ nd hf,Option.getD_some]

theorem changed_vector (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (ordinary : B.first = false)
    (unique : ((changes (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi).map Prod.fst).Nodup)
    {d : ℕ} (nz : d ≠ 0) {op : Op} {W : QFlags}
    (src : ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W) :
    p.vector b d fi.f = qscale p.den (qadvance op W fi.f) := by
  simp only [vector,if_neg nz,state_step p hb atB,
    read_change _ _ _ _ nd hf ordinary unique src.entry nz,Option.getD_some]
end

variable {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}

theorem ordinary_value (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (ordinary : B.first = false)
    (unique : ((changes (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi).map Prod.fst).Nodup)
    {d : ℕ} {op : Op} {W : QFlags}
    (src : ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W)
    (plain : d = 0 → op = fi.plain ∧ W = (p.stateAt (b+1)).1) (c : ℕ) (mark : Bool) :
    p.responseAt b d fi.f c mark = scale b c *
      (component mark (qadvRow (children W fi.f).1 (children W fi.f).2
        (op.getD (index b c) [])) / p.den) := by
  unfold responseAt
  by_cases zero : d = 0
  · obtain ⟨rfl,rfl⟩ := plain zero
    rw [zero,plain_vector hb atB nd hf,flagResult,ordinary,plain_at]
  rw [changed_vector hb atB nd hf ordinary unique zero src,scale_at,advance_at]
  rfl

theorem first_value (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (first : B.first = true)
    (c : ℕ) (mark : Bool) :
    p.responseAt b 0 fi.f c mark = scale b c * component mark
      (qat (qflagStep p.den p.front (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 true fi).1
        (index b c)) := by
  rw [responseAt,plain_vector hb atB nd hf,flagResult,first]

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Inputs
