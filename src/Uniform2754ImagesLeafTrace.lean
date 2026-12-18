import Uniform2754ImagesLeafMeter
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
variable (h : Table)
def recordReads (p : Position) (j : Fin 2) (i : Fin 256) : Fin 8 → Label → List Packet
  | ⟨0,_⟩,_ => []
  | ⟨d+1,b⟩,x =>
    let a := unary p j i ⟨d,by omega⟩ x
    ⟨a.packet,a.bound⟩ :: recordReads p j i ⟨d,by omega⟩ (lookup h a)
termination_by d _ => d.val

theorem recordLength (p : Position) (j : Fin 2) (i : Fin 256) (d : Fin 8) (x : Label) :
    (recordReads h p j i d x).length = d.val := by
  rcases d with ⟨d,b⟩
  induction d generalizing x with
  | zero => rw [recordReads];rfl
  | succ d ih =>
    rw [recordReads,List.length_cons,ih]

def traceRing (r : Ring) : List Packet :=
  ⟨r.packet,r.bound⟩ :: recordReads h r.p r.row r.site 7 (lookup h r)

theorem ringLength (r : Ring) : (traceRing h r).length = 8 := by
  rw [traceRing,List.length_cons,recordLength]
  rfl
#print axioms ringLength
end
end Uniform2754.Calls.Wire.Opening
