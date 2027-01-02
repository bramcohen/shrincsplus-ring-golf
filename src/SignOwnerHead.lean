import SignOwnerCodec
import SignPathCursor
namespace Alias29.U2752.Signer.Scan.OwnerCodec
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open HT3 (word)
open OwnerPath (Height height)
open Lower (Pairs)
open PathWire (owner ownerStart)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {s : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k} {l : Height} {r : Nat} {p : Pairs}

theorem profile (entry : Returned (owner k) r (ownerStart k) p s)
    (ready : Reveal.Opening.Ready (tip r p s))
    (prof : s.getMem 0x1900 = word k.val) (typed : fields (owner k) r p s = Wire.fields sig) :
    ∃ t c, c ≤ 676*height (owner k)+80889 ∧ readBuffer t 80 2752 = Wire.pack sig ∧
      Wire.unpack k (readBuffer t 80 2752) = some sig ∧
      ∀ (h : Hash) (fuel : Nat),
        evalWithAnswerFn h (Riscv.execute image (fuel+(676*height (owner k)+80889)) s) =
          ⟨.success,t,c,0⟩ :=
  run entry (PathWire.total k) ready prof typed

theorem wrongHeight (entry : Returned l r (ownerStart k) p s) (wrong : l ≠ owner k) :
    ∃ t c, c ≤ 676*height l+13 ∧
      (∃ u, OwnerPath.Output l r (ownerStart k) p s u ∧ t.mem = u.mem) ∧
      ∀ (h : Hash) (fuel : Nat),
        evalWithAnswerFn h (Riscv.execute image (fuel+(676*height l+13)) s) =
          ⟨.failure,t,c,0⟩ := by
  apply mismatch entry
  intro count
  obtain ⟨_,_,_,_,_,_,out⟩ := entry.opening
  exact wrong ((PathWire.cursor_iff out).mp ((out.matches entry.size).mpr count))
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Lower (Pairs)
open OwnerPath (Height)
open PackValue (triple)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

/-- Exactly the typed non-path components of a signature. -/
structure Head where
  salt : Fin (2^92)
  guard : Fin (2^121 * 135)
  marks : Fin 131 → Fin (2^121 * 131)
  lastTip : Fin (2^120 * 262)
  leafNonce : (i : Fin 4) → Fin (Wire.leafNonceR i)
  ringNonce : Fin 5
  top : Fin (2^62 * 190214365)
  leaf : (i : Fin 4) → Fin (2^(Wire.leafW i) * Wire.leafH i)

abbrev Path (k : Fin 4) := (i : Fin 36) → Fin (2^104 * Verifier.pathRadix (Wire.pathMod k i))

def Head.attach (x : Head) {k : Fin 4} (ys : Path k) : Wire.Sig2752 k :=
  ⟨x.salt,x.guard,x.marks,x.lastTip,x.leafNonce,x.ringNonce,x.top,x.leaf,ys⟩

def Head.values (x : Head) : List Nat :=
  x.salt.val :: x.guard.val :: (List.ofFn (fun i => (x.marks i).val) ++
    x.lastTip.val :: (List.ofFn (fun i => (x.leafNonce i).val) ++
    x.ringNonce.val :: x.top.val :: List.ofFn (fun i => (x.leaf i).val)))

theorem Head.size (x : Head) : x.values.length = 144 := by
  simp only [values,List.length_cons,List.length_append,List.length_ofFn]

def Head.agrees (x : Head) (r : Nat) (ps : Pairs) (s : MachineState) :=
  ∀ i (hi : i < 144), ((replacement (tip r ps s) i).getD (triple s.mem i)).toNat =
    x.values[i]'(by rw [size]; exact hi)

variable {x : Head} {k : Fin 4} {ys : Path k} {r : Nat} {ps : Pairs} {s : MachineState} {l : Height}

theorem Head.join (common : x.agrees r ps s)
    (path : ∀ i : Fin 36, (pathField l r ps s (144+i.val)).toNat = (ys i).val) :
    fields l r ps s = Wire.fields (x.attach ys) := by
  have len := x.size
  have eq : Wire.fields (x.attach ys) = x.values ++ List.ofFn (fun i => (ys i).val) := by
    simp only [Wire.fields,attach,values,List.cons_append,List.append_assoc]
  rw [eq]
  unfold fields
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_append,List.length_ofFn,len]
  intro i hi h
  rw [List.getElem_map,List.getElem_range]
  by_cases low : i < 144
  · rw [List.getElem_append_left (by omega),pathField,if_neg (by omega)]
    exact common i low
  · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
    simp only [List.length_map,List.length_range] at hi
    have none : replacement (tip r ps s) i = Option.none := by
      rw [replacement,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [none]
    let j : Fin 36 := ⟨i - x.values.length,by omega⟩
    have tail := path j
    rw [show 144+j.val = i by unfold j; dsimp only; omega] at tail
    exact tail
end
end Alias29.U2752.Signer.Scan.OwnerCodec
