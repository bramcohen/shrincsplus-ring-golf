import VerifierImage2752

open Alias29.U2752.Verifier
open ShrincsGolf ShrincsGolf.Riscv

/-- Use the checked Lean definitions directly. Pass an existing output directory. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: lean --run tools/export_verifier.lean OUTPUT_DIRECTORY")
  let target := System.FilePath.mk dir
  let mut instructions := ByteArray.empty
  for w in image.code do
    if (decodeInstruction w).isNone then
      throw (IO.userError s!"unknown instruction at code byte {instructions.size}")
    for j in [0:4] do instructions := instructions.push (w.toNat >>> (8*j)).toUInt8
  let mut payload := ByteArray.empty
  for b in image.data do payload := payload.push b.toNat.toUInt8
  if instructions.size + payload.size ≥ MAX_PROGRAM_BYTES || dataBase image != base then
    throw (IO.userError "bad layout")
  IO.FS.writeBinFile (target / "code.bin") instructions
  IO.FS.writeBinFile (target / "data.bin") payload
  let mut pc := 4096
  for (name, block) in [("entry", entry), ("position", position), ("ringDigits", ringDigits),
      ("unpack", unpack), ("ring", ring), ("owner", owner), ("layers", layers),
      ("top", top), ("compareKey", compareKey)] do
    IO.println s!"{name}  pc {pc}  words {block.length}"
    pc := pc + 4 * block.length
  IO.println s!"code {instructions.size}, data {payload.size}, total {image.byteSize}"
