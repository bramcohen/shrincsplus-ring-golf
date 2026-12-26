import Images2752

/-! Export the three images from the same Lean submission. Each instruction
is a little-endian 32-bit word. The data files are raw loader payloads. -/
open Alias29.U2752 ShrincsGolf

def exportProgram (dir : System.FilePath) (name : String) (program : Program) : IO Unit := do
  let image := images2752.image program
  let mut code := ByteArray.empty
  for word in image.code do
    if (Riscv.decodeInstruction word).isNone then
      throw (IO.userError s!"{name} contains an invalid instruction at offset {code.size}")
    for i in [0:4] do
      code := code.push (word.toNat >>> (8*i)).toUInt8
  let mut data := ByteArray.empty
  for byte in image.data do data := data.push byte.toNat.toUInt8
  unless code.size + data.size == image.byteSize && image.byteSize < MAX_PROGRAM_BYTES do
    throw (IO.userError s!"{name} has an invalid size")
  IO.FS.writeBinFile (dir / (name ++ ".bin")) code
  IO.FS.writeBinFile (dir / (name ++ ".data")) data
  IO.println s!"{name}  {code.size} code bytes  {data.size} data bytes  {Riscv.dataBase image} data base"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: lean --run tools/export_images2752.lean OUTPUT_DIR")
  let dir := System.FilePath.mk path
  IO.FS.createDirAll dir
  exportProgram dir "keygen" .keygen
  exportProgram dir "sign" .sign
  exportProgram dir "verify" .verify
