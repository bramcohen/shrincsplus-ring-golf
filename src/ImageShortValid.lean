import LayoutShortValid
import DataBaseMono

/-! UNTESTED. A revised image is valid for a no larger signature size and the same layout when its
byte size fits and its `dataBase` is at least the original's. The code may change. -/

namespace ShrincsGolf.Riscv

theorem Image.valid_of_shorter {sizes sizes' : Sizes} {layout : Layout} {image image' : Image}
    (h : image.Valid sizes layout) (hs : sizes'.signature ≤ sizes.signature)
    (hb : dataBase image ≤ dataBase image') (hsz : image'.byteSize < MAX_PROGRAM_BYTES) :
    image'.Valid sizes' layout :=
  ⟨hsz, layoutValid_of_shorter layout hs hb h.2⟩

theorem Image.valid_of_shorter_data {sizes sizes' : Sizes} {layout : Layout}
    {image image' : Image} (h : image.Valid sizes layout)
    (hs : sizes'.signature ≤ sizes.signature)
    (hd : image'.data.length ≤ image.data.length) (hsz : image'.byteSize < MAX_PROGRAM_BYTES) :
    image'.Valid sizes' layout :=
  Image.valid_of_shorter h hs (dataBase_anti hd) hsz

#print axioms Image.valid_of_shorter
end ShrincsGolf.Riscv
