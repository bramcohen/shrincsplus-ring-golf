"""Generate the date-twelve instantiation from the terminal sheets (needs no archive)."""
import argparse
from pathlib import Path

from vectors import BASE

PREFIX = BASE + 'Round'
NAME = f'{PREFIX}DateTwelve'

TEXT = f"""import {PREFIX}Upper
import Uniform2754OrderedDateTwelveUpper

namespace Uniform2754.OrderedAssign
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem dateTwelve :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_table8_of_upper Rounded.fee40 Rounded.fee36 Rounded.upper40 Rounded.upper36 (2^40)
    (by positivity) (by decide +kernel)

#print axioms dateTwelve

end Uniform2754.OrderedAssign
"""


SHARP = f"""import {PREFIX}Upper
import Uniform2754OrderedDateTwelveUpper
import Uniform2754OrderedDateTwelveAt

namespace Uniform2754.OrderedAssign
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem dateTwelveSharp :
    DateTwelveBoundAt (286/10^10) Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 := by
  have cap := Integers.twoBills 77 77 le_rfl Rounded.fee40 Rounded.fee36
    Integers.keys Rounded.upper40 Rounded.upper36
  exact dateTwelveBoundAt_of_ceil Rounded.fee36 Integers.U
    (by unfold Integers.U; positivity) (2^40) (by positivity)
    (fun k h z => (cap k h z).1) 286 (10^10) (by positivity) (by decide +kernel)

#print axioms dateTwelveSharp
end Uniform2754.OrderedAssign
"""


EIGHT = f"""import Uniform2754OrderedPinPhysical
import {PREFIX}DateTwelveSharp

namespace Uniform2754.PriceBridge.OrderedReserve
theorem certifiedTerminal : OneTerminal := one_of_scalar OrderedAssign.dateTwelveSharp
theorem certifiedEight : LastEight := last_of_one certifiedTerminal
#print axioms certifiedEight
end Uniform2754.PriceBridge.OrderedReserve
"""


def generate(dest):
    dest.mkdir(exist_ok=True, parents=True)
    (dest / f'{NAME}.lean').write_text(TEXT)
    (dest / f'{NAME}Sharp.lean').write_text(SHARP)
    (dest / f'{PREFIX}LastEight.lean').write_text(EIGHT)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    generate(args.dest)
