# From the live pair to a row packet

Read the two 128-bit records at x17 and x18 in that order. Their four
little-endian limbs are exactly the payload of the packed pair index.
The remaining header comes from the coordinate slots and packed position.
The shift counts are 9, 19, 28 and 37. Clearing lower coordinates does
not affect the header for the current layer.

The tag fits in 12 bits and the leaf fits in 52 bits. Their bitwise union
therefore equals the integer sum defining the offer word. The companion
check covers each coordinate in isolation, the maximum joint position,
and asymmetric high and low limbs. The Lean statement takes the live
pair and coordinate fields as hypotheses.
