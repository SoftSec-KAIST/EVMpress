module Engine.Numeric

open B2R2
open Epoche

module BitVector =
  let rt = 256<rt>
  let MaxUInt64 = BitVector.Cast (BitVector.MaxUInt64, rt)

  let ofArrBigEndian (arr: byte []) =
    let sz = arr.Length
    if sz > 8 then
      let arr = Seq.rev arr
      let arr = Seq.append arr [| 0uy |]
      let arr = Array.ofSeq arr
      BitVector(bigint arr, sz * 8<rt>)
    else failwith "BitVector.ofArrBigEndian: array size must be greater than 8"

  let isFitIntoUInt64 (bv: BitVector) =
    if BitVector.Le(bv, MaxUInt64).IsTrue then true
    else false

  let tryToUInt64 bv =
    if not <| isFitIntoUInt64 bv then None
    else Some <| BitVector.ToUInt64 bv

  let isEqualTo (bv: BitVector) (v: bigint) =
    bv.BigValue = v

  let isEqualToUInt64 (bv: BitVector) v =
    match tryToUInt64 bv with
    | Some u -> u = v
    | None -> false

  let isBitmask (bv: BitVector) =
    let n = bv.BigValue
    let n' = bigint.Add (n, 1)
    let n'' = n' &&& n
    n'' = 0I && n > 1

  let getBitmaskBits (bv: BitVector) =
    let rec loop (bv: BitVector) i =
      if bv.IsZero then i
      else loop (BitVector.Shr(bv, (BitVector.One 256<rt>))) (i + 1)
    loop bv 0

  let isMultipleOfUInt64 (bv: BitVector) (i: uint64) =
    (BitVector.Modulo(bv, BitVector(i, 256<rt>))).IsZero

  let Exp (bv1: BitVector, bv2: BitVector) =
    let rec f (a: BitVector) (b: BitVector) =
      if b.IsZero then BitVector.One a.Length
      elif b.IsOne then a
      else
        let halved = BitVector.Div(b, BitVector(2UL, 256<rt>))
        let rest = b - halved
        (f a (halved)) * (f a (rest))
    f bv1 bv2

  let calculateKeccak256 (bv: BitVector) =
    let byArray = Array.create 32 0uy
    byArray[32-1] <- (bv.BigValue % 256I) |> uint8
    let hash = Keccak256.ComputeHash byArray
    let res = ofArrBigEndian hash
    res

  let one = BitVector.One rt

  let getMSBOffset (bv: BitVector) =
    let rec loop bv i =
      if (bv:BitVector).IsZero then i
      else loop (BitVector.Shr(bv, one)) (i + 1)
    loop bv -1

  let isBytesNBitmask (bv: BitVector) =
    let msbOff = getMSBOffset bv
    if msbOff <> 255 then false
    else
      true

  let WordBytes = 32

  let getBytesNBitmaskBytes (bv: BitVector) =
    let rec fn (bv:BitVector) i =
      if BitVector.And(bv, BitVector(1UL, rt)).IsZero |> not then
        WordBytes - i
      elif bv.IsZero then
        0
      else fn (BitVector.Div(bv, BitVector(0x100UL, rt))) (i + 1)
    fn bv 0
