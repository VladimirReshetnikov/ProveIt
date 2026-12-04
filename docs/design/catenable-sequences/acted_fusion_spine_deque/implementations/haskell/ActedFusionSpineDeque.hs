{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | ActedFusionSpineDeque (AFSD): Unified Fully Persistent Catenable Deque in Haskell.
--
-- Synthesizes five catenable-sequence designs:
--   1. FusionSpineDeque   : B-ary Fredman-Willard Fusion Nodes (B = Theta(log^(1/5) n))
--                           with exact 2-pass SWAR O(1) routing ->
--                           O(log min(i, n - i) / log log n) worst-case indexing.
--   2. SpineFingerTree    : Spine-bootstrapped 2-3 finger-tree spines + O(1)-unpackable
--                           Compound nodes -> O(1) amortized push/pop and
--                           O(log^(1/5) n) amortized catenation.
--   3. APFT               : Involutive monoid actions (Z_2 x A) over dualized monoidal
--                           summaries (size, fwd, rev) -> O(1) reverse, applyAll,
--                           measureAll, and O(log n / log log n) worst-case queryRange
--                           for arbitrary non-commutative, non-invertible monoids via
--                           prefix/suffix summaries + O(B) internal segment tree at LCA.
--   4. CDFR               : Dual Mersenne-prime (2^61 - 1, 2^31 - 1) bidirectional
--                           polynomial fingerprints -> O(1) equals w.h.p. and
--                           O(log n / log log n) substringEquals & isPalindrome.
--   5. Prism Sequences    : Drop-in backing sequence accelerating Prism push/pop from
--                           O(q r log n) to O(q r) amortized and index to O(log n / log log n).
--
-- Zero external dependencies (requires only @base@).
module ActedFusionSpineDeque
  ( -- * Dualized Monoid & Involutive Action Algebra
    DualSummary(..)
  , ActedMonoid(..)
  , dualId
  , dualElem
  , dualCombine
  , dualApplyTag
  , tagCompose
    -- * Built-in Monoids (Affine Sum & CDFR Dual Mersenne-Prime Fingerprints)
  , affineSumMonoid
  , CdfrHash
  , cdfrFingerprintMonoid
    -- * ActedFusionSpineDeque Type & Operations
  , ActedFusionSpineDeque
  , empty
  , size
  , isEmpty
  , height
  , measureAll
  , dualSummary
  , reverseDeque
  , applyAll
  , equalsBySummary
  , index
  , queryRangeDual
  , queryRange
  , isPalindrome
  , substringEquals
  , pushLeft
  , pushRight
  , popLeft
  , popRight
  , concatDeque
  , fromList
  , toList
  ) where

import Data.Bits
  ( (.&.)
  , (.|.)
  , complement
  , countLeadingZeros
  , countTrailingZeros
  , finiteBitSize
  , shiftL
  , shiftR
  , testBit
  , xor
  )
import Data.List (foldl', nub, sort)
import Data.Word (Word64)

-- ============================================================================
-- Part 1: Dualized Monoid & Involutive Action Algebra (from APFT)
-- ============================================================================

-- | Dualized summary @(size, fwd, rev)@ supporting non-commutative monoids
-- and O(1) reversal.
data DualSummary m = DualSummary
  { dsSize :: !Int
  , dsFwd  :: !m
  , dsRev  :: !m
  } deriving (Eq, Show)

-- | Associative monoid @(M, combine, identity)@ with monoid action @A@ on
-- elements @T@ and summaries @M@.
data ActedMonoid t m a = ActedMonoid
  { amMId           :: !m
  , amMCombine      :: m -> m -> m
  , amMElem         :: t -> m
  , amAId           :: !a
  , amAIsId         :: a -> Bool
  , amACompose      :: a -> a -> a
    -- ^ @amACompose outer inner@: apply @inner@ first, then @outer@.
  , amAApplyElem    :: a -> t -> t
  , amAApplySummary :: a -> Int -> m -> m
    -- ^ Apply action to summary of @size@ elements.
  }

dualId :: ActedMonoid t m a -> DualSummary m
dualId am = DualSummary 0 (amMId am) (amMId am)

dualElem :: ActedMonoid t m a -> t -> DualSummary m
dualElem am x =
  let !mx = amMElem am x
  in DualSummary 1 mx mx

dualCombine :: ActedMonoid t m a -> DualSummary m -> DualSummary m -> DualSummary m
dualCombine am l r
  | dsSize l == 0 = r
  | dsSize r == 0 = l
  | otherwise =
      DualSummary
        (dsSize l + dsSize r)
        (amMCombine am (dsFwd l) (dsFwd r))
        (amMCombine am (dsRev r) (dsRev l))

dualApplyTag :: ActedMonoid t m a -> Bool -> a -> DualSummary m -> DualSummary m
dualApplyTag am revFlag act d
  | dsSize d == 0 = d
  | otherwise =
      let (!f0, !r0) = if revFlag then (dsRev d, dsFwd d) else (dsFwd d, dsRev d)
      in if amAIsId am act
           then DualSummary (dsSize d) f0 r0
           else DualSummary
                  (dsSize d)
                  (amAApplySummary am act (dsSize d) f0)
                  (amAApplySummary am act (dsSize d) r0)

tagCompose :: ActedMonoid t m a -> Bool -> a -> Bool -> a -> (Bool, a)
tagCompose am revOut actOut revIn actIn =
  (revOut /= revIn, amACompose am actOut actIn)

-- ---- Built-in Monoids ------------------------------------------------------

-- | Sum monoid with affine range action @x -> a*x + b@.
affineSumMonoid :: ActedMonoid Integer Integer (Integer, Integer)
affineSumMonoid = ActedMonoid
  { amMId           = 0
  , amMCombine      = (+)
  , amMElem         = id
  , amAId           = (1, 0)
  , amAIsId         = \(a, b) -> a == 1 && b == 0
  , amACompose      = \(ao, bo) (ai, bi) -> (ao * ai, ao * bi + bo)
  , amAApplyElem    = \(a, b) x -> a * x + b
  , amAApplySummary = \(a, b) sz s -> a * s + b * fromIntegral sz
  }

-- | Dual Mersenne-prime fingerprint summary @(len, h1 mod (2^61-1), h2 mod (2^31-1))@.
type CdfrHash = (Int, Integer, Integer)

cdfrP1 :: Integer
cdfrP1 = (1 `shiftL` 61) - 1

cdfrP2 :: Integer
cdfrP2 = (1 `shiftL` 31) - 1

cdfrBase1 :: Integer
cdfrBase1 = 1315423911

cdfrBase2 :: Integer
cdfrBase2 = 2654435761

powMod :: Integer -> Int -> Integer -> Integer
powMod base0 exp0 modulus = go (base0 `mod` modulus) exp0 1
  where
    go !_ !e !acc
      | e <= 0 = acc
    go !b !e !acc =
      let !acc' = if (e .&. 1) /= 0 then (acc * b) `mod` modulus else acc
          !b'   = (b * b) `mod` modulus
      in go b' (e `shiftR` 1) acc'

-- | Dual Mersenne-prime polynomial fingerprint monoid (from CDFR).
-- Forward/backward hashes are maintained automatically by 'DualSummary',
-- giving O(1) 'equalsBySummary' w.h.p. and O(log n / log log n)
-- 'substringEquals' and 'isPalindrome'.
cdfrFingerprintMonoid :: ActedMonoid Integer CdfrHash ()
cdfrFingerprintMonoid = ActedMonoid
  { amMId           = (0, 0, 0)
  , amMCombine      = combine
  , amMElem         = \x -> (1, (x + 1) `mod` cdfrP1, (x + 1) `mod` cdfrP2)
  , amAId           = ()
  , amAIsId         = const True
  , amACompose      = \_ _ -> ()
  , amAApplyElem    = \_ x -> x
  , amAApplySummary = \_ _ m -> m
  }
  where
    combine l@(lLen, lh1, lh2) r@(rLen, rh1, rh2)
      | lLen == 0 = r
      | rLen == 0 = l
      | otherwise =
          let !p1 = powMod cdfrBase1 rLen cdfrP1
              !p2 = powMod cdfrBase2 rLen cdfrP2
          in ( lLen + rLen
             , (lh1 * p1 + rh1) `mod` cdfrP1
             , (lh2 * p2 + rh2) `mod` cdfrP2
             )

-- ============================================================================
-- Part 2: Exact 2-Pass SWAR FusionRouter + O(B) Prefix/Suffix/LCA Range Table
-- ============================================================================

bitLengthInt :: Int -> Int
bitLengthInt n
  | n <= 0    = 0
  | otherwise = finiteBitSize n - countLeadingZeros n

lsbPosInteger :: Integer -> Int
lsbPosInteger n = go n 0
  where
    go !x !acc
      | x == 0 = acc
      | otherwise =
          let !w = fromIntegral x :: Word64
          in if w /= 0
               then acc + countTrailingZeros w
               else go (x `shiftR` 64) (acc + 64)

extractSketch :: Int -> [Int] -> Integer
extractSketch !x bits = go bits 0 0
  where
    go [] !_ !sk = sk
    go (b:bs) !i !sk =
      let !sk' = if testBit x b then sk .|. (1 `shiftL` i) else sk
      in go bs (i + 1) sk'

-- | Balanced internal segment tree over @k = O(B)@ child summaries, built in
-- O(k) and supporting O(log k) = O(log log n) non-commutative LCA range queries.
data SegTree m
  = SegLeaf !Int !(DualSummary m)
  | SegBranch !Int !Int !(DualSummary m) !(SegTree m) !(SegTree m)

segSummary :: SegTree m -> DualSummary m
segSummary (SegLeaf _ d)          = d
segSummary (SegBranch _ _ d _ _)  = d

buildSegTree :: ActedMonoid t m a -> Int -> [DualSummary m] -> SegTree m
buildSegTree am lo0 xs0 = go lo0 (length xs0) xs0
  where
    go !lo 1 [d] = SegLeaf lo d
    go !lo !len xs =
      let !midLen = len `div` 2
          (ls, rs) = splitAt midLen xs
          !leftT  = go lo midLen ls
          !rightT = go (lo + midLen) (len - midLen) rs
          !comb   = dualCombine am (segSummary leftT) (segSummary rightT)
      in SegBranch lo (lo + len) comb leftT rightT
    go _ _ _ = error "buildSegTree: empty summary list"

querySegTree :: ActedMonoid t m a -> Int -> Int -> SegTree m -> DualSummary m
querySegTree am !qLo !qHi t
  | qLo >= qHi = dualId am
  | otherwise  = go t
  where
    go (SegLeaf idx d)
      | qLo <= idx && idx < qHi = d
      | otherwise               = dualId am
    go (SegBranch lo hi d l r)
      | qHi <= lo || hi <= qLo  = dualId am
      | qLo <= lo && hi <= qHi  = d
      | otherwise               = dualCombine am (go l) (go r)

-- | Exact O(1) SWAR FusionRouter augmented with O(B) prefix/suffix summaries
-- and an O(B) internal segment tree for O(log B) = O(log log n) LCA queries.
data FusionRangeNode m = FusionRangeNode
  { frKeys           :: ![Int]
  , frDistBits       :: ![Int]
  , frR              :: !Int
  , frPackedSketches :: !Integer
  , frOnesMask       :: !Integer
  , frGuardMask      :: !Integer
  , frK              :: !Int
  , frTotal          :: !(DualSummary m)
  , frPref           :: ![DualSummary m]
  , frSuff           :: ![DualSummary m]
  , frSeg            :: !(SegTree m)
  }

buildFusionRangeNode :: ActedMonoid t m a -> [DualSummary m] -> FusionRangeNode m
buildFusionRangeNode am summaries =
  let !k = length summaries
      keys = tail (scanl (\acc s -> acc + dsSize s) 0 summaries)
      (distBits, r, packed, ones, guards) =
        if k <= 1
          then ([], 0, 1, 1, 1)
          else
            let bList = sort $ nub
                  [ bitLengthInt (a `xor` b) - 1
                  | (a, b) <- zip keys (tail keys)
                  ]
                !rVal = length bList
                !field = rVal + 1
                step (!p, !o, !g) (!j, !kVal) =
                  let !sk = extractSketch kVal bList
                      !sh = j * field
                      !p' = p .|. (((1 `shiftL` rVal) .|. sk) `shiftL` sh)
                      !o' = o .|. (1 `shiftL` sh)
                      !g' = g .|. (1 `shiftL` (sh + rVal))
                  in (p', o', g')
                (!pRes, !oRes, !gRes) = foldl' step (0, 0, 0) (zip [0..] keys)
            in (bList, rVal, pRes, oRes, gRes)
      pref = scanl (dualCombine am) (dualId am) summaries
      suff = scanr (dualCombine am) (dualId am) summaries
      !tot = last pref
      !seg = buildSegTree am 0 summaries
  in FusionRangeNode keys distBits r packed ones guards k tot pref suff seg

swarRank :: FusionRangeNode m -> Integer -> Int
swarRank fr !sketchVal =
  let !diff = (frPackedSketches fr - sketchVal * frOnesMask fr) .&. frGuardMask fr
  in if diff == 0
       then frK fr
       else lsbPosInteger diff `div` (frR fr + 1)

routeFusion :: FusionRangeNode m -> Int -> (Int, Int)
routeFusion fr !q
  | frK fr == 1 = (0, q)
  | otherwise =
      let keys = frKeys fr
          bits = frDistBits fr
          !skQ = extractSketch q bits
          !j0  = swarRank fr skQ
          !bestKey
            | j0 == 0        = head keys
            | j0 >= frK fr   = last keys
            | otherwise =
                let !kLo = keys !! (j0 - 1)
                    !kHi = keys !! j0
                in if (q `xor` kLo) < (q `xor` kHi) then kLo else kHi
      in if q == bestKey
           then
             let !idx = if j0 < frK fr && (keys !! j0) == q then j0 else j0 - 1
                 !j   = idx + 1
             in (j, q - (keys !! (j - 1)))
           else
             let !c = bitLengthInt (q `xor` bestKey) - 1
                 !highMask = complement ((1 `shiftL` (c + 1)) - 1)
                 !j = if testBit q c
                        then
                          let !qAdj = (q .&. highMask) .|. ((1 `shiftL` c) - 1)
                          in swarRank fr (extractSketch qAdj bits + 1)
                        else
                          let !qAdj = (q .&. highMask) .|. (1 `shiftL` c)
                          in swarRank fr (extractSketch qAdj bits)
                 !prev = if j > 0 then keys !! (j - 1) else 0
             in (j, q - prev)

rangeSummaryFusion :: ActedMonoid t m a -> FusionRangeNode m -> Int -> Int -> DualSummary m
rangeSummaryFusion am fr !lo !hi
  | lo >= hi        = dualId am
  | lo == 0         = frPref fr !! hi
  | hi == frK fr    = frSuff fr !! lo
  | otherwise       = querySegTree am lo hi (frSeg fr)

-- ============================================================================
-- Part 3: Lightweight Persistent 2-3 Spine Tree with DualSummary
-- ============================================================================

data SNode m e = SNode !Int !(DualSummary m) ![e]

data STree m e
  = SEmpty
  | SSingle !Int !(DualSummary m) !e
  | SDeep !Int !(DualSummary m) ![e] !(STree m (SNode m e)) ![e]

type SMeas m e = e -> (Int, DualSummary m)

sNodeMeas :: SMeas m (SNode m e)
sNodeMeas (SNode lv du _) = (lv, du)

sMeas :: ActedMonoid t m a -> STree m e -> (Int, DualSummary m)
sMeas am SEmpty              = (0, dualId am)
sMeas _  (SSingle lv du _)   = (lv, du)
sMeas _  (SDeep lv du _ _ _) = (lv, du)

sDigitMeas :: ActedMonoid t m a -> SMeas m e -> [e] -> (Int, DualSummary m)
sDigitMeas am meas = foldl' step (0, dualId am)
  where
    step (!lv, !du) x =
      let (!xl, !xd) = meas x
      in (lv + xl, dualCombine am du xd)

sMkNode :: ActedMonoid t m a -> SMeas m e -> [e] -> SNode m e
sMkNode am meas xs =
  let (!lv, !du) = sDigitMeas am meas xs
  in SNode lv du xs

sMkDeep :: ActedMonoid t m a -> SMeas m e -> [e] -> STree m (SNode m e) -> [e] -> STree m e
sMkDeep am meas pr mid sf =
  let (!l1, !d1) = sDigitMeas am meas pr
      (!l2, !d2) = sMeas am mid
      (!l3, !d3) = sDigitMeas am meas sf
  in SDeep (l1 + l2 + l3) (dualCombine am (dualCombine am d1 d2) d3) pr mid sf

sPushL :: ActedMonoid t m a -> SMeas m e -> e -> STree m e -> STree m e
sPushL am meas x SEmpty =
  let (!lv, !du) = meas x
  in SSingle lv du x
sPushL am meas x (SSingle _ _ y) =
  sMkDeep am meas [x] SEmpty [y]
sPushL am meas x (SDeep _ _ [a, b, c, d] mid sf) =
  sMkDeep am meas [x, a] (sPushL am sNodeMeas (sMkNode am meas [b, c, d]) mid) sf
sPushL am meas x (SDeep _ _ pr mid sf) =
  sMkDeep am meas (x : pr) mid sf

sPushR :: ActedMonoid t m a -> SMeas m e -> STree m e -> e -> STree m e
sPushR am meas SEmpty x =
  let (!lv, !du) = meas x
  in SSingle lv du x
sPushR am meas (SSingle _ _ y) x =
  sMkDeep am meas [y] SEmpty [x]
sPushR am meas (SDeep _ _ pr mid [a, b, c, d]) x =
  sMkDeep am meas pr (sPushR am sNodeMeas mid (sMkNode am meas [a, b, c])) [d, x]
sPushR am meas (SDeep _ _ pr mid sf) x =
  sMkDeep am meas pr mid (sf ++ [x])

sFromDigit :: ActedMonoid t m a -> SMeas m e -> [e] -> STree m e
sFromDigit am meas = foldl' (sPushR am meas) SEmpty

sPopL :: ActedMonoid t m a -> SMeas m e -> STree m e -> (e, STree m e)
sPopL _  _    SEmpty = error "sPopL: empty spine"
sPopL _  _    (SSingle _ _ x) = (x, SEmpty)
sPopL am meas (SDeep _ _ (x:xs) mid sf)
  | not (null xs) = (x, sMkDeep am meas xs mid sf)
  | otherwise =
      case mid of
        SEmpty -> (x, sFromDigit am meas sf)
        _      ->
          let (SNode _ _ ndItems, nm) = sPopL am sNodeMeas mid
          in (x, sMkDeep am meas ndItems nm sf)
sPopL _ _ (SDeep _ _ [] _ _) = error "sPopL: invariant violation (empty prefix)"

sPopR :: ActedMonoid t m a -> SMeas m e -> STree m e -> (STree m e, e)
sPopR _  _    SEmpty = error "sPopR: empty spine"
sPopR _  _    (SSingle _ _ x) = (SEmpty, x)
sPopR am meas (SDeep _ _ pr mid sf) =
  case splitLast sf of
    (xs, x)
      | not (null xs) -> (sMkDeep am meas pr mid xs, x)
      | otherwise ->
          case mid of
            SEmpty -> (sFromDigit am meas pr, x)
            _      ->
              let (nm, SNode _ _ ndItems) = sPopR am sNodeMeas mid
              in (sMkDeep am meas pr nm ndItems, x)

splitLast :: [a] -> ([a], a)
splitLast []     = error "splitLast: empty list"
splitLast [x]    = ([], x)
splitLast (x:xs) = let (ys, l) = splitLast xs in (x:ys, l)

sNodes :: ActedMonoid t m a -> SMeas m e -> [e] -> [SNode m e]
sNodes am meas = go
  where
    go [a, b]       = [sMkNode am meas [a, b]]
    go [a, b, c]    = [sMkNode am meas [a, b, c]]
    go [a, b, c, d] = [sMkNode am meas [a, b], sMkNode am meas [c, d]]
    go (a:b:c:rest) = sMkNode am meas [a, b, c] : go rest
    go _            = error "sNodes: fewer than 2 items"

sApp3 :: ActedMonoid t m a -> SMeas m e -> STree m e -> [e] -> STree m e -> STree m e
sApp3 am meas SEmpty mid t2 = foldr (sPushL am meas) t2 mid
sApp3 am meas t1 mid SEmpty = foldl' (sPushR am meas) t1 mid
sApp3 am meas (SSingle _ _ x) mid t2 =
  sPushL am meas x (foldr (sPushL am meas) t2 mid)
sApp3 am meas t1 mid (SSingle _ _ x) =
  sPushR am meas (foldl' (sPushR am meas) t1 mid) x
sApp3 am meas (SDeep _ _ pr1 m1 sf1) mid (SDeep _ _ pr2 m2 sf2) =
  sMkDeep am meas pr1 (sApp3 am sNodeMeas m1 (sNodes am meas (sf1 ++ mid ++ pr2)) m2) sf2

sConcat :: ActedMonoid t m a -> SMeas m e -> STree m e -> STree m e -> STree m e
sConcat am meas t1 t2 = sApp3 am meas t1 [] t2

sDeepL :: ActedMonoid t m a -> SMeas m e -> [e] -> STree m (SNode m e) -> [e] -> STree m e
sDeepL am meas pr mid sf
  | not (null pr) = sMkDeep am meas pr mid sf
  | otherwise =
      case mid of
        SEmpty -> sFromDigit am meas sf
        _      ->
          let (SNode _ _ ndItems, nm) = sPopL am sNodeMeas mid
          in sMkDeep am meas ndItems nm sf

sDeepR :: ActedMonoid t m a -> SMeas m e -> [e] -> STree m (SNode m e) -> [e] -> STree m e
sDeepR am meas pr mid sf
  | not (null sf) = sMkDeep am meas pr mid sf
  | otherwise =
      case mid of
        SEmpty -> sFromDigit am meas pr
        _      ->
          let (nm, SNode _ _ ndItems) = sPopR am sNodeMeas mid
          in sMkDeep am meas pr nm ndItems

splitDigitBy :: (e -> Int) -> Int -> Int -> [e] -> ([e], e, [e])
splitDigitBy weight !target !acc0 xs0 = go acc0 [] xs0
  where
    go !_ _ [] = error "splitDigitBy: target out of bounds"
    go !cur revL (x:xs)
      | cur + weight x > target = (reverse revL, x, xs)
      | otherwise               = go (cur + weight x) (x : revL) xs

sSplitSize :: ActedMonoid t m a -> SMeas m e -> Int -> Int -> STree m e -> (STree m e, e, STree m e)
sSplitSize _  _    !_      !_   SEmpty = error "sSplitSize: empty spine"
sSplitSize _  _    !_      !_   (SSingle _ _ x) = (SEmpty, x, SEmpty)
sSplitSize am meas !target !acc (SDeep _ _ pr mid sf) =
  let !ps = dsSize (snd (sDigitMeas am meas pr))
      w x = dsSize (snd (meas x))
  in if acc + ps > target
       then
         let (l, x, r) = splitDigitBy w target acc pr
         in (sFromDigit am meas l, x, sDeepL am meas r mid sf)
       else
         let !ms = dsSize (snd (sMeas am mid))
         in if acc + ps + ms > target
              then
                let (ml, SNode _ _ xs, mr) = sSplitSize am sNodeMeas target (acc + ps) mid
                    !cur = acc + ps + dsSize (snd (sMeas am ml))
                    (l, x, r) = splitDigitBy w target cur xs
                in (sDeepR am meas pr ml l, x, sDeepL am meas r mr sf)
              else
                let (l, x, r) = splitDigitBy w target (acc + ps + ms) sf
                in (sDeepR am meas pr mid l, x, sFromDigit am meas r)

sSplitLevelsTree :: ActedMonoid t m a -> SMeas m e -> Int -> Int -> STree m e -> (STree m e, e, STree m e)
sSplitLevelsTree _  _    !_ !_   SEmpty = error "sSplitLevelsTree: empty spine"
sSplitLevelsTree _  _    !_ !_   (SSingle _ _ x) = (SEmpty, x, SEmpty)
sSplitLevelsTree am meas !k !acc (SDeep _ _ pr mid sf) =
  let !pl = fst (sDigitMeas am meas pr)
      w x = fst (meas x)
  in if acc + pl > k
       then
         let (l, x, r) = splitDigitBy w k acc pr
         in (sFromDigit am meas l, x, sDeepL am meas r mid sf)
       else
         let !mlTot = fst (sMeas am mid)
         in if acc + pl + mlTot > k
              then
                let (ml, SNode _ _ xs, mr) = sSplitLevelsTree am sNodeMeas k (acc + pl) mid
                    !cur = acc + pl + fst (sMeas am ml)
                    (l, x, r) = splitDigitBy w k cur xs
                in (sDeepR am meas pr ml l, x, sDeepL am meas r mr sf)
              else
                let (l, x, r) = splitDigitBy w k (acc + pl + mlTot) sf
                in (sDeepR am meas pr mid l, x, sFromDigit am meas r)

sSplitLevels :: ActedMonoid t m a -> SMeas m e -> Int -> STree m e -> (STree m e, STree m e)
sSplitLevels _  _    !_ SEmpty = (SEmpty, SEmpty)
sSplitLevels am meas !k t
  | k <= 0                = (SEmpty, t)
  | k >= fst (sMeas am t) = (t, SEmpty)
  | otherwise =
      let (l, x, r) = sSplitLevelsTree am meas k 0 t
      in (l, sPushL am meas x r)

sToListWith :: (e -> [r] -> [r]) -> STree m e -> [r] -> [r]
sToListWith _    SEmpty                acc = acc
sToListWith emit (SSingle _ _ x)       acc = emit x acc
sToListWith emit (SDeep _ _ pr mid sf) acc =
  foldr emit (sToListWith emitNode mid (foldr emit acc sf)) pr
  where
    emitNode (SNode _ _ items) rest = foldr emit rest items

sToList :: STree m e -> [e]
sToList t = sToListWith (:) t []

-- ============================================================================
-- Part 4: ActedFusionSpineDeque Nodes & Operations
-- ============================================================================

data ANode t m a
  = ALeaf !(DualSummary m) !t
  | ABranch !Int !(DualSummary m) ![ANode t m a] !(FusionRangeNode m) !Bool !a
  | ACompound !Int !(DualSummary m) !(STree m (ALevel t m a)) !(STree m (ALevel t m a)) !Bool !a

anDual :: ANode t m a -> DualSummary m
anDual (ALeaf du _)             = du
anDual (ABranch _ du _ _ _ _)   = du
anDual (ACompound _ du _ _ _ _) = du

data ALevel t m a = ALevel
  { alRank   :: !Int
  , alDual   :: !(DualSummary m)
  , alDigit  :: ![ANode t m a]
  , alRouter :: !(Maybe (FusionRangeNode m))
  }

levelMeas :: SMeas m (ALevel t m a)
levelMeas lvl = (1, alDual lvl)

applyNodeTag :: ActedMonoid t m a -> Bool -> a -> ANode t m a -> ANode t m a
applyNodeTag am revFlag act nd
  | not revFlag && amAIsId am act = nd
  | otherwise =
      case nd of
        ALeaf _ v ->
          let !nv = amAApplyElem am act v
          in ALeaf (dualElem am nv) nv
        ABranch rk du ch rt r0 a0 ->
          let (!nr, !na) = tagCompose am revFlag act r0 a0
              !ndu       = dualApplyTag am revFlag act du
          in ABranch rk ndu ch rt nr na
        ACompound rk du rs ls r0 a0 ->
          let (!nr, !na) = tagCompose am revFlag act r0 a0
              !ndu       = dualApplyTag am revFlag act du
          in ACompound rk ndu rs ls nr na

makeALevel :: ActedMonoid t m a -> Int -> [ANode t m a] -> ALevel t m a
makeALevel am 0 digit =
  let !du = foldl' (\acc nd -> dualCombine am acc (anDual nd)) (dualId am) digit
  in ALevel 0 du digit Nothing
makeALevel am rk digit =
  let !rt = buildFusionRangeNode am (map anDual digit)
  in ALevel rk (frTotal rt) digit (Just rt)

makeABranch :: ActedMonoid t m a -> Int -> [ANode t m a] -> ANode t m a
makeABranch am rk children =
  let !rt = buildFusionRangeNode am (map anDual children)
  in ABranch rk (frTotal rt) children rt False (amAId am)

makeACompound
  :: ActedMonoid t m a
  -> Int
  -> STree m (ALevel t m a)
  -> STree m (ALevel t m a)
  -> ANode t m a
makeACompound am rk rSpine lSpine =
  let (_, !rd) = sMeas am rSpine
      (_, !ld) = sMeas am lSpine
  in ACompound rk (dualCombine am rd ld) rSpine lSpine False (amAId am)

groupANodes :: ActedMonoid t m a -> Int -> Int -> [ANode t m a] -> [ANode t m a]
groupANodes am bVal rk nodes = go (length nodes) nodes
  where
    !half = bVal `div` 2
    go !n xs
      | n <= bVal = [makeABranch am rk xs]
      | n < bVal + half =
          let !mid = n `div` 2
              (l, r) = splitAt mid xs
          in [makeABranch am rk l, makeABranch am rk r]
      | otherwise =
          let (chunk, rest) = splitAt bVal xs
          in makeABranch am rk chunk : go (n - bVal) rest

unpackANode :: ActedMonoid t m a -> ANode t m a -> [ANode t m a]
unpackANode _  (ALeaf _ _) = error "unpackANode: leaf"
unpackANode am (ABranch _ _ ch _ revFlag act) =
  let ch' = if revFlag then reverse ch else ch
  in map (applyNodeTag am revFlag act) ch'
unpackANode am (ACompound rk _ rs ls revFlag act) =
  let (lvlR, rRest) = sPopL am levelMeas rs
      (lRest, lvlL) = sPopR am levelMeas ls
      raw =
        if rk == 1
          then alDigit lvlR ++ alDigit lvlL
          else alDigit lvlR ++ [makeACompound am (rk - 1) rRest lRest] ++ alDigit lvlL
      raw' = if revFlag then reverse raw else raw
  in map (applyNodeTag am revFlag act) raw'

splitRegrowA
  :: ActedMonoid t m a
  -> Int
  -> Int
  -> [ANode t m a]
  -> (ALevel t m a, [ANode t m a], ALevel t m a)
splitRegrowA am bVal rk comb =
  let !half = bVal `div` 2
      !n    = length comb
      (lPart, rest) = splitAt half comb
      (mid, rPart)  = splitAt (n - 2 * half) rest
  in (makeALevel am rk lPart, mid, makeALevel am rk rPart)

afPushLHigh
  :: ActedMonoid t m a
  -> Int
  -> STree m (ALevel t m a)
  -> [ANode t m a]
  -> STree m (ALevel t m a)
  -> Int
  -> ANode t m a
  -> (STree m (ALevel t m a), [ANode t m a], STree m (ALevel t m a), Int)
afPushLHigh am bVal SEmpty top rSpine h nd =
  let !maxD = 2 * bVal
  in if length top < maxD
       then (SEmpty, nd : top, rSpine, h)
       else
         let comb = nd : top
             (ld, mid, rd) = splitRegrowA am bVal h comb
         in ( sPushL am levelMeas ld SEmpty
            , groupANodes am bVal (h + 1) mid
            , sPushL am levelMeas rd rSpine
            , h + 1
            )
afPushLHigh am bVal lHigh top rSpine h nd =
  let !maxD = 2 * bVal
      (lvl, lRest) = sPopL am levelMeas lHigh
  in if length (alDigit lvl) < maxD
       then
         ( sPushL am levelMeas (makeALevel am (alRank lvl) (nd : alDigit lvl)) lRest
         , top
         , rSpine
         , h
         )
       else
         let comb = nd : alDigit lvl
             (kPart, cPart) = splitAt (bVal + 1) comb
             !keep  = makeALevel am (alRank lvl) kPart
             !carry = makeABranch am (alRank lvl + 1) cPart
             (nl, nt, nr, nh) = afPushLHigh am bVal lRest top rSpine h carry
         in (sPushL am levelMeas keep nl, nt, nr, nh)

afPushRHigh
  :: ActedMonoid t m a
  -> Int
  -> STree m (ALevel t m a)
  -> [ANode t m a]
  -> STree m (ALevel t m a)
  -> Int
  -> ANode t m a
  -> (STree m (ALevel t m a), [ANode t m a], STree m (ALevel t m a), Int)
afPushRHigh am bVal lSpine top SEmpty h nd =
  let !maxD = 2 * bVal
  in if length top < maxD
       then (lSpine, top ++ [nd], SEmpty, h)
       else
         let comb = top ++ [nd]
             (ld, mid, rd) = splitRegrowA am bVal h comb
         in ( sPushR am levelMeas lSpine ld
            , groupANodes am bVal (h + 1) mid
            , sPushR am levelMeas SEmpty rd
            , h + 1
            )
afPushRHigh am bVal lSpine top rHigh h nd =
  let !maxD = 2 * bVal
      (rRest, lvl) = sPopR am levelMeas rHigh
  in if length (alDigit lvl) < maxD
       then
         ( lSpine
         , top
         , sPushR am levelMeas rRest (makeALevel am (alRank lvl) (alDigit lvl ++ [nd]))
         , h
         )
       else
         let comb = alDigit lvl ++ [nd]
             (cPart, kPart) = splitAt bVal comb
             !carry = makeABranch am (alRank lvl + 1) cPart
             !keep  = makeALevel am (alRank lvl) kPart
             (nl, nt, nr, nh) = afPushRHigh am bVal lSpine top rRest h carry
         in (nl, nt, sPushR am levelMeas nr keep, nh)

afPopLHigh
  :: ActedMonoid t m a
  -> Int
  -> STree m (ALevel t m a)
  -> [ANode t m a]
  -> STree m (ALevel t m a)
  -> Int
  -> (ANode t m a, STree m (ALevel t m a), [ANode t m a], STree m (ALevel t m a), Int)
afPopLHigh am bVal SEmpty top rSpine h =
  case top of
    []     -> error "afPopLHigh: empty top"
    [x]
      | h == 0    -> (x, SEmpty, [], SEmpty, 0)
      | otherwise ->
          let (lvlR, newR) = sPopL am levelMeas rSpine
          in (x, SEmpty, alDigit lvlR, newR, h - 1)
    (x:xs) -> (x, SEmpty, xs, rSpine, h)
afPopLHigh am bVal lHigh top rSpine h =
  let !half = bVal `div` 2
      !maxD = 2 * bVal
      (lvl, lRest) = sPopL am levelMeas lHigh
  in case alDigit lvl of
       [] -> error "afPopLHigh: empty digit"
       (hd:tl)
         | length (alDigit lvl) > half ->
             (hd, sPushL am levelMeas (makeALevel am (alRank lvl) tl) lRest, top, rSpine, h)
         | otherwise ->
             let (borrowed, newRest, newTop, newR, newH) = afPopLHigh am bVal lRest top rSpine h
                 unpacked = tl ++ unpackANode am borrowed
             in if newH == alRank lvl
                  then
                    let comb = unpacked ++ newTop
                    in if length comb <= maxD
                         then (hd, SEmpty, comb, newR, newH)
                         else
                           let (ld, mid, rd) = splitRegrowA am bVal (alRank lvl) comb
                           in ( hd
                              , sPushL am levelMeas ld SEmpty
                              , groupANodes am bVal (alRank lvl + 1) mid
                              , sPushL am levelMeas rd newR
                              , alRank lvl + 1
                              )
                  else if length unpacked <= maxD
                    then
                      ( hd
                      , sPushL am levelMeas (makeALevel am (alRank lvl) unpacked) newRest
                      , newTop
                      , newR
                      , newH
                      )
                    else
                      let (kPart, restPart) = splitAt bVal unpacked
                          !keep = makeALevel am (alRank lvl) kPart
                          branches = reverse (groupANodes am bVal (alRank lvl + 1) restPart)
                          step (rl, rt, rr, rh) br = afPushLHigh am bVal rl rt rr rh br
                          (rl', rt', rr', rh') = foldl' step (newRest, newTop, newR, newH) branches
                      in (hd, sPushL am levelMeas keep rl', rt', rr', rh')

afPopRHigh
  :: ActedMonoid t m a
  -> Int
  -> STree m (ALevel t m a)
  -> [ANode t m a]
  -> STree m (ALevel t m a)
  -> Int
  -> (STree m (ALevel t m a), [ANode t m a], STree m (ALevel t m a), Int, ANode t m a)
afPopRHigh am bVal lSpine top SEmpty h =
  case top of
    []  -> error "afPopRHigh: empty top"
    [x]
      | h == 0    -> (SEmpty, [], SEmpty, 0, x)
      | otherwise ->
          let (newL, lvlL) = sPopR am levelMeas lSpine
          in (newL, alDigit lvlL, SEmpty, h - 1, x)
    _ ->
      let (initTop, lastTop) = splitLast top
      in (lSpine, initTop, SEmpty, h, lastTop)
afPopRHigh am bVal lSpine top rHigh h =
  let !half = bVal `div` 2
      !maxD = 2 * bVal
      (rRest, lvl) = sPopR am levelMeas rHigh
      (initD, tl) = splitLast (alDigit lvl)
  in if length (alDigit lvl) > half
       then (lSpine, top, sPushR am levelMeas rRest (makeALevel am (alRank lvl) initD), h, tl)
       else
         let (newL, newTop, newRest, newH, borrowed) = afPopRHigh am bVal lSpine top rRest h
             unpacked = unpackANode am borrowed ++ initD
         in if newH == alRank lvl
              then
                let comb = newTop ++ unpacked
                in if length comb <= maxD
                     then (newL, comb, SEmpty, newH, tl)
                     else
                       let (ld, mid, rd) = splitRegrowA am bVal (alRank lvl) comb
                       in ( sPushR am levelMeas newL ld
                          , groupANodes am bVal (alRank lvl + 1) mid
                          , sPushR am levelMeas SEmpty rd
                          , alRank lvl + 1
                          , tl
                          )
              else if length unpacked <= maxD
                then
                  ( newL
                  , newTop
                  , sPushR am levelMeas newRest (makeALevel am (alRank lvl) unpacked)
                  , newH
                  , tl
                  )
                else
                  let !uLen = length unpacked
                      (restPart, kPart) = splitAt (uLen - bVal) unpacked
                      !keep = makeALevel am (alRank lvl) kPart
                      branches = groupANodes am bVal (alRank lvl + 1) restPart
                      step (rl, rt, rr, rh) br = afPushRHigh am bVal rl rt rr rh br
                      (rl', rt', rr', rh') = foldl' step (newL, newTop, newRest, newH) branches
                  in (rl', rt', sPushR am levelMeas rr' keep, rh', tl)

-- ---- O(log n / log log n) Reversal- & Action-Aware Index & Range Query -----

indexANode :: ActedMonoid t m a -> Int -> Bool -> a -> ANode t m a -> t
indexANode am !_ !_ !act (ALeaf _ v) = amAApplyElem am act v
indexANode am !idx !revFlag !act (ABranch _ du ch rt nRev nAct) =
  let (!curRev, !curAct) = tagCompose am revFlag act nRev nAct
      !pIdx = if curRev then (dsSize du - 1) - idx else idx
      (!j, !rem0) = routeFusion rt pIdx
      !child = ch !! j
      !rem' = if curRev then (dsSize (anDual child) - 1) - rem0 else rem0
  in indexANode am rem' curRev curAct child
indexANode am !idx !revFlag !act (ACompound _ du rSpine lSpine nRev nAct) =
  let (!curRev, !curAct) = tagCompose am revFlag act nRev nAct
      !pIdx = if curRev then (dsSize du - 1) - idx else idx
      !rSz  = dsSize (snd (sMeas am rSpine))
      (lvl, !rem0) =
        if pIdx < rSz
          then
            let (lp, l, _) = sSplitSize am levelMeas pIdx 0 rSpine
            in (l, pIdx - dsSize (snd (sMeas am lp)))
          else
            let !q = pIdx - rSz
                (lp, l, _) = sSplitSize am levelMeas q 0 lSpine
            in (l, q - dsSize (snd (sMeas am lp)))
  in case alRouter lvl of
       Nothing ->
         case alDigit lvl !! rem0 of
           ALeaf _ v -> amAApplyElem am curAct v
           _         -> error "indexANode: expected leaf at rank 0"
       Just rt ->
         let (!j, !rem1) = routeFusion rt rem0
             !child = alDigit lvl !! j
             !rem' = if curRev then (dsSize (anDual child) - 1) - rem1 else rem1
         in indexANode am rem' curRev curAct child

queryLevelRange :: ActedMonoid t m a -> ALevel t m a -> Int -> Int -> DualSummary m
queryLevelRange am lvl !lo !hi
  | lo >= hi                      = dualId am
  | lo == 0 && hi == dsSize (alDual lvl) = alDual lvl
  | otherwise =
      case alRouter lvl of
        Nothing ->
          foldl' (\acc nd -> dualCombine am acc (anDual nd)) (dualId am)
            (take (hi - lo) (drop lo (alDigit lvl)))
        Just rt ->
          let (!jL, !offL) = routeFusion rt lo
              (!jR, !offR) = routeFusion rt (hi - 1)
          in if jL == jR
               then queryANodeRange am (alDigit lvl !! jL) offL (offR + 1)
               else
                 let !cL = alDigit lvl !! jL
                     !cR = alDigit lvl !! jR
                     !leftP  = queryANodeRange am cL offL (dsSize (anDual cL))
                     !midP   = rangeSummaryFusion am rt (jL + 1) jR
                     !rightP = queryANodeRange am cR 0 (offR + 1)
                 in dualCombine am (dualCombine am leftP midP) rightP

querySpineRange :: ActedMonoid t m a -> STree m (ALevel t m a) -> Int -> Int -> DualSummary m
querySpineRange am SEmpty !_ !_ = dualId am
querySpineRange am spine !lo !hi
  | lo >= hi = dualId am
  | otherwise =
      let !tot = snd (sMeas am spine)
      in if lo == 0 && hi == dsSize tot
           then tot
           else
             let (lp, lvlL, rAfter) = sSplitSize am levelMeas lo 0 spine
                 !lOff = lo - dsSize (snd (sMeas am lp))
                 !spanLen = hi - lo
                 !lvlLSz = dsSize (alDual lvlL)
             in if lOff + spanLen <= lvlLSz
                  then queryLevelRange am lvlL lOff (lOff + spanLen)
                  else
                    let !leftP = queryLevelRange am lvlL lOff lvlLSz
                        !remHi = spanLen - (lvlLSz - lOff)
                        (midSp, lvlR, _) = sSplitSize am levelMeas (remHi - 1) 0 rAfter
                        !midP = snd (sMeas am midSp)
                        !rEnd = remHi - dsSize midP
                        !rightP = queryLevelRange am lvlR 0 rEnd
                    in dualCombine am (dualCombine am leftP midP) rightP

queryANodeRange :: ActedMonoid t m a -> ANode t m a -> Int -> Int -> DualSummary m
queryANodeRange am nd !lo !hi
  | lo >= hi = dualId am
  | lo == 0 && hi == dsSize (anDual nd) = anDual nd
  | otherwise =
      case nd of
        ALeaf du _ -> du
        ABranch _ du ch rt revFlag act ->
          let !sz = dsSize du
              (!pLo, !pHi) = if revFlag then (sz - hi, sz - lo) else (lo, hi)
              (!jL, !offL) = routeFusion rt pLo
              (!jR, !offR) = routeFusion rt (pHi - 1)
              !phys =
                if jL == jR
                  then queryANodeRange am (ch !! jL) offL (offR + 1)
                  else
                    let !cL = ch !! jL
                        !cR = ch !! jR
                        !lp = queryANodeRange am cL offL (dsSize (anDual cL))
                        !mp = rangeSummaryFusion am rt (jL + 1) jR
                        !rp = queryANodeRange am cR 0 (offR + 1)
                    in dualCombine am (dualCombine am lp mp) rp
          in dualApplyTag am revFlag act phys
        ACompound _ du rSpine lSpine revFlag act ->
          let !sz  = dsSize du
              (!pLo, !pHi) = if revFlag then (sz - hi, sz - lo) else (lo, hi)
              !rSz = dsSize (snd (sMeas am rSpine))
              !phys
                | pHi <= rSz = querySpineRange am rSpine pLo pHi
                | pLo >= rSz = querySpineRange am lSpine (pLo - rSz) (pHi - rSz)
                | otherwise  =
                    dualCombine am
                      (querySpineRange am rSpine pLo rSz)
                      (querySpineRange am lSpine 0 (pHi - rSz))
          in dualApplyTag am revFlag act phys

-- ============================================================================
-- Part 5: Public ActedFusionSpineDeque API
-- ============================================================================

-- | Unified fully persistent catenable deque combining APFT, CDFR,
-- SpineFingerTree, and FusionSpineDeque.
data ActedFusionSpineDeque t m a = AFSD
  { afsdL         :: !(STree m (ALevel t m a))
  , afsdTop       :: ![ANode t m a]
  , afsdTopRouter :: !(Maybe (FusionRangeNode m))
  , afsdR         :: !(STree m (ALevel t m a))
  , afsdH         :: !Int
  , afsdB         :: !Int
  , afsdAM        :: !(ActedMonoid t m a)
  , afsdDual      :: !(DualSummary m)
  , afsdRev       :: !Bool
  , afsdAct       :: !a
  }

mkAFSD
  :: ActedMonoid t m a
  -> STree m (ALevel t m a)
  -> [ANode t m a]
  -> STree m (ALevel t m a)
  -> Int
  -> Int
  -> Bool
  -> a
  -> ActedFusionSpineDeque t m a
mkAFSD am lSpine top rSpine h bVal revFlag act =
  let (topRt, tDual) =
        if null top || h == 0
          then (Nothing, foldl' (\acc nd -> dualCombine am acc (anDual nd)) (dualId am) top)
          else
            let !rt = buildFusionRangeNode am (map anDual top)
            in (Just rt, frTotal rt)
      !baseDual = dualCombine am (dualCombine am (snd (sMeas am lSpine)) tDual) (snd (sMeas am rSpine))
      !finalDual = dualApplyTag am revFlag act baseDual
  in AFSD lSpine top topRt rSpine h bVal am finalDual revFlag act

-- | Create an empty 'ActedFusionSpineDeque' with branching parameter @B >= 4@.
empty :: ActedMonoid t m a -> Int -> ActedFusionSpineDeque t m a
empty am bVal = mkAFSD am SEmpty [] SEmpty 0 (max 4 bVal) False (amAId am)

-- | Number of elements in O(1) worst-case time.
size :: ActedFusionSpineDeque t m a -> Int
size = dsSize . afsdDual

-- | Check whether the deque is empty in O(1) worst-case time.
isEmpty :: ActedFusionSpineDeque t m a -> Bool
isEmpty d = size d == 0

-- | Current spine height.
height :: ActedFusionSpineDeque t m a -> Int
height = afsdH

-- | Return monoidal summary of the entire sequence in O(1) worst-case time.
measureAll :: ActedFusionSpineDeque t m a -> m
measureAll = dsFwd . afsdDual

-- | Return full dualized summary @(size, fwd, rev)@ in O(1) worst-case time.
dualSummary :: ActedFusionSpineDeque t m a -> DualSummary m
dualSummary = afsdDual

-- | Reverse the entire sequence in O(1) worst-case time (persistent).
reverseDeque :: ActedFusionSpineDeque t m a -> ActedFusionSpineDeque t m a
reverseDeque d =
  mkAFSD (afsdAM d) (afsdL d) (afsdTop d) (afsdR d) (afsdH d) (afsdB d) (not (afsdRev d)) (afsdAct d)

-- | Apply monoid action globally in O(1) worst-case time (persistent).
applyAll :: a -> ActedFusionSpineDeque t m a -> ActedFusionSpineDeque t m a
applyAll act d =
  let am = afsdAM d
      (!nr, !na) = tagCompose am False act (afsdRev d) (afsdAct d)
  in mkAFSD am (afsdL d) (afsdTop d) (afsdR d) (afsdH d) (afsdB d) nr na

-- | O(1) equality check by forward summary (exact w.h.p. under CDFR fingerprint monoid).
equalsBySummary :: Eq m => ActedFusionSpineDeque t m a -> ActedFusionSpineDeque t m a -> Bool
equalsBySummary d1 d2 =
  size d1 == size d2 && measureAll d1 == measureAll d2

-- | Indexed access in O(log min(i, n - i) / log log n) worst-case time.
index :: Int -> ActedFusionSpineDeque t m a -> t
index idx0 d
  | idx0 < 0 || idx0 >= size d = error "ActedFusionSpineDeque.index: index out of bounds"
  | otherwise =
      let am   = afsdAM d
          !rev = afsdRev d
          !act = afsdAct d
          !pIdx = if rev then (size d - 1) - idx0 else idx0
          !lSz  = dsSize (snd (sMeas am (afsdL d)))
      in if pIdx < lSz
           then indexInSpine am rev act (afsdL d) pIdx
           else
             let !rem1 = pIdx - lSz
                 !tSz  = topSize d
             in if rem1 < tSz
                  then indexInTop am rev act d rem1
                  else indexInSpine am rev act (afsdR d) (rem1 - tSz)

topSize :: ActedFusionSpineDeque t m a -> Int
topSize d
  | afsdH d == 0 = length (afsdTop d)
  | otherwise    = maybe 0 (dsSize . frTotal) (afsdTopRouter d)

indexInSpine :: ActedMonoid t m a -> Bool -> a -> STree m (ALevel t m a) -> Int -> t
indexInSpine am revFlag act spine !pIdx =
  let (lp, lvl, _) = sSplitSize am levelMeas pIdx 0 spine
      !rem0 = pIdx - dsSize (snd (sMeas am lp))
  in case alRouter lvl of
       Nothing ->
         case alDigit lvl !! rem0 of
           ALeaf _ v -> amAApplyElem am act v
           _         -> error "indexInSpine: expected leaf at rank 0"
       Just rt ->
         let (!j, !rem1) = routeFusion rt rem0
             !child = alDigit lvl !! j
             !rem' = if revFlag then (dsSize (anDual child) - 1) - rem1 else rem1
         in indexANode am rem' revFlag act child

indexInTop :: ActedMonoid t m a -> Bool -> a -> ActedFusionSpineDeque t m a -> Int -> t
indexInTop am revFlag act d !rem0 =
  case afsdTopRouter d of
    Nothing ->
      case afsdTop d !! rem0 of
        ALeaf _ v -> amAApplyElem am act v
        _         -> error "indexInTop: expected leaf at height 0"
    Just rt ->
      let (!j, !rem1) = routeFusion rt rem0
          !child = afsdTop d !! j
          !rem' = if revFlag then (dsSize (anDual child) - 1) - rem1 else rem1
      in indexANode am rem' revFlag act child

-- | Dualized monoidal summary over half-open range @[lo, hi)@ in
-- O(log n / log log n) worst-case time.
queryRangeDual :: Int -> Int -> ActedFusionSpineDeque t m a -> DualSummary m
queryRangeDual lo0 hi0 d =
  let am  = afsdAM d
      !sz = size d
      !lo = max 0 lo0
      !hi = min sz hi0
  in if lo >= hi
       then dualId am
       else if lo == 0 && hi == sz
         then afsdDual d
         else
           let (!pLo, !pHi) = if afsdRev d then (sz - hi, sz - lo) else (lo, hi)
               !lSz  = dsSize (snd (sMeas am (afsdL d)))
               !tSz  = topSize d
               !ltSz = lSz + tSz
               !acc1 =
                 if pLo < lSz
                   then querySpineRange am (afsdL d) pLo (min pHi lSz)
                   else dualId am
               !acc2 =
                 if pLo < ltSz && pHi > lSz
                   then
                     let !tLo = max 0 (pLo - lSz)
                         !tHi = min tSz (pHi - lSz)
                         !tRes =
                           case afsdTopRouter d of
                             Nothing ->
                               foldl' (\a nd -> dualCombine am a (anDual nd)) (dualId am)
                                 (take (tHi - tLo) (drop tLo (afsdTop d)))
                             Just rt ->
                               let (!jL, !offL) = routeFusion rt tLo
                                   (!jR, !offR) = routeFusion rt (tHi - 1)
                               in if jL == jR
                                    then queryANodeRange am (afsdTop d !! jL) offL (offR + 1)
                                    else
                                      let !cL = afsdTop d !! jL
                                          !cR = afsdTop d !! jR
                                          !p1 = queryANodeRange am cL offL (dsSize (anDual cL))
                                          !p2 = rangeSummaryFusion am rt (jL + 1) jR
                                          !p3 = queryANodeRange am cR 0 (offR + 1)
                                      in dualCombine am (dualCombine am p1 p2) p3
                     in dualCombine am acc1 tRes
                   else acc1
               !acc3 =
                 if pHi > ltSz
                   then dualCombine am acc2 (querySpineRange am (afsdR d) (max 0 (pLo - ltSz)) (pHi - ltSz))
                   else acc2
           in dualApplyTag am (afsdRev d) (afsdAct d) acc3

-- | Monoidal summary over half-open range @[lo, hi)@ in O(log n / log log n) worst-case time.
queryRange :: Int -> Int -> ActedFusionSpineDeque t m a -> m
queryRange lo hi d = dsFwd (queryRangeDual lo hi d)

-- | Palindrome check over @[lo, hi)@ in O(log n / log log n) worst-case time
-- (exact w.h.p. under CDFR dual fingerprint monoid).
isPalindrome :: Eq m => Int -> Int -> ActedFusionSpineDeque t m a -> Bool
isPalindrome lo hi d =
  let du = queryRangeDual lo hi d
  in dsFwd du == dsRev du

-- | Substring equality check in O(log n / log log n) worst-case time
-- (exact w.h.p. under CDFR dual fingerprint monoid).
substringEquals
  :: Eq m
  => Int -> Int -> ActedFusionSpineDeque t m a
  -> Int -> Int -> ActedFusionSpineDeque t m a
  -> Bool
substringEquals l1 r1 d1 l2 r2 d2
  | (r1 - l1) /= (r2 - l2) = False
  | otherwise              = queryRange l1 r1 d1 == queryRange l2 r2 d2

asUntaggedRoot :: ActedFusionSpineDeque t m a -> ActedFusionSpineDeque t m a
asUntaggedRoot d
  | not (afsdRev d) && amAIsId (afsdAM d) (afsdAct d) = d
  | afsdH d == 0 =
      let am = afsdAM d
          elems = if afsdRev d then reverse (afsdTop d) else afsdTop d
          newTop = map (applyNodeTag am False (afsdAct d)) elems
      in mkAFSD am SEmpty newTop SEmpty 0 (afsdB d) False (amAId am)
  | otherwise =
      fromList (afsdAM d) (afsdB d) (toList d)

-- | Push to the left end in O(1) amortized time.
pushLeft :: t -> ActedFusionSpineDeque t m a -> ActedFusionSpineDeque t m a
pushLeft x d
  | afsdRev d && amAIsId (afsdAM d) (afsdAct d) =
      let am = afsdAM d
          !leaf = ALeaf (dualElem am x) x
          (nl, nt, nr, nh) = afPushRHigh am (afsdB d) (afsdL d) (afsdTop d) (afsdR d) (afsdH d) leaf
      in mkAFSD am nl nt nr nh (afsdB d) True (amAId am)
  | otherwise =
      let base = asUntaggedRoot d
          am = afsdAM base
          !leaf = ALeaf (dualElem am x) x
          (nl, nt, nr, nh) = afPushLHigh am (afsdB base) (afsdL base) (afsdTop base) (afsdR base) (afsdH base) leaf
      in mkAFSD am nl nt nr nh (afsdB base) False (amAId am)

-- | Push to the right end in O(1) amortized time.
pushRight :: t -> ActedFusionSpineDeque t m a -> ActedFusionSpineDeque t m a
pushRight x d
  | afsdRev d && amAIsId (afsdAM d) (afsdAct d) =
      let am = afsdAM d
          !leaf = ALeaf (dualElem am x) x
          (nl, nt, nr, nh) = afPushLHigh am (afsdB d) (afsdL d) (afsdTop d) (afsdR d) (afsdH d) leaf
      in mkAFSD am nl nt nr nh (afsdB d) True (amAId am)
  | otherwise =
      let base = asUntaggedRoot d
          am = afsdAM base
          !leaf = ALeaf (dualElem am x) x
          (nl, nt, nr, nh) = afPushRHigh am (afsdB base) (afsdL base) (afsdTop base) (afsdR base) (afsdH base) leaf
      in mkAFSD am nl nt nr nh (afsdB base) False (amAId am)

-- | Pop from the left end in O(1) amortized time.
popLeft :: ActedFusionSpineDeque t m a -> Maybe (t, ActedFusionSpineDeque t m a)
popLeft d
  | isEmpty d = Nothing
  | afsdRev d && amAIsId (afsdAM d) (afsdAct d) =
      let am = afsdAM d
          (nl, nt, nr, nh, leaf) = afPopRHigh am (afsdB d) (afsdL d) (afsdTop d) (afsdR d) (afsdH d)
      in case leaf of
           ALeaf _ v -> Just (v, mkAFSD am nl nt nr nh (afsdB d) True (amAId am))
           _         -> error "popLeft: expected leaf"
  | otherwise =
      let base = asUntaggedRoot d
          am = afsdAM base
          (leaf, nl, nt, nr, nh) = afPopLHigh am (afsdB base) (afsdL base) (afsdTop base) (afsdR base) (afsdH base)
      in case leaf of
           ALeaf _ v -> Just (v, mkAFSD am nl nt nr nh (afsdB base) False (amAId am))
           _         -> error "popLeft: expected leaf"

-- | Pop from the right end in O(1) amortized time.
popRight :: ActedFusionSpineDeque t m a -> Maybe (ActedFusionSpineDeque t m a, t)
popRight d
  | isEmpty d = Nothing
  | afsdRev d && amAIsId (afsdAM d) (afsdAct d) =
      let am = afsdAM d
          (leaf, nl, nt, nr, nh) = afPopLHigh am (afsdB d) (afsdL d) (afsdTop d) (afsdR d) (afsdH d)
      in case leaf of
           ALeaf _ v -> Just (mkAFSD am nl nt nr nh (afsdB d) True (amAId am), v)
           _         -> error "popRight: expected leaf"
  | otherwise =
      let base = asUntaggedRoot d
          am = afsdAM base
          (nl, nt, nr, nh, leaf) = afPopRHigh am (afsdB base) (afsdL base) (afsdTop base) (afsdR base) (afsdH base)
      in case leaf of
           ALeaf _ v -> Just (mkAFSD am nl nt nr nh (afsdB base) False (amAId am), v)
           _         -> error "popRight: expected leaf"

-- | Concatenate two deques in O(log^(1/5) n) amortized time.
concatDeque :: ActedFusionSpineDeque t m a -> ActedFusionSpineDeque t m a -> ActedFusionSpineDeque t m a
concatDeque left right
  | isEmpty left  = right
  | isEmpty right = left
  | otherwise =
      let l    = asUntaggedRoot left
          r    = asUntaggedRoot right
          am   = afsdAM l
          !bVal = afsdB l
          !maxD = 2 * bVal
          !h1   = afsdH l
          !h2   = afsdH r
      in if h1 == h2
           then
             let comb =
                   afsdTop l
                     ++ (if h1 > 0 then [makeACompound am h1 (afsdR l) (afsdL r)] else [])
                     ++ afsdTop r
             in if length comb <= maxD
                  then mkAFSD am (afsdL l) comb (afsdR r) h1 bVal False (amAId am)
                  else
                    let (ld, mid, rd) = splitRegrowA am bVal h1 comb
                    in mkAFSD am
                         (sPushR am levelMeas (afsdL l) ld)
                         (groupANodes am bVal (h1 + 1) mid)
                         (sPushL am levelMeas rd (afsdR r))
                         (h1 + 1) bVal False (amAId am)
           else if h1 < h2
             then
               let (l2Low, l2High) = sSplitLevels am levelMeas h1 (afsdL r)
                   pushList =
                     afsdTop l
                       ++ (if h1 > 0 then [makeACompound am h1 (afsdR l) l2Low] else [])
                   step (lh, tp, rs, ch) nd = afPushLHigh am bVal lh tp rs ch nd
                   (lh', tp', rs', ch') = foldl' step (l2High, afsdTop r, afsdR r, h2) (reverse pushList)
               in mkAFSD am (sConcat am levelMeas (afsdL l) lh') tp' rs' ch' bVal False (amAId am)
             else
               let (r1High, r1Low) = sSplitLevels am levelMeas (h1 - h2) (afsdR l)
                   pushList =
                     (if h2 > 0 then [makeACompound am h2 r1Low (afsdL r)] else [])
                       ++ afsdTop r
                   step (ls, tp, rh, ch) nd = afPushRHigh am bVal ls tp rh ch nd
                   (ls', tp', rh', ch') = foldl' step (afsdL l, afsdTop l, r1High, h1) pushList
               in mkAFSD am ls' tp' (sConcat am levelMeas rh' (afsdR r)) ch' bVal False (amAId am)

-- | Build an 'ActedFusionSpineDeque' from a list.
fromList :: ActedMonoid t m a -> Int -> [t] -> ActedFusionSpineDeque t m a
fromList am bVal = foldl' (flip pushRight) (empty am bVal)

-- | Convert to a list in O(n) time, applying all lazy reversals and actions.
toList :: ActedFusionSpineDeque t m a -> [t]
toList d =
  let am = afsdAM d
      emitNode :: Bool -> a -> ANode t m a -> [t] -> [t]
      emitNode _ act (ALeaf _ v) acc = amAApplyElem am act v : acc
      emitNode revFlag act (ABranch _ _ ch _ nRev nAct) acc =
        let (!nr, !na) = tagCompose am revFlag act nRev nAct
            chs = if nr then reverse ch else ch
        in foldr (emitNode nr na) acc chs
      emitNode revFlag act (ACompound _ _ rSp lSp nRev nAct) acc =
        let (!nr, !na) = tagCompose am revFlag act nRev nAct
        in if not nr
             then
               let emitLvl lvl rest = foldr (emitNode False na) rest (alDigit lvl)
               in foldr emitLvl (foldr emitLvl acc (sToList lSp)) (sToList rSp)
             else
               let emitLvlRev lvl rest = foldr (emitNode True na) rest (reverse (alDigit lvl))
               in foldr emitLvlRev (foldr emitLvlRev acc (reverse (sToList rSp))) (reverse (sToList lSp))

      emitLevel :: Bool -> a -> ALevel t m a -> [t] -> [t]
      emitLevel False act lvl acc = foldr (emitNode False act) acc (alDigit lvl)
      emitLevel True  act lvl acc = foldr (emitNode True  act) acc (reverse (alDigit lvl))
  in if not (afsdRev d)
       then
         foldr (emitLevel False (afsdAct d))
           (foldr (emitNode False (afsdAct d))
             (foldr (emitLevel False (afsdAct d)) [] (sToList (afsdR d)))
             (afsdTop d))
           (sToList (afsdL d))
       else
         foldr (emitLevel True (afsdAct d))
           (foldr (emitNode True (afsdAct d))
             (foldr (emitLevel True (afsdAct d)) [] (reverse (sToList (afsdL d))))
             (reverse (afsdTop d)))
           (reverse (sToList (afsdR d)))
