{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | SpineFingerTree: Spine-Bootstrapped Measured Catenable Deque in Haskell.
--
-- Improves Hinze-Paterson measured finger trees (2006) by exponentially
-- accelerating catenation from O(log min(n1, n2)) to O(log log min(n1, n2))
-- amortized (and O(1) worst-case for equal-height trees), while preserving:
--   * pushLeft / pushRight / popLeft / popRight : O(1) amortized
--   * measureTree                               : O(1) worst-case
--   * index / findFirst                         : O(log min(i, n - i))
--   * Full persistence (purely functional)
--
-- Zero external dependencies (requires only @base@).
module SpineFingerTree
  ( Measured(..)
  , SpineFingerTree
  , empty
  , null
  , size
  , height
  , measureTree
  , pushLeft
  , pushRight
  , popLeft
  , popRight
  , concat
  , index
  , findFirst
  , fromList
  , toList
  -- * Reference Hinze-Paterson BaseFT (exposed for benchmarking)
  , BaseFT
  , ftEmpty
  , ftPushLeft
  , ftPushRight
  , ftPopLeft
  , ftPopRight
  , ftConcat
  , ftMeasure
  , ftToList
  ) where

import Prelude hiding (concat, null)

-- ============================================================================
-- Measured Typeclass
-- ============================================================================

class Monoid v => Measured v a | a -> v where
  measure :: a -> v

-- ============================================================================
-- Part 1: Standard Hinze-Paterson Measured 2-3 Finger Tree (BaseFT)
-- ============================================================================

data Digit a
  = One a
  | Two a a
  | Three a a a
  | Four a a a a
  deriving (Show)

digitToList :: Digit a -> [a]
digitToList (One a)        = [a]
digitToList (Two a b)      = [a, b]
digitToList (Three a b c)  = [a, b, c]
digitToList (Four a b c d) = [a, b, c, d]

listToDigit :: [a] -> Digit a
listToDigit [a]          = One a
listToDigit [a, b]       = Two a b
listToDigit [a, b, c]    = Three a b c
listToDigit [a, b, c, d] = Four a b c d
listToDigit _            = error "listToDigit: expected 1..4 elements"

instance Measured v a => Measured v (Digit a) where
  measure (One a)        = measure a
  measure (Two a b)      = measure a <> measure b
  measure (Three a b c)  = measure a <> measure b <> measure c
  measure (Four a b c d) = measure a <> measure b <> measure c <> measure d

data FTNode v a
  = FTNode2 !v a a
  | FTNode3 !v a a a
  deriving (Show)

instance Monoid v => Measured v (FTNode v a) where
  measure (FTNode2 v _ _)   = v
  measure (FTNode3 v _ _ _) = v

ftNode2 :: Measured v a => a -> a -> FTNode v a
ftNode2 a b = FTNode2 (measure a <> measure b) a b

ftNode3 :: Measured v a => a -> a -> a -> FTNode v a
ftNode3 a b c = FTNode3 (measure a <> measure b <> measure c) a b c

ftNodeToDigit :: FTNode v a -> Digit a
ftNodeToDigit (FTNode2 _ a b)   = Two a b
ftNodeToDigit (FTNode3 _ a b c) = Three a b c

data BaseFT v a
  = FTEmpty
  | FTSingle a
  | FTDeep !v !(Digit a) (BaseFT v (FTNode v a)) !(Digit a)
  deriving (Show)

ftEmpty :: BaseFT v a
ftEmpty = FTEmpty

ftMeasure :: Measured v a => BaseFT v a -> v
ftMeasure FTEmpty          = mempty
ftMeasure (FTSingle a)     = measure a
ftMeasure (FTDeep v _ _ _) = v

instance Measured v a => Measured v (BaseFT v a) where
  measure = ftMeasure

ftDeep :: Measured v a => Digit a -> BaseFT v (FTNode v a) -> Digit a -> BaseFT v a
ftDeep pr m sf = FTDeep (measure pr <> measure m <> measure sf) pr m sf

ftPushLeft :: Measured v a => a -> BaseFT v a -> BaseFT v a
ftPushLeft a FTEmpty                    = FTSingle a
ftPushLeft a (FTSingle b)               = ftDeep (One a) FTEmpty (One b)
ftPushLeft a (FTDeep _ (Four b c d e) m sf) =
  ftDeep (Two a b) (ftPushLeft (ftNode3 c d e) m) sf
ftPushLeft a (FTDeep _ (One b) m sf)    = ftDeep (Two a b) m sf
ftPushLeft a (FTDeep _ (Two b c) m sf)  = ftDeep (Three a b c) m sf
ftPushLeft a (FTDeep _ (Three b c d) m sf) = ftDeep (Four a b c d) m sf

ftPushRight :: Measured v a => BaseFT v a -> a -> BaseFT v a
ftPushRight FTEmpty a                    = FTSingle a
ftPushRight (FTSingle b) a               = ftDeep (One b) FTEmpty (One a)
ftPushRight (FTDeep _ pr m (Four b c d e)) a =
  ftDeep pr (ftPushRight m (ftNode3 b c d)) (Two e a)
ftPushRight (FTDeep _ pr m (One b)) a    = ftDeep pr m (Two b a)
ftPushRight (FTDeep _ pr m (Two b c)) a  = ftDeep pr m (Three b c a)
ftPushRight (FTDeep _ pr m (Three b c d)) a = ftDeep pr m (Four b c d a)

ftFromList :: Measured v a => [a] -> BaseFT v a
ftFromList = foldl ftPushRight FTEmpty

ftDeepL :: Measured v a => [a] -> BaseFT v (FTNode v a) -> Digit a -> BaseFT v a
ftDeepL [] m sf = case ftPopLeft m of
  Nothing      -> ftFromList (digitToList sf)
  Just (nd, m') -> ftDeep (ftNodeToDigit nd) m' sf
ftDeepL xs m sf = ftDeep (listToDigit xs) m sf

ftDeepR :: Measured v a => Digit a -> BaseFT v (FTNode v a) -> [a] -> BaseFT v a
ftDeepR pr m [] = case ftPopRight m of
  Nothing      -> ftFromList (digitToList pr)
  Just (m', nd) -> ftDeep pr m' (ftNodeToDigit nd)
ftDeepR pr m xs = ftDeep pr m (listToDigit xs)

ftPopLeft :: Measured v a => BaseFT v a -> Maybe (a, BaseFT v a)
ftPopLeft FTEmpty             = Nothing
ftPopLeft (FTSingle a)        = Just (a, FTEmpty)
ftPopLeft (FTDeep _ pr m sf)  = case pr of
  One a        -> Just (a, ftDeepL [] m sf)
  Two a b      -> Just (a, ftDeep (One b) m sf)
  Three a b c  -> Just (a, ftDeep (Two b c) m sf)
  Four a b c d -> Just (a, ftDeep (Three b c d) m sf)

ftPopRight :: Measured v a => BaseFT v a -> Maybe (BaseFT v a, a)
ftPopRight FTEmpty             = Nothing
ftPopRight (FTSingle a)        = Just (FTEmpty, a)
ftPopRight (FTDeep _ pr m sf)  = case sf of
  One a        -> Just (ftDeepR pr m [], a)
  Two a b      -> Just (ftDeep pr m (One a), b)
  Three a b c  -> Just (ftDeep pr m (Two a b), c)
  Four a b c d -> Just (ftDeep pr m (Three a b c), d)

ftNodes :: Measured v a => [a] -> [FTNode v a]
ftNodes [a, b]       = [ftNode2 a b]
ftNodes [a, b, c]    = [ftNode3 a b c]
ftNodes [a, b, c, d] = [ftNode2 a b, ftNode2 c d]
ftNodes (a:b:c:rest) = ftNode3 a b c : ftNodes rest
ftNodes _            = error "ftNodes: fewer than 2 elements"

ftApp3 :: Measured v a => BaseFT v a -> [a] -> BaseFT v a -> BaseFT v a
ftApp3 FTEmpty ts xs      = foldr ftPushLeft xs ts
ftApp3 xs ts FTEmpty      = foldl ftPushRight xs ts
ftApp3 (FTSingle x) ts xs = ftPushLeft x (foldr ftPushLeft xs ts)
ftApp3 xs ts (FTSingle x) = ftPushRight (foldl ftPushRight xs ts) x
ftApp3 (FTDeep _ pr1 m1 sf1) ts (FTDeep _ pr2 m2 sf2) =
  ftDeep pr1 (ftApp3 m1 (ftNodes (digitToList sf1 ++ ts ++ digitToList pr2)) m2) sf2

ftConcat :: Measured v a => BaseFT v a -> BaseFT v a -> BaseFT v a
ftConcat t1 t2 = ftApp3 t1 [] t2

ftSplitList :: Measured v a => (v -> Bool) -> v -> [a] -> ([a], a, [a])
ftSplitList _ _ [x] = ([], x, [])
ftSplitList p acc (x:xs)
  | p acc'    = ([], x, xs)
  | otherwise = let (l, y, r) = ftSplitList p acc' xs in (x:l, y, r)
  where acc' = acc <> measure x
ftSplitList _ _ [] = error "ftSplitList: empty"

ftSplitTree :: Measured v a => (v -> Bool) -> v -> BaseFT v a -> (BaseFT v a, a, BaseFT v a)
ftSplitTree _ _ (FTSingle x) = (FTEmpty, x, FTEmpty)
ftSplitTree p acc (FTDeep _ pr m sf)
  | p vpr =
      let (l, x, r) = ftSplitList p acc (digitToList pr)
      in (ftFromList l, x, ftDeepL r m sf)
  | p vm =
      let (ml, xs, mr) = ftSplitTree p vpr m
          (l, x, r)    = ftSplitList p (vpr <> measure ml) (digitToList (ftNodeToDigit xs))
      in (ftDeepR pr ml l, x, ftDeepL r mr sf)
  | otherwise =
      let (l, x, r) = ftSplitList p vm (digitToList sf)
      in (ftDeepR pr m l, x, ftFromList r)
  where
    vpr = acc <> measure pr
    vm  = vpr <> measure m
ftSplitTree _ _ FTEmpty = error "ftSplitTree: empty"

ftSplit :: Measured v a => (v -> Bool) -> BaseFT v a -> (BaseFT v a, BaseFT v a)
ftSplit _ FTEmpty = (FTEmpty, FTEmpty)
ftSplit p t
  | p (measure t) = let (l, x, r) = ftSplitTree p mempty t in (l, ftPushLeft x r)
  | otherwise     = (t, FTEmpty)

ftToList :: BaseFT v a -> [a]
ftToList FTEmpty          = []
ftToList (FTSingle a)     = [a]
ftToList (FTDeep _ pr m sf) =
  digitToList pr ++ concatMap ftNodeElems (ftToList m) ++ digitToList sf
  where
    ftNodeElems :: FTNode v b -> [b]
    ftNodeElems (FTNode2 _ a b)   = [a, b]
    ftNodeElems (FTNode3 _ a b c) = [a, b, c]

-- ============================================================================
-- Part 2: SpineFingerTree (O(log log min(n1, n2)) Catenation!)
-- ============================================================================

data SpineMeasure v = SpineMeasure
  { smLevels :: !Int
  , smSize   :: !Int
  , smVal    :: !v
  } deriving (Show)

instance Semigroup v => Semigroup (SpineMeasure v) where
  SpineMeasure l1 s1 v1 <> SpineMeasure l2 s2 v2 =
    SpineMeasure (l1 + l2) (s1 + s2) (v1 <> v2)

instance Monoid v => Monoid (SpineMeasure v) where
  mempty = SpineMeasure 0 0 mempty

data SNode v a
  = Leaf !Int !v a
  | Branch2 !Int !Int !v (SNode v a) (SNode v a)
  | Branch3 !Int !Int !v (SNode v a) (SNode v a) (SNode v a)
  | Compound !Int !Int !v !(BaseFT (SpineMeasure v) (Level v a)) !(BaseFT (SpineMeasure v) (Level v a))

snodeSize :: SNode v a -> Int
snodeSize (Leaf s _ _)         = s
snodeSize (Branch2 _ s _ _ _)  = s
snodeSize (Branch3 _ s _ _ _ _) = s
snodeSize (Compound _ s _ _ _) = s

snodeMeasure :: SNode v a -> v
snodeMeasure (Leaf _ v _)         = v
snodeMeasure (Branch2 _ _ v _ _)  = v
snodeMeasure (Branch3 _ _ v _ _ _) = v
snodeMeasure (Compound _ _ v _ _) = v

data Level v a = Level
  { lvlRank    :: !Int
  , lvlSize    :: !Int
  , lvlMeasure :: !v
  , lvlDigit   :: ![SNode v a]  -- invariant: length 1..4
  }

instance Monoid v => Measured (SpineMeasure v) (Level v a) where
  measure lvl = SpineMeasure 1 (lvlSize lvl) (lvlMeasure lvl)

makeLevel :: Monoid v => Int -> [SNode v a] -> Level v a
makeLevel r xs = Level r (sum (map snodeSize xs)) (foldMap snodeMeasure xs) xs

makeBranch2 :: Monoid v => Int -> SNode v a -> SNode v a -> SNode v a
makeBranch2 r a b = Branch2 r (snodeSize a + snodeSize b) (snodeMeasure a <> snodeMeasure b) a b

makeBranch3 :: Monoid v => Int -> SNode v a -> SNode v a -> SNode v a -> SNode v a
makeBranch3 r a b c =
  Branch3 r (snodeSize a + snodeSize b + snodeSize c) (snodeMeasure a <> snodeMeasure b <> snodeMeasure c) a b c

makeCompound :: Monoid v => Int -> BaseFT (SpineMeasure v) (Level v a) -> BaseFT (SpineMeasure v) (Level v a) -> SNode v a
makeCompound r rs ls =
  let SpineMeasure _ s1 v1 = ftMeasure rs
      SpineMeasure _ s2 v2 = ftMeasure ls
  in Compound r (s1 + s2) (v1 <> v2) rs ls

groupNodes :: Monoid v => Int -> [SNode v a] -> [SNode v a]
groupNodes r [a, b]       = [makeBranch2 r a b]
groupNodes r [a, b, c]    = [makeBranch3 r a b c]
groupNodes r [a, b, c, d] = [makeBranch2 r a b, makeBranch2 r c d]
groupNodes r (a:b:c:rest) = makeBranch3 r a b c : groupNodes r rest
groupNodes _ _            = error "groupNodes: fewer than 2 nodes"

-- | O(1) amortized unpacking of any rank-d (d >= 1) node into 2..9 rank-(d-1) nodes.
unpackNode :: Monoid v => SNode v a -> [SNode v a]
unpackNode (Branch2 _ _ _ a b)    = [a, b]
unpackNode (Branch3 _ _ _ a b c)  = [a, b, c]
unpackNode (Compound d _ _ rs ls) =
  case (ftPopLeft rs, ftPopRight ls) of
    (Just (lvlR, rRest), Just (lRest, lvlL))
      | d == 1    -> lvlDigit lvlR ++ lvlDigit lvlL
      | otherwise -> lvlDigit lvlR ++ [makeCompound (d - 1) rRest lRest] ++ lvlDigit lvlL
    _ -> error "unpackNode: invalid compound spine"
unpackNode (Leaf _ _ _) = error "unpackNode: leaf"

-- | Public persistent SpineFingerTree.
data SpineFingerTree v a = SpineFingerTree
  { sftLeft    :: !(BaseFT (SpineMeasure v) (Level v a))
  , sftTop     :: ![SNode v a]   -- length 0 (only if empty) or 1..4
  , sftRight   :: !(BaseFT (SpineMeasure v) (Level v a))
  , sftHeight  :: !Int
  , sftSize    :: !Int
  , sftMeasure :: !v
  }

mkSFT :: Monoid v
      => BaseFT (SpineMeasure v) (Level v a)
      -> [SNode v a]
      -> BaseFT (SpineMeasure v) (Level v a)
      -> Int
      -> SpineFingerTree v a
mkSFT l top r h =
  let SpineMeasure _ sl vl = ftMeasure l
      SpineMeasure _ sr vr = ftMeasure r
      st = sum (map snodeSize top)
      vt = foldMap snodeMeasure top
  in SpineFingerTree l top r h (sl + st + sr) (vl <> vt <> vr)

empty :: Monoid v => SpineFingerTree v a
empty = SpineFingerTree ftEmpty [] ftEmpty 0 0 mempty

null :: SpineFingerTree v a -> Bool
null t = sftSize t == 0

size :: SpineFingerTree v a -> Int
size = sftSize

height :: SpineFingerTree v a -> Int
height = sftHeight

measureTree :: SpineFingerTree v a -> v
measureTree = sftMeasure

-- ---- O(1) Amortized Push & Pop ---------------------------------------------

spinePushLeftHigh
  :: Monoid v
  => BaseFT (SpineMeasure v) (Level v a)
  -> [SNode v a]
  -> BaseFT (SpineMeasure v) (Level v a)
  -> Int
  -> SNode v a
  -> (BaseFT (SpineMeasure v) (Level v a), [SNode v a], BaseFT (SpineMeasure v) (Level v a), Int)
spinePushLeftHigh lHigh top rSpine h nd = case ftPopLeft lHigh of
  Nothing -> case top of
    [a, b, c, d] ->
      let nl = ftPushLeft (makeLevel h [nd, a]) ftEmpty
          nt = [makeBranch2 (h + 1) b c]
          nr = ftPushLeft (makeLevel h [d]) rSpine
      in (nl, nt, nr, h + 1)
    _ -> (ftEmpty, nd : top, rSpine, h)
  Just (lvl, lRest) -> case lvlDigit lvl of
    [a, b, c, d] ->
      let keep  = makeLevel (lvlRank lvl) [nd, a]
          carry = makeBranch3 (lvlRank lvl + 1) b c d
          (nrL, nt, nr, nh) = spinePushLeftHigh lRest top rSpine h carry
      in (ftPushLeft keep nrL, nt, nr, nh)
    xs ->
      (ftPushLeft (makeLevel (lvlRank lvl) (nd : xs)) lRest, top, rSpine, h)

spinePushRightHigh
  :: Monoid v
  => BaseFT (SpineMeasure v) (Level v a)
  -> [SNode v a]
  -> BaseFT (SpineMeasure v) (Level v a)
  -> Int
  -> SNode v a
  -> (BaseFT (SpineMeasure v) (Level v a), [SNode v a], BaseFT (SpineMeasure v) (Level v a), Int)
spinePushRightHigh lSpine top rHigh h nd = case ftPopRight rHigh of
  Nothing -> case top of
    [a, b, c, d] ->
      let nl = ftPushRight lSpine (makeLevel h [a])
          nt = [makeBranch2 (h + 1) b c]
          nr = ftPushRight ftEmpty (makeLevel h [d, nd])
      in (nl, nt, nr, h + 1)
    _ -> (lSpine, top ++ [nd], ftEmpty, h)
  Just (rRest, lvl) -> case lvlDigit lvl of
    [a, b, c, d] ->
      let keep  = makeLevel (lvlRank lvl) [d, nd]
          carry = makeBranch3 (lvlRank lvl + 1) a b c
          (nl, nt, nrR, nh) = spinePushRightHigh lSpine top rRest h carry
      in (nl, nt, ftPushRight nrR keep, nh)
    xs ->
      (lSpine, top, ftPushRight rRest (makeLevel (lvlRank lvl) (xs ++ [nd])), h)

pushLeft :: Measured v a => a -> SpineFingerTree v a -> SpineFingerTree v a
pushLeft x t =
  let leaf = Leaf 1 (measure x) x
      (nl, nt, nr, nh) = spinePushLeftHigh (sftLeft t) (sftTop t) (sftRight t) (sftHeight t) leaf
  in mkSFT nl nt nr nh

pushRight :: Measured v a => SpineFingerTree v a -> a -> SpineFingerTree v a
pushRight t x =
  let leaf = Leaf 1 (measure x) x
      (nl, nt, nr, nh) = spinePushRightHigh (sftLeft t) (sftTop t) (sftRight t) (sftHeight t) leaf
  in mkSFT nl nt nr nh

spinePopLeftHigh
  :: Monoid v
  => BaseFT (SpineMeasure v) (Level v a)
  -> [SNode v a]
  -> BaseFT (SpineMeasure v) (Level v a)
  -> Int
  -> (SNode v a, BaseFT (SpineMeasure v) (Level v a), [SNode v a], BaseFT (SpineMeasure v) (Level v a), Int)
spinePopLeftHigh lHigh top rSpine h = case ftPopLeft lHigh of
  Nothing -> case top of
    [x]
      | h == 0    -> (x, ftEmpty, [], ftEmpty, 0)
      | otherwise -> case ftPopLeft rSpine of
          Just (lvlR, newR) -> (x, ftEmpty, lvlDigit lvlR, newR, h - 1)
          Nothing           -> error "spinePopLeftHigh: invariant violation"
    (x:xs) -> (x, ftEmpty, xs, rSpine, h)
    []     -> error "spinePopLeftHigh: empty"
  Just (lvl, lRest) -> case lvlDigit lvl of
    [hd] ->
      let (borrowed, newRest, newTop, newR, newH) = spinePopLeftHigh lRest top rSpine h
          unpacked = unpackNode borrowed
          r = lvlRank lvl
      in if newH == r
           then
             let comb = unpacked ++ newTop
             in if length comb <= 4
                  then (hd, ftEmpty, comb, newR, newH)
                  else
                    let (ld, mid, rd) = splitForRegrow r comb
                        regTop = groupNodes (r + 1) mid
                    in (hd, ftPushLeft ld ftEmpty, regTop, ftPushLeft rd newR, r + 1)
           else if length unpacked <= 4
             then (hd, ftPushLeft (makeLevel r unpacked) newRest, newTop, newR, newH)
             else
               let keep = makeLevel r (take 2 unpacked)
                   brs  = groupNodes (r + 1) (drop 2 unpacked)
                   (nrL, nt, nr, nh) =
                     foldr (\b (al, at, ar, ah) -> spinePushLeftHigh al at ar ah b)
                           (newRest, newTop, newR, newH) brs
               in (hd, ftPushLeft keep nrL, nt, nr, nh)
    (hd:tl) ->
      (hd, ftPushLeft (makeLevel (lvlRank lvl) tl) lRest, top, rSpine, h)
    [] -> error "spinePopLeftHigh: empty digit"

spinePopRightHigh
  :: Monoid v
  => BaseFT (SpineMeasure v) (Level v a)
  -> [SNode v a]
  -> BaseFT (SpineMeasure v) (Level v a)
  -> Int
  -> (BaseFT (SpineMeasure v) (Level v a), [SNode v a], BaseFT (SpineMeasure v) (Level v a), Int, SNode v a)
spinePopRightHigh lSpine top rHigh h = case ftPopRight rHigh of
  Nothing -> case top of
    [x]
      | h == 0    -> (ftEmpty, [], ftEmpty, 0, x)
      | otherwise -> case ftPopRight lSpine of
          Just (newL, lvlL) -> (newL, lvlDigit lvlL, ftEmpty, h - 1, x)
          Nothing           -> error "spinePopRightHigh: invariant violation"
    xs -> (lSpine, init xs, ftEmpty, h, last xs)
  Just (rRest, lvl) -> case lvlDigit lvl of
    [tl] ->
      let (newL, newTop, newRest, newH, borrowed) = spinePopRightHigh lSpine top rRest h
          unpacked = unpackNode borrowed
          r = lvlRank lvl
      in if newH == r
           then
             let comb = newTop ++ unpacked
             in if length comb <= 4
                  then (newL, comb, ftEmpty, newH, tl)
                  else
                    let (ld, mid, rd) = splitForRegrow r comb
                        regTop = groupNodes (r + 1) mid
                    in (ftPushRight newL ld, regTop, ftPushRight ftEmpty rd, r + 1, tl)
           else if length unpacked <= 4
             then (newL, newTop, ftPushRight newRest (makeLevel r unpacked), newH, tl)
             else
               let n = length unpacked
                   keep = makeLevel r (drop (n - 2) unpacked)
                   brs  = groupNodes (r + 1) (take (n - 2) unpacked)
                   (nl, nt, nrR, nh) =
                     foldl (\(al, at, ar, ah) b -> spinePushRightHigh al at ar ah b)
                           (newL, newTop, newRest, newH) brs
               in (nl, nt, ftPushRight nrR keep, nh, tl)
    xs ->
      (lSpine, top, ftPushRight rRest (makeLevel (lvlRank lvl) (init xs)), h, last xs)

splitForRegrow :: Monoid v => Int -> [SNode v a] -> (Level v a, [SNode v a], Level v a)
splitForRegrow r comb =
  let n = length comb
      mid0 = take (n - 4) (drop 2 comb)
  in if length mid0 == 1
       then (makeLevel r (take 1 comb), take (n - 3) (drop 1 comb), makeLevel r (drop (n - 2) comb))
       else (makeLevel r (take 2 comb), mid0, makeLevel r (drop (n - 2) comb))

popLeft :: Monoid v => SpineFingerTree v a -> Maybe (a, SpineFingerTree v a)
popLeft t
  | null t    = Nothing
  | otherwise =
      let (leaf, nl, nt, nr, nh) = spinePopLeftHigh (sftLeft t) (sftTop t) (sftRight t) (sftHeight t)
      in case leaf of
           Leaf _ _ v -> Just (v, mkSFT nl nt nr nh)
           _          -> error "popLeft: expected leaf"

popRight :: Monoid v => SpineFingerTree v a -> Maybe (SpineFingerTree v a, a)
popRight t
  | null t    = Nothing
  | otherwise =
      let (nl, nt, nr, nh, leaf) = spinePopRightHigh (sftLeft t) (sftTop t) (sftRight t) (sftHeight t)
      in case leaf of
           Leaf _ _ v -> Just (mkSFT nl nt nr nh, v)
           _          -> error "popRight: expected leaf"

-- ---- O(log log min(n1, n2)) Amortized Catenation (O(1) for Equal Height) ---

concat :: Monoid v => SpineFingerTree v a -> SpineFingerTree v a -> SpineFingerTree v a
concat t1 t2
  | null t1   = t2
  | null t2   = t1
  | h1 == h2  =
      let h = h1
          midNodes = sftTop t1 ++ ([makeCompound h (sftRight t1) (sftLeft t2) | h > 0]) ++ sftTop t2
      in if length midNodes <= 4
           then mkSFT (sftLeft t1) midNodes (sftRight t2) h
           else
             let (ld, mid, rd) = splitForRegrow h midNodes
                 newTop = groupNodes (h + 1) mid
             in mkSFT (ftPushRight (sftLeft t1) ld) newTop (ftPushLeft rd (sftRight t2)) (h + 1)
  | h1 < h2   =
      let (l2Low, l2High) = ftSplit (\m -> smLevels m > h1) (sftLeft t2)
          pushList = sftTop t1 ++ ([makeCompound h1 (sftRight t1) l2Low | h1 > 0])
          (curLH, curTop, curR, curH) =
            foldr (\nd (al, at, ar, ah) -> spinePushLeftHigh al at ar ah nd)
                  (l2High, sftTop t2, sftRight t2, h2) pushList
      in mkSFT (ftConcat (sftLeft t1) curLH) curTop curR curH
  | otherwise =
      let (r1High, r1Low) = ftSplit (\m -> smLevels m > (h1 - h2)) (sftRight t1)
          pushList = ([makeCompound h2 r1Low (sftLeft t2) | h2 > 0]) ++ sftTop t2
          (curL, curTop, curRH, curH) =
            foldl (\(al, at, ar, ah) nd -> spinePushRightHigh al at ar ah nd)
                  (sftLeft t1, sftTop t1, r1High, h1) pushList
      in mkSFT curL curTop (ftConcat curRH (sftRight t2)) curH
  where
    h1 = sftHeight t1
    h2 = sftHeight t2

-- ---- O(log min(i, n - i)) Finger-Search Index & Monoid-Guided findFirst ----

indexInNode :: Monoid v => Int -> SNode v a -> a
indexInNode _ (Leaf _ _ v) = v
indexInNode i (Branch2 _ _ _ a b)
  | i < snodeSize a = indexInNode i a
  | otherwise       = indexInNode (i - snodeSize a) b
indexInNode i (Branch3 _ _ _ a b c)
  | i < sa      = indexInNode i a
  | i < sa + sb = indexInNode (i - sa) b
  | otherwise   = indexInNode (i - sa - sb) c
  where sa = snodeSize a; sb = snodeSize b
indexInNode i (Compound _ _ _ rs ls) =
  let rSz = smSize (ftMeasure rs)
  in if i < rSz
       then let (lp, lvl, _) = ftSplitTree (\m -> smSize m > i) mempty rs
                remI = i - smSize (ftMeasure lp)
            in indexInDigit remI (lvlDigit lvl)
       else let rem0 = i - rSz
                (lp, lvl, _) = ftSplitTree (\m -> smSize m > rem0) mempty ls
                remI = rem0 - smSize (ftMeasure lp)
            in indexInDigit remI (lvlDigit lvl)

indexInDigit :: Monoid v => Int -> [SNode v a] -> a
indexInDigit i (nd:nds)
  | i < snodeSize nd = indexInNode i nd
  | otherwise        = indexInDigit (i - snodeSize nd) nds
indexInDigit _ [] = error "indexInDigit: out of bounds"

index :: Monoid v => SpineFingerTree v a -> Int -> a
index t i
  | i < 0 || i >= sftSize t = error "index: out of bounds"
  | i < lSz =
      let (lp, lvl, _) = ftSplitTree (\m -> smSize m > i) mempty (sftLeft t)
      in indexInDigit (i - smSize (ftMeasure lp)) (lvlDigit lvl)
  | i < lSz + tSz =
      indexInDigit (i - lSz) (sftTop t)
  | otherwise =
      let rem0 = i - lSz - tSz
          (lp, lvl, _) = ftSplitTree (\m -> smSize m > rem0) mempty (sftRight t)
      in indexInDigit (rem0 - smSize (ftMeasure lp)) (lvlDigit lvl)
  where
    lSz = smSize (ftMeasure (sftLeft t))
    tSz = sum (map snodeSize (sftTop t))

findInNode :: Monoid v => (v -> Bool) -> v -> SNode v a -> a
findInNode _ _ (Leaf _ _ v) = v
findInNode p acc (Branch2 _ _ _ a b)
  | p acc'    = findInNode p acc a
  | otherwise = findInNode p acc' b
  where acc' = acc <> snodeMeasure a
findInNode p acc (Branch3 _ _ _ a b c)
  | p acc1    = findInNode p acc a
  | p acc2    = findInNode p acc1 b
  | otherwise = findInNode p acc2 c
  where acc1 = acc <> snodeMeasure a; acc2 = acc1 <> snodeMeasure b
findInNode p acc (Compound _ _ _ rs ls) =
  let vr = acc <> smVal (ftMeasure rs)
  in if p vr
       then let (lp, lvl, _) = ftSplitTree (\m -> p (acc <> smVal m)) mempty rs
            in findInDigit p (acc <> smVal (ftMeasure lp)) (lvlDigit lvl)
       else let (lp, lvl, _) = ftSplitTree (\m -> p (vr <> smVal m)) mempty ls
            in findInDigit p (vr <> smVal (ftMeasure lp)) (lvlDigit lvl)

findInDigit :: Monoid v => (v -> Bool) -> v -> [SNode v a] -> a
findInDigit p acc (nd:nds)
  | p acc'    = findInNode p acc nd
  | otherwise = findInDigit p acc' nds
  where acc' = acc <> snodeMeasure nd
findInDigit _ _ [] = error "findInDigit: predicate did not flip"

findFirst :: Monoid v => (v -> Bool) -> SpineFingerTree v a -> Maybe a
findFirst p t
  | null t || not (p (sftMeasure t)) = Nothing
  | p lm =
      let (lp, lvl, _) = ftSplitTree (\m -> p (smVal m)) mempty (sftLeft t)
      in Just (findInDigit p (smVal (ftMeasure lp)) (lvlDigit lvl))
  | p ltm =
      Just (findInDigit p lm (sftTop t))
  | otherwise =
      let (lp, lvl, _) = ftSplitTree (\m -> p (ltm <> smVal m)) mempty (sftRight t)
      in Just (findInDigit p (ltm <> smVal (ftMeasure lp)) (lvlDigit lvl))
  where
    lm  = smVal (ftMeasure (sftLeft t))
    ltm = lm <> foldMap snodeMeasure (sftTop t)

fromList :: Measured v a => [a] -> SpineFingerTree v a
fromList = foldl pushRight empty

toList :: SpineFingerTree v a -> [a]
toList t =
  concatMap (concatMap emitNode . lvlDigit) (ftToList (sftLeft t))
  ++ concatMap emitNode (sftTop t)
  ++ concatMap (concatMap emitNode . lvlDigit) (ftToList (sftRight t))
  where
    emitNode (Leaf _ _ v)          = [v]
    emitNode (Branch2 _ _ _ a b)   = emitNode a ++ emitNode b
    emitNode (Branch3 _ _ _ a b c) = emitNode a ++ emitNode b ++ emitNode c
    emitNode (Compound _ _ _ rs ls) =
      concatMap (concatMap emitNode . lvlDigit) (ftToList rs)
      ++ concatMap (concatMap emitNode . lvlDigit) (ftToList ls)
