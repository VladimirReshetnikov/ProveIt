{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}

-- | Self-contained 2,000-step persistent fuzz test and giant-tree catenation
-- sanity test for SpineFingerTree. Compile with:
--   ghc -O2 -Wall Main.hs SpineFingerTree.hs -o test_sft && ./test_sft
module Main where

import Data.Word (Word64)
import SpineFingerTree
import Prelude hiding (concat, null)

newtype Elem = Elem { unElem :: Int } deriving (Eq, Show)

data SizeSum = SizeSum { ssSize :: !Int, ssSum :: !Int } deriving (Eq, Show)

instance Semigroup SizeSum where
  SizeSum a b <> SizeSum c d = SizeSum (a + c) (b + d)

instance Monoid SizeSum where
  mempty = SizeSum 0 0

instance Measured SizeSum Elem where
  measure (Elem x) = SizeSum 1 x

-- Pure LCG PRNG (zero external dependencies)
nextRng :: Word64 -> (Int, Word64)
nextRng s =
  let s' = s * 6364136223846793005 + 1442695040888963407
      v  = fromIntegral ((s' `div` 4294967296) `mod` 2147483647)
  in (v, s')

replaceAt :: Int -> a -> [a] -> [a]
replaceAt i x xs = take i xs ++ [x] ++ drop (i + 1) xs

runFuzz :: Int -> Word64 -> [(SpineFingerTree SizeSum Elem, [Int])] -> IO ()
runFuzz 0 _ _ = putStrLn "[PASS] 2,000-step Haskell persistent fuzz test passed with zero discrepancies!"
runFuzz n seed pool = do
  let (rOp, s1)  = nextRng seed
      (rIdx, s2) = nextRng s1
      (rVal, s3) = nextRng s2
      (rIdx2, s4) = nextRng s3
      idx = rIdx `mod` length pool
      idx2 = rIdx2 `mod` length pool
      (t, ref) = pool !! idx
      op = rOp `mod` 100
      (t', ref', pool')
        | op < 25 =
            let v = (rVal `mod` 50) + 1
            in (pushLeft (Elem v) t, v : ref, replaceAt idx (pushLeft (Elem v) t, v : ref) pool)
        | op < 50 =
            let v = (rVal `mod` 50) + 1
            in (pushRight t (Elem v), ref ++ [v], replaceAt idx (pushRight t (Elem v), ref ++ [v]) pool)
        | op < 67 && not (Prelude.null ref) =
            case popLeft t of
              Just (Elem v, nt)
                | v == head ref -> (nt, tail ref, replaceAt idx (nt, tail ref) pool)
                | otherwise     -> error "popLeft value mismatch"
              Nothing -> error "popLeft empty"
        | op < 84 && not (Prelude.null ref) =
            case popRight t of
              Just (nt, Elem v)
                | v == last ref -> (nt, init ref, replaceAt idx (nt, init ref) pool)
                | otherwise     -> error "popRight value mismatch"
              Nothing -> error "popRight empty"
        | op < 96 =
            let (t2, ref2) = pool !! idx2
            in if length ref + length ref2 <= 800
                 then let nt = concat t t2; nr = ref ++ ref2
                      in (nt, nr, replaceAt idx (nt, nr) pool)
                 else (t, ref, pool)
        | otherwise =
            (t, ref, replaceAt idx2 (t, ref) pool)

  if size t' /= length ref' then error "size mismatch" else pure ()
  if measureTree t' /= SizeSum (length ref') (sum ref') then error "measure mismatch" else pure ()
  if map unElem (toList t') /= ref' then error "toList mismatch" else pure ()
  if not (Prelude.null ref') then do
    let m = length ref'
    if unElem (index t' 0) /= head ref' then error "index 0 mismatch" else pure ()
    if unElem (index t' (m `div` 2)) /= (ref' !! (m `div` 2)) then error "index mid mismatch" else pure ()
    if unElem (index t' (m - 1)) /= last ref' then error "index end mismatch" else pure ()
    let target = (rVal `mod` sum ref') + 1
        got = fmap unElem (findFirst (\ss -> ssSum ss >= target) t')
        expV = go 0 ref'
        go _ [] = Nothing
        go acc (x:xs) = let a' = acc + x in if a' >= target then Just x else go a' xs
    if got /= expV then error "findFirst mismatch" else pure ()
  else pure ()
  runFuzz (n - 1) s4 pool'

main :: IO ()
main = do
  let initPool = replicate 12 (empty :: SpineFingerTree SizeSum Elem, [])
  runFuzz 2000 20261203 initPool
  -- Persistent giant-tree catenation check (2^50 elements)
  let base = pushRight empty (Elem 1) :: SpineFingerTree SizeSum Elem
      tower 0 d = d
      tower k d = tower (k - 1) (concat d d)
      big = tower 50 base
  putStrLn $ "[PASS] Persistent tower 2^50 height=" ++ show (height big)
          ++ ", index 0=" ++ show (unElem (index big 0))
          ++ ", index 123456=" ++ show (unElem (index big 123456))
