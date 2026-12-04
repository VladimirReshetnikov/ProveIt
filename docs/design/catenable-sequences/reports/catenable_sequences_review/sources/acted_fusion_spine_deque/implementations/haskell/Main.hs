{-# LANGUAGE BangPatterns #-}

module Main (main) where

import Control.Monad (unless)
import Data.Bits (shiftR, xor)
import Data.Word (Word64)
import System.Exit (exitFailure)

import ActedFusionSpineDeque
  ( ActedFusionSpineDeque
  , affineSumMonoid
  , applyAll
  , cdfrFingerprintMonoid
  , concatDeque
  , empty
  , equalsBySummary
  , fromList
  , index
  , isPalindrome
  , measureAll
  , popLeft
  , popRight
  , pushLeft
  , pushRight
  , queryRange
  , reverseDeque
  , size
  , substringEquals
  , toList
  )

-- Deterministic SplitMix64 PRNG (zero external dependencies)
nextRand :: Word64 -> (Word64, Word64)
nextRand !s =
  let !s' = s + 0x9e3779b97f4a7c15
      !z1 = (s' `xor` (s' `shiftR` 30)) * 0xbf58476d1ce4e5b9
      !z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94d049bb133111eb
      !z3 = z2 `xor` (z2 `shiftR` 31)
  in (z3, s')

randRange :: Int -> Int -> Word64 -> (Int, Word64)
randRange !lo !hi !s =
  let (!r, !s') = nextRand s
      !spanW = fromIntegral (hi - lo + 1) :: Word64
  in (lo + fromIntegral (r `mod` spanW), s')

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq msg actual expected =
  unless (actual == expected) $ do
    putStrLn $ "[FAIL] " ++ msg ++ ": actual=" ++ show actual ++ ", expected=" ++ show expected
    exitFailure

assertTrue :: String -> Bool -> IO ()
assertTrue msg cond =
  unless cond $ do
    putStrLn $ "[FAIL] " ++ msg
    exitFailure

updateAt :: Int -> a -> [a] -> [a]
updateAt !i val xs = take i xs ++ [val] ++ drop (i + 1) xs

type AffineDeque = ActedFusionSpineDeque Integer Integer (Integer, Integer)

testAffineActedFuzz :: Int -> Word64 -> IO ()
testAffineActedFuzz totalSteps seed0 = go 0 seed0 initPool []
  where
    initPool :: [(AffineDeque, [Integer])]
    initPool = replicate 10 (empty affineSumMonoid 6, [])

    go !step !rng pool snapshots
      | step >= totalSteps = do
          mapM_ (\(st, sr) -> do
            assertEq "snapshot toList" (toList st) sr
            assertEq "snapshot measureAll" (measureAll st) (sum sr)) snapshots
          putStrLn $ "[PASS] " ++ show totalSteps ++ "-step Affine-Action + Reverse + Range-Query persistent fuzz test passed!"
      | otherwise = do
          let (!opW, !rng1) = randRange 0 99 rng
              (!idx, !rng2) = randRange 0 9 rng1
              (t0, ref0) = pool !! idx
          (pool', t1, ref1, rngNext) <-
            if opW < 22 then do
              let (!v, !r') = randRange (-20) 20 rng2
                  !vi = fromIntegral v
                  !t' = pushLeft vi t0
                  ref' = vi : ref0
              pure (updateAt idx (t', ref') pool, t', ref', r')
            else if opW < 44 then do
              let (!v, !r') = randRange (-20) 20 rng2
                  !vi = fromIntegral v
                  !t' = pushRight vi t0
                  ref' = ref0 ++ [vi]
              pure (updateAt idx (t', ref') pool, t', ref', r')
            else if opW < 58 && not (null ref0) then do
              case popLeft t0 of
                Nothing -> error "popLeft returned Nothing on non-empty deque"
                Just (v, t') -> do
                  assertEq ("step " ++ show step ++ " popLeft") v (head ref0)
                  let ref' = tail ref0
                  pure (updateAt idx (t', ref') pool, t', ref', rng2)
            else if opW < 72 && not (null ref0) then do
              case popRight t0 of
                Nothing -> error "popRight returned Nothing on non-empty deque"
                Just (t', v) -> do
                  assertEq ("step " ++ show step ++ " popRight") v (last ref0)
                  let ref' = init ref0
                  pure (updateAt idx (t', ref') pool, t', ref', rng2)
            else if opW < 82 then do
              let (!idx2, !r') = randRange 0 9 rng2
                  (t2, ref2) = pool !! idx2
              if length ref0 + length ref2 <= 400
                then do
                  let !t' = concatDeque t0 t2
                      ref' = ref0 ++ ref2
                  pure (updateAt idx (t', ref') pool, t', ref', r')
                else pure (pool, t0, ref0, r')
            else if opW < 90 then do
              let !t' = reverseDeque t0
                  ref' = reverse ref0
              pure (updateAt idx (t', ref') pool, t', ref', rng2)
            else if opW < 96 then do
              let (!a, !r1) = randRange 1 3 rng2
                  (!b, !r2) = randRange (-5) 5 r1
                  !ai = fromIntegral a
                  !bi = fromIntegral b
                  !t' = applyAll (ai, bi) t0
                  ref' = map (\x -> ai * x + bi) ref0
              pure (updateAt idx (t', ref') pool, t', ref', r2)
            else do
              let (!idx2, !r') = randRange 0 9 rng2
              pure (updateAt idx2 (t0, ref0) pool, t0, ref0, r')

          assertEq ("step " ++ show step ++ " size") (size t1) (length ref1)
          assertEq ("step " ++ show step ++ " measureAll") (measureAll t1) (sum ref1)
          assertEq ("step " ++ show step ++ " toList") (toList t1) ref1

          rngAfterChecks <-
            if null ref1
              then pure rngNext
              else do
                let !n = length ref1
                mapM_ (\ci -> assertEq ("step " ++ show step ++ " index " ++ show ci) (index ci t1) (ref1 !! ci))
                  [0, n `div` 2, n - 1]
                let checkRanges 0 !rAcc = pure rAcc
                    checkRanges !k !rAcc = do
                      let (!p, !r1) = randRange 0 n rAcc
                          (!q, !r2) = randRange 0 n r1
                          (!lo, !hi) = if p <= q then (p, q) else (q, p)
                          expected = sum (take (hi - lo) (drop lo ref1))
                      assertEq ("step " ++ show step ++ " queryRange") (queryRange lo hi t1) expected
                      checkRanges (k - 1) r2
                checkRanges (3 :: Int) rngNext

          let snapshots' = if step `mod` 100 == 0 then (t1, ref1) : snapshots else snapshots
          go (step + 1) rngAfterChecks pool' snapshots'

testCdfrFingerprintOps :: Word64 -> IO ()
testCdfrFingerprintOps seed0 = do
  let pal :: [Integer]
      pal = [1, 2, 3, 4, 5, 4, 3, 2, 1]
      seq1 = [9, 8, 7] ++ pal ++ [6, 5, 4] ++ pal ++ [3, 2]
      t1 = fromList cdfrFingerprintMonoid 6 seq1
      t2 = foldr pushLeft (empty cdfrFingerprintMonoid 6) seq1

  assertTrue "equalsBySummary" (equalsBySummary t1 t2)
  assertTrue "isPalindrome [3,12)" (isPalindrome 3 12 t1)
  assertTrue "isPalindrome [15,24)" (isPalindrome 15 24 t1)
  assertTrue "not isPalindrome [0,12)" (not (isPalindrome 0 12 t1))
  assertTrue "substringEquals" (substringEquals 3 12 t1 15 24 t2)
  assertTrue "reversed equalsBySummary" (equalsBySummary (reverseDeque t1) (reverseDeque t2))
  assertTrue "reversed isPalindrome [2,11)" (isPalindrome 2 11 (reverseDeque t1))

  let genArr 0 !s acc = (reverse acc, s)
      genArr !k !s acc =
        let (!v, !s') = randRange 0 3 s
        in genArr (k - 1) s' (fromIntegral v : acc)
      (arr, seed1) = genArr (200 :: Int) seed0 []
      d = fromList cdfrFingerprintMonoid 8 arr
      checkPals 0 !_ = pure ()
      checkPals !k !s = do
        let (!p, !s1) = randRange 0 200 s
            (!q, !s2) = randRange 0 200 s1
            (!lo, !hi) = if p <= q then (p, q) else (q, p)
            sub = take (hi - lo) (drop lo arr)
        assertEq "random isPalindrome" (isPalindrome lo hi d) (sub == reverse sub)
        checkPals (k - 1) s2

  checkPals (200 :: Int) seed1
  putStrLn "[PASS] CDFR Dual Mersenne-Prime Fingerprint tests (equals, substringEquals, isPalindrome) passed!"

main :: IO ()
main = do
  testAffineActedFuzz 1000 20261203
  testCdfrFingerprintOps 777
