module Etna.Gens.Falsify where

import           Data.List          (nub)
import           Data.List.NonEmpty (NonEmpty(..))
import qualified Data.List.NonEmpty as NE
import qualified Test.Falsify.Generator as F
import qualified Test.Falsify.Range     as FR

import Etna.Properties

ne :: [a] -> NonEmpty a
ne []     = error "Etna.Gens.Falsify.ne: empty list"
ne (x:xs) = x :| xs

-- | Draw at most n distinct integers from [lo..hi] by oversampling and
-- dedupping. Avoids shuffling potentially-huge enumerations.
pickDistinctIntsFS :: Int -> Int -> Int -> F.Gen [Int]
pickDistinctIntsFS n lo hi = do
  let oversample = max (n * 4) (n + 8)
  raw <- mapM (const (F.inRange (FR.between (lo, hi)))) [1 .. oversample]
  let uniq = take n (nub raw)
  if null uniq
    then pure [lo]
    else pure uniq

distinctKeyPairsFS :: Int -> Int -> Int -> F.Gen (NonEmpty (Int, Char))
distinctKeyPairsFS maxN keyMin keyMax = do
  n <- fromIntegral <$> F.inRange (FR.between (1 :: Word, fromIntegral maxN))
  ks <- pickDistinctIntsFS n keyMin keyMax
  vs <- mapM (const (F.elem (ne ['a' .. 'z']))) ks
  case zip ks vs of
    []     -> error "distinctKeyPairsFS: empty"
    (x:rs) -> pure (x :| rs)

distinctIntsFS :: Int -> Int -> Int -> F.Gen (NonEmpty Int)
distinctIntsFS maxN lo hi = do
  n <- fromIntegral <$> F.inRange (FR.between (1 :: Word, fromIntegral maxN))
  ks <- pickDistinctIntsFS n lo hi
  case ks of
    []     -> error "distinctIntsFS: empty"
    (x:xs) -> pure (x :| xs)

------------------------------------------------------------------------------
-- Upstream-matching ranges:
--   keys: -1000..1000 (upstream uses Range.linear (-100) 100)
--   sizes: 1..50      (upstream uses exponential 1..8; we go wider)
------------------------------------------------------------------------------

gen_delete_max_ne_map_keys_shrink :: F.Gen NeMapPairs
gen_delete_max_ne_map_keys_shrink = NeMapPairs <$> distinctKeyPairsFS 50 (-1000) 1000

gen_delete_max_ne_int_map_keys_shrink :: F.Gen NeIntMapPairs
gen_delete_max_ne_int_map_keys_shrink = NeIntMapPairs <$> distinctKeyPairsFS 50 (-1000) 1000

gen_delete_max_ne_set_shrink :: F.Gen NeSetElems
gen_delete_max_ne_set_shrink = NeSetElems <$> distinctIntsFS 50 (-1000) 1000

gen_delete_max_ne_int_set_shrink :: F.Gen NeIntSetElems
gen_delete_max_ne_int_set_shrink = NeIntSetElems <$> distinctIntsFS 50 (-1000) 1000

gen_intersperse_length_invariant :: F.Gen NeSeqElems
gen_intersperse_length_invariant = do
  -- Cover singletons, but without the previous heavy 2:1 bias toward 1.
  n <- fromIntegral <$> F.inRange (FR.between (1 :: Word, 50))
  xs <- mapM (const (F.inRange (FR.between (-1000 :: Int, 1000)))) [1 .. (n :: Int)]
  sep <- F.inRange (FR.between (-1000 :: Int, 1000))
  case xs of
    []     -> error "gen_intersperse: impossible"
    (x:rs) -> pure (NeSeqElems (x :| rs) sep)

gen_split_left_partition_at_upper_bound :: F.Gen SplitArgs
gen_split_left_partition_at_upper_bound = do
  -- Need >= 2 distinct keys to exercise the bug; the property Discards
  -- length-1 cases anyway.
  n <- fromIntegral <$> F.inRange (FR.between (2 :: Word, 50))
  ks <- pickDistinctIntsFS n (-1000) 1000
  vs <- mapM (const (F.elem (ne ['a' .. 'z']))) ks
  case zip ks vs of
    []     -> error "gen_split: empty"
    (x:rs) -> pure (SplitArgs (x :| rs))

gen_is_submap_of_reflexive_and_key_exists :: F.Gen SubmapArgs
gen_is_submap_of_reflexive_and_key_exists = do
  a <- distinctKeyPairsFS 50 (-1000) 1000
  b <- distinctKeyPairsFS 50 (-1000) 1000
  pure (SubmapArgs a b)

gen_update_lookup_returns_original :: F.Gen UpdLookupArgs
gen_update_lookup_returns_original = do
  pairs <- distinctKeyPairsFS 50 (-1000) 1000
  mode <- F.elem (ne [0, 1])
  pure (UpdLookupArgs pairs mode)

-- Suppress unused-import warning for NE; kept available for future use.
_neUsage :: NonEmpty a -> [a]
_neUsage = NE.toList
